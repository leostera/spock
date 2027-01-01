//! Lowering `tree-sitter-tlaplus` CST into our clean TLA+ AST, plus local module resolution.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::path::{Path, PathBuf};

use tree_sitter::{Node, Parser};

use crate::{ast::*, observe::MigrateObserver};

/// Standard TLA+ library modules recognized as built-in (not loaded from disk).
pub const STDLIB_MODULES: &[&str] = &[
    "Naturals",
    "Integers",
    "Reals",
    "Sequences",
    "FiniteSets",
    "Bags",
    "BagsExt",
    "TLC",
    "TLCExt",
    "DyadicRationals",
    "TLAPS",
    "Randomization",
    "Json",
    "IOUtils",
    "CSV",
    "SequencesExt",
    "FiniteSetsExt",
    "Functions",
    "Folds",
    "Relation",
    "Graphs",
    "UndirectedGraphs",
    "Bitwise",
    "Apalache",
];

pub fn is_stdlib_module(name: &str) -> bool {
    STDLIB_MODULES.contains(&name)
}

// Check the concrete tree before lowering erases parentheses and parser recovery.
// A repaired tree is useful to an editor but must not become a different model.
fn check_syntax(root: Node<'_>, src: &str) -> Result<(), String> {
    fn symbol(node: Node<'_>) -> Option<&'static str> {
        node.child_by_field_name("symbol").map(|sym| sym.kind())
    }
    fn at(node: Node<'_>, message: &str) -> String {
        let pos = span_of(node);
        format!("TLA+ line {}, column {}: {message}", pos.line, pos.col)
    }
    let mut cursor = root.walk();
    loop {
        let node = cursor.node();
        if node.is_missing() {
            return Err(at(node, &format!("missing {}", node.kind())));
        }
        if node.is_error() {
            return Err(at(node, "syntax error"));
        }
        match node.kind() {
            "bound_infix_op" => {
                let op = symbol(node);
                if matches!(op, Some("mul" | "div" | "pow"))
                    && let Some(rhs) = node.child_by_field_name("rhs")
                    && rhs.kind() == "bound_prefix_op"
                    && symbol(rhs) == Some("negative")
                {
                    return Err(at(rhs, "parenthesize the negative operand"));
                }
                if matches!(op, Some("land" | "lor")) {
                    for field in ["lhs", "rhs"] {
                        if let Some(inner) = node.child_by_field_name(field)
                            && inner.kind() == "bound_infix_op"
                            && matches!(symbol(inner), Some("land" | "lor"))
                            && symbol(inner) != op
                        {
                            return Err(at(
                                node,
                                "mixed conjunction and disjunction need explicit grouping",
                            ));
                        }
                    }
                }
            }
            "tuple_of_identifiers" => {
                let mut names = HashSet::new();
                for var in
                    node.named_children(&mut node.walk()).filter(|c| c.kind() == "identifier")
                {
                    let name = text_of(var, src);
                    if !names.insert(name) {
                        return Err(at(var, &format!("duplicate tuple binding '{name}'")));
                    }
                }
            }
            _ => {}
        }
        if !is_comment_or_line(node.kind()) && cursor.goto_first_child() {
            continue;
        }
        while !cursor.goto_next_sibling() {
            if !cursor.goto_parent() {
                return Ok(());
            }
        }
    }
}

// TLA+ gets arithmetic from library modules. Check only top-level modules whose
// imports are known not to export arithmetic. Instances and unfamiliar EXTENDS
// can bring in operators, and inner modules can capture the outer scope.
fn check_arithmetic_imports(module: Node<'_>, src: &str) -> Result<(), String> {
    const WITHOUT_ARITHMETIC: &[&str] =
        &["TLC", "Sequences", "FiniteSets", "Bags", "TLCExt", "Randomization"];
    const ARITHMETIC: &[&str] = &[
        "plus", "minus", "mul", "div", "mod", "pow", "dots_2", "lt", "leq", "gt", "geq", "negative",
    ];
    let mut declared = HashSet::new();
    let mut used = HashMap::new();
    let mut cursor = module.walk();
    'walk: loop {
        let node = cursor.node();
        match node.kind() {
            "extends" => {
                for name in node.named_children(&mut node.walk()) {
                    if name.kind() == "identifier_ref"
                        && !WITHOUT_ARITHMETIC.contains(&text_of(name, src))
                    {
                        return Ok(());
                    }
                }
            }
            "instance" => return Ok(()),
            // Include CONSTANT declarations, operator arguments and LET bindings.
            // Match by kind so that spellings like <= and \leq agree.
            "infix_op_symbol" | "prefix_op_symbol" => {
                if let Some(op) = node.named_child(0) {
                    if node.parent().is_some_and(|parent| {
                        matches!(parent.kind(), "operator_declaration" | "operator_definition")
                    }) {
                        declared.insert(op.kind());
                    } else if ARITHMETIC.contains(&op.kind()) {
                        used.entry(op.kind()).or_insert(op);
                    }
                }
            }
            "bound_infix_op" | "bound_prefix_op" => {
                if let Some(op) = node.child_by_field_name("symbol")
                    && ARITHMETIC.contains(&op.kind())
                {
                    used.entry(op.kind()).or_insert(op);
                }
            }
            _ => {}
        }
        if !is_comment_or_line(node.kind())
            && (node == module || node.kind() != "module")
            && cursor.goto_first_child()
        {
            continue;
        }
        while !cursor.goto_next_sibling() {
            if !cursor.goto_parent() {
                break 'walk;
            }
        }
    }
    if let Some(op) =
        used.into_values().filter(|op| !declared.contains(op.kind())).min_by_key(Node::start_byte)
    {
        let pos = span_of(op);
        return Err(format!(
            "TLA+ line {}, column {}: undeclared operator '{}'. Import or define it before use",
            pos.line,
            pos.col,
            text_of(op, src)
        ));
    }
    Ok(())
}

/// Parse all TLA+ modules contained in a single `.tla` file (supporting multi-module files
/// such as `BufferedRandomAccessFile.tla` which embeds `RandomAccessFile` and `Common`).
pub fn parse_tla_all(source: &str) -> Result<Vec<TlaModule>, String> {
    parse_modules(source, false).map(|(modules, _)| modules)
}

/// Tree-sitter-tlaplus lexes `Nat`, `Int`, `Real`, `STRING` and `BOOLEAN` as set
/// tokens everywhere, but TLA+ also allows them as record field names
/// (`[Nat |-> LogEntryType]`). Reparse a same-length copy with only those
/// field-position spellings rewritten to identifiers; byte spans still address
/// the original source, so lowering reads the real field names from it.
fn rewrite_record_field_keywords(source: &str) -> Option<String> {
    const KEYWORDS: &[(&str, &str)] = &[
        ("BOOLEAN", "_OOLEAN"),
        ("STRING", "_TRING"),
        ("Real", "_eal"),
        ("Nat", "_at"),
        ("Int", "_nt"),
    ];
    let bytes = source.as_bytes();
    let mut out = bytes.to_vec();
    let mut changed = false;
    let mut i = 0;
    let is_ident = |b: u8| b.is_ascii_alphanumeric() || b == b'_';
    while i < bytes.len() {
        match bytes[i] {
            b'\\' if bytes.get(i + 1) == Some(&b'*') => {
                while i < bytes.len() && bytes[i] != b'\n' {
                    i += 1;
                }
                continue;
            }
            b'(' if bytes.get(i + 1) == Some(&b'*') => {
                i += 2;
                let mut depth = 1usize;
                while i < bytes.len() && depth > 0 {
                    if bytes.get(i) == Some(&b'(') && bytes.get(i + 1) == Some(&b'*') {
                        depth += 1;
                        i += 2;
                    } else if bytes.get(i) == Some(&b'*') && bytes.get(i + 1) == Some(&b')') {
                        depth -= 1;
                        i += 2;
                    } else {
                        i += 1;
                    }
                }
                continue;
            }
            b'"' => {
                i += 1;
                while i < bytes.len() {
                    if bytes[i] == b'\\' {
                        i += 2;
                    } else if bytes[i] == b'"' {
                        i += 1;
                        break;
                    } else {
                        i += 1;
                    }
                }
                continue;
            }
            _ => {}
        }
        if bytes[i].is_ascii_alphabetic() && (i == 0 || !is_ident(bytes[i - 1])) {
            for &(word, replacement) in KEYWORDS {
                let end = i + word.len();
                if source.get(i..end) == Some(word) && (end == bytes.len() || !is_ident(bytes[end]))
                {
                    // A record field follows `[` or `,` and precedes `|->` or `:`.
                    let mut p = i;
                    while p > 0 && bytes[p - 1].is_ascii_whitespace() {
                        p -= 1;
                    }
                    let before = p > 0 && matches!(bytes[p - 1], b'[' | b',');
                    let mut n = end;
                    while n < bytes.len() && bytes[n].is_ascii_whitespace() {
                        n += 1;
                    }
                    let after = source.get(n..).is_some_and(|rest| {
                        rest.starts_with("|->")
                            || rest.starts_with("\u{27fc}")
                            || rest.starts_with('\u{21a6}')
                            || (rest.starts_with(':') && !rest.starts_with("::"))
                    });
                    if before && after {
                        out[i..end].copy_from_slice(replacement.as_bytes());
                        changed = true;
                        i = end;
                        continue;
                    }
                }
            }
        }
        i += 1;
    }
    changed.then(|| String::from_utf8(out).expect("ASCII rewrite keeps UTF-8"))
}

fn parse_modules(
    source: &str,
    keep_scopes: bool,
) -> Result<(Vec<TlaModule>, Option<selectors::scoped::Index>), String> {
    let mut parser = Parser::new();
    parser
        .set_language(&tree_sitter_tlaplus::LANGUAGE.into())
        .map_err(|e| format!("failed to load tree-sitter-tlaplus: {e}"))?;
    let mut tree = selectors::scoped::tree(&mut parser, source)?;
    if tree.root_node().has_error()
        && let Some(rewritten) = rewrite_record_field_keywords(source)
        && let Some(fixed) = parser.parse(&rewritten, None)
        && !fixed.root_node().has_error()
    {
        tree = fixed;
    }
    let root = tree.root_node();
    check_syntax(root, source)?;
    for module in root.named_children(&mut root.walk()).filter(|n| n.kind() == "module") {
        if let Err(arithmetic) = check_arithmetic_imports(module, source) {
            // A conflicting declaration invalidates its uses. Prefer that
            // diagnostic to a missing arithmetic import in the same body.
            let lowered = lower_module(module, source)?;
            let direct = lowered
                .extends
                .iter()
                .map(String::as_str)
                .chain(
                    lowered
                        .instances
                        .iter()
                        .filter(|i| i.alias.is_none())
                        .map(|i| i.module.as_str()),
                )
                .collect();
            collections::check_collection_bindings(&lowered, &direct)?;
            return Err(arithmetic);
        }
    }

    fn collect_modules(node: Node, src: &str, out: &mut Vec<TlaModule>) -> Result<(), String> {
        let mut cursor = node.walk();
        for child in node.named_children(&mut cursor) {
            if child.kind() == "module" {
                out.push(lower_module(child, src)?);
                collect_modules(child, src, out)?;
            }
        }
        Ok(())
    }
    let mut mods = Vec::new();
    collect_modules(root, source, &mut mods)?;
    if mods.is_empty() {
        return Err("no TLA+ module found in source".to_string());
    }
    let scopes = (keep_scopes
        && mods.len() == 1
        && mods[0].variables.is_empty()
        && (source.contains("::") || source.contains("!++")))
    .then(|| selectors::scoped::index(source, root));
    Ok((mods, scopes))
}

pub fn parse_tla(source: &str) -> Result<TlaModule, String> {
    Ok(parse_tla_all(source)?.into_iter().next().unwrap())
}

/// Load a `.tla` file and recursively load any non-stdlib `EXTENDS` modules from the same
/// directory or embedded in the same `.tla` file (in topological dependency order).
pub fn load_module_graph(entry_path: &Path) -> Result<Vec<TlaModule>, String> {
    let (modules, root) = ModuleLoader::from_path(entry_path)?;
    modules.graph(&root)
}

/// Load and validate the *declared* dependencies before expanding aliases. A
/// module is visible from its own file or by its exact filename beside the
/// importing module. Reading a different file to find an embedded module is
/// unsound: it can silently import an unrelated definition of Init, Next or a
/// property. When no file sits beside the importing module, a module of that
/// exact name may be resolved from the surrounding repository checkout, but
/// only if the name is unique there; ambiguity is an error, never a guess.
#[derive(Default)]
struct ModuleLoader {
    selections: HashMap<String, selectors::scoped::Index>,
    modules: HashMap<String, TlaModule>,
    let_imports: HashMap<String, Vec<String>>,
    /// Directory each loaded module was read from, for relative imports.
    module_dirs: HashMap<String, PathBuf>,
    /// Nearest `.git` ancestor of the entry, if any, for repository lookup.
    repository_root: Option<PathBuf>,
}

pub(crate) fn load_resolved_module_with_observer(
    path: &Path,
    cfg: &mut crate::cfg::TlcConfig,
    observer: &mut Option<&mut dyn MigrateObserver>,
) -> Result<TlaModule, String> {
    let (mut modules, root) = ModuleLoader::from_path_with_observer(path, observer)?;
    selectors::scoped::expand(&mut modules, &root, cfg);
    modules.expanded(&root, cfg)
}

/// Resolve the actual file-backed declaration before EXTENDS can overwrite its identity.
pub(super) fn recorded_module(
    path: &Path,
    cfg: &mut crate::cfg::TlcConfig,
    observer: &mut Option<&mut dyn MigrateObserver>,
) -> Result<TlaModule, String> {
    let (mut loader, root) = ModuleLoader::from_path_with_observer(path, observer)?;
    crate::tracekit::check_origin(loader.get(&root)?, &loader.modules, cfg)?;
    selectors::scoped::expand(&mut loader, &root, cfg);
    loader.expanded(&root, cfg)
}

pub(crate) fn resolve_source(
    source: &str,
    cfg: &mut crate::cfg::TlcConfig,
) -> Result<TlaModule, String> {
    let mut modules = ModuleLoader::default();
    let root = modules.register(source, None)?;
    modules.discover(&root, None)?;
    selectors::scoped::expand(&mut modules, &root, cfg);
    // Preserve direct function lowering for standalone expressions, in
    // particular recursive functions over Nat that cannot be materialized.
    if modules.let_imports.is_empty() && modules.get(&root)?.instances.is_empty() {
        let mut module = merge_extended_modules(modules.graph(&root)?);
        inline_higher_order_ops(&mut module);
        nested::specialize(&mut module, cfg);
        hoist_recursive_functions(&mut module, false);
        return Ok(module);
    }
    modules.expanded(&root, cfg)
}

mod collections;
mod nested;
mod primed_projections;
mod selectors;
pub(crate) use collections::collection_owner;

impl ModuleLoader {
    fn from_path(entry: &Path) -> Result<(Self, String), String> {
        Self::from_path_with_observer(entry, &mut None)
    }

    fn from_path_with_observer(
        entry: &Path,
        observer: &mut Option<&mut dyn MigrateObserver>,
    ) -> Result<(Self, String), String> {
        let mut loader =
            Self { repository_root: entry.parent().and_then(repository_root), ..Self::default() };
        // The entry file, like a dependency, must declare its own module.
        let expected = entry.file_stem().and_then(|name| name.to_str());
        let root = loader.read(entry, expected, observer)?;
        if let Some(dir) = entry.parent() {
            loader.module_dirs.insert(root.clone(), dir.to_path_buf());
        }
        loader.discover_with_observer(&root, entry.parent(), observer)?;
        Ok((loader, root))
    }

    fn read(
        &mut self,
        path: &Path,
        expected: Option<&str>,
        observer: &mut Option<&mut dyn MigrateObserver>,
    ) -> Result<String, String> {
        let src = match std::fs::read_to_string(path) {
            Ok(src) => {
                if let Some(obs) = observer.as_deref_mut() {
                    obs.on_file_read(path, &src);
                }
                src
            }
            Err(e) => {
                if let Some(obs) = observer.as_deref_mut() {
                    if matches!(
                        e.kind(),
                        std::io::ErrorKind::NotFound | std::io::ErrorKind::NotADirectory
                    ) {
                        obs.on_missing_probe(path);
                    } else {
                        obs.on_incomplete_observation();
                    }
                }
                return Err(format!("{}: {e}", path.display()));
            }
        };
        self.register(&src, expected).map_err(|e| format!("{}: {e}", path.display()))
    }

    fn register(&mut self, src: &str, expected: Option<&str>) -> Result<String, String> {
        let (modules, index) = parse_modules(src, true)?;
        let root = modules.first().ok_or("no root module")?.name.clone();
        if let Some(index) = index {
            self.selections.insert(root.clone(), index);
        }
        if let Some(expected) = expected
            && root != expected
        {
            return Err(format!("expected MODULE {expected}, found {root}"));
        }
        // Qualify private declarations while the file and lexical scopes
        // are still known. Two siblings can each have their own inner Helper.
        let mut ancestors: Vec<(String, usize)> = Vec::new();
        let mut declarations = HashMap::new();
        for module in modules {
            while ancestors.last().is_some_and(|(_, end)| *end <= module.span.start) {
                ancestors.pop();
            }
            let id = match ancestors.last() {
                Some((parent, _)) => format!("{parent}!{}", module.name),
                None if declarations.is_empty() => root.clone(),
                None => format!("{root}!{}", module.name),
            };
            ancestors.push((id.clone(), module.span.end));
            if declarations.insert(id.clone(), module).is_some() {
                return Err(format!("ambiguous module {id}"));
            }
        }
        let ends: HashMap<_, _> =
            declarations.iter().map(|(id, module)| (id.clone(), module.span.end)).collect();
        for (id, mut module) in declarations {
            let imports = module
                .extends
                .iter_mut()
                .map(|dep| (dep, module.span.start))
                .chain(module.instances.iter_mut().map(|i| (&mut i.module, i.span.start)));
            let qualify = |dep: &mut String, at: usize| -> Result<(), String> {
                let mut scope = id.as_str();
                loop {
                    let qualified = format!("{scope}!{dep}");
                    if let Some(end) = ends.get(&qualified) {
                        // An inner module only comes into scope after its declaration.
                        // A later declaration cannot shadow an earlier file import.
                        if *end > at {
                            return Err(format!("{id} imports {dep} before its declaration"));
                        }
                        *dep = qualified;
                        break;
                    }
                    let Some((parent, _)) = scope.rsplit_once('!') else { break };
                    scope = parent;
                }
                Ok(())
            };
            for (dep, at) in imports {
                qualify(dep, at)?;
            }

            // LET-local instances have a separate alias namespace but inherit
            // the same module visibility as a top-level instance.
            if src.contains("LET") && src.contains("INSTANCE") {
                let mut deps = vec![];
                for body in module
                    .defs
                    .iter_mut()
                    .map(|d| &mut d.body)
                    .chain(module.assumes.iter_mut().map(|a| &mut a.expr))
                    .chain(
                        module
                            .instances
                            .iter_mut()
                            .flat_map(|i| i.substitutions.iter_mut().map(|(_, v)| v)),
                    )
                {
                    *body = qualify_let_imports(body, &qualify, &mut deps)?;
                }
                if !deps.is_empty() {
                    self.let_imports.insert(id.clone(), deps);
                }
            }
            self.modules.insert(id, module);
        }
        Ok(root)
    }

    fn discover(&mut self, root: &str, dir: Option<&Path>) -> Result<(), String> {
        self.discover_with_observer(root, dir, &mut None)
    }

    fn discover_with_observer(
        &mut self,
        root: &str,
        dir: Option<&Path>,
        observer: &mut Option<&mut dyn MigrateObserver>,
    ) -> Result<(), String> {
        let mut todo = vec![root.to_owned()];
        let mut seen = HashSet::new();
        while let Some(name) = todo.pop() {
            if !seen.insert(name.clone()) {
                continue;
            }
            let module = self.get(&name)?;
            let imports: Vec<_> = module
                .extends
                .iter()
                .chain(module.instances.iter().map(|i| &i.module))
                .chain(self.let_imports.get(&name).into_iter().flatten())
                .cloned()
                .collect();
            for dep in imports {
                if is_stdlib_module(&dep) {
                    continue;
                }
                if !self.modules.contains_key(&dep) {
                    let importer_dir = self.module_dirs.get(&name).map(PathBuf::as_path).or(dir);
                    let dir = importer_dir
                        .ok_or_else(|| format!("{name} imports missing module {dep}"))?;
                    let external = dep.split_once('!').map_or(dep.as_str(), |(root, _)| root);
                    let local = dir.join(format!("{external}.tla"));
                    let path = if local.is_file() {
                        local
                    } else {
                        let root = self.repository_root.as_deref();
                        match resolve_in_repository(root, external, &local, observer)? {
                            Some(path) => path,
                            None => local,
                        }
                    };
                    self.read(&path, Some(external), observer)
                        .map_err(|e| format!("{name} imports {dep}: {e}"))?;
                    if let Some(parent) = path.parent() {
                        self.module_dirs.insert(dep.clone(), parent.to_path_buf());
                    }
                }
                todo.push(dep);
            }
        }
        self.resolve_import_scopes(root, seen)
    }

    fn get(&self, name: &str) -> Result<&TlaModule, String> {
        self.modules.get(name).ok_or_else(|| format!("missing module {name}"))
    }

    fn expanded(&self, root: &str, cfg: &mut crate::cfg::TlcConfig) -> Result<TlaModule, String> {
        let mut merged = merge_extended_modules(self.graph(root)?);
        nested::specialize(&mut merged, cfg);
        expand_aliased_instances_rec(&mut merged, self, &mut HashSet::new())?;
        crate::cfg_checks::apply_instance_overrides(&mut merged, cfg, &self.modules)?;
        Ok(merged)
    }

    fn graph(&self, root: &str) -> Result<Vec<TlaModule>, String> {
        let mut ordered = Vec::new();
        self.visit(root, &mut HashSet::new(), &mut HashSet::new(), &mut ordered)?;
        Ok(ordered)
    }

    fn visit(
        &self,
        id: &str,
        active: &mut HashSet<String>,
        done: &mut HashSet<String>,
        ordered: &mut Vec<TlaModule>,
    ) -> Result<(), String> {
        if done.contains(id) {
            return Ok(());
        }
        if !active.insert(id.to_owned()) {
            return Err(format!("cyclic module dependency on {id}"));
        }
        let module = self.get(id)?;
        // Aliases and substitutions are expanded separately after merging ordinary imports.
        let instances = module
            .instances
            .iter()
            .filter(|i| i.alias.is_none() && i.substitutions.is_empty() && i.params.is_empty())
            .map(|i| &i.module);
        for name in &module.extends {
            if !is_stdlib_module(name) {
                self.visit(name, active, done, ordered)?;
            }
        }
        for name in instances {
            if is_stdlib_module(name) {
                continue;
            }
            let start = ordered.len();
            self.visit(name, active, done, ordered)?;
            // An unaliased INSTANCE implicitly substitutes matching outer
            // definitions. Record this before merging drops the VARIABLEs.
            let imported = &mut ordered[start..];
            let names: Vec<_> = imported
                .iter()
                .flat_map(|m| &m.variables)
                .filter(|v| module.defs.iter().any(|d| d.name == **v))
                .cloned()
                .collect();
            if !names.is_empty() {
                for d in imported.iter_mut().flat_map(|m| &mut m.defs) {
                    d.body = mark_instance_fairness(&d.body, &names);
                }
            }
        }
        active.remove(id);
        done.insert(id.to_owned());
        ordered.push(module.clone());
        Ok(())
    }
}

fn mark_instance_fairness(expr: &Expr, names: &[String]) -> Expr {
    let mut marked = map_expr_children(expr, &|child| mark_instance_fairness(child, names));
    if let ExprKind::Fairness { shadowed, .. } = &mut marked.kind {
        shadowed.extend_from_slice(names);
    }
    marked
}

/// Merge a dependency-ordered list of modules (e.g., `[Paxos, MCPaxos]`) into a single effective
/// module view, keeping track of which definitions came from an `MC*` wrapper vs the base spec.
pub fn merge_extended_modules(modules: Vec<TlaModule>) -> TlaModule {
    let mut iter = modules.into_iter();
    let Some(mut merged) = iter.next() else {
        return TlaModule {
            name: "Spec".into(),
            extends: vec![],
            constants: vec![],
            variables: vec![],
            assumes: vec![],
            defs: vec![],
            instances: vec![],
            unsupported_recursive_ops: Default::default(),
            span: Span::default(),
        };
    };

    let mut seen_consts: HashSet<String> =
        merged.constants.iter().map(|c| c.name.clone()).collect();
    let mut seen_vars: HashSet<String> = merged.variables.iter().cloned().collect();
    let mut def_index: BTreeMap<String, usize> =
        merged.defs.iter().enumerate().map(|(i, d)| (d.name.clone(), i)).collect();

    for m in iter {
        merged.unsupported_recursive_ops.extend(m.unsupported_recursive_ops);
        // Keep the base module name if the outer module is an MC* wrapper, otherwise update.
        if !m.name.starts_with("MC") && !m.name.ends_with("_MC") && !m.name.ends_with("_TLC") {
            merged.name = m.name.clone();
        }
        for e in m.extends {
            if !merged.extends.contains(&e) {
                merged.extends.push(e);
            }
        }
        for c in m.constants {
            if seen_consts.insert(c.name.clone()) {
                merged.constants.push(c);
            }
        }
        for v in m.variables {
            if seen_vars.insert(v.clone()) {
                merged.variables.push(v);
            }
        }
        merged.assumes.extend(m.assumes);
        merged.instances.extend(m.instances);
        for d in m.defs {
            if let Some(&idx) = def_index.get(&d.name) {
                merged.defs[idx] = d;
            } else {
                def_index.insert(d.name.clone(), merged.defs.len());
                merged.defs.push(d);
            }
        }
    }
    // Remove any imported VARIABLE (e.g. `Stuttering`'s `VARIABLE vars`) that is shadowed by an
    // operator definition (`vars == <<pc, lock>>`) in the extending module (e.g. `LockHS`).
    merged.variables.retain(|v| !def_index.contains_key(v));
    merged
}

const LET_INSTANCE_PREFIX: &str = "!instance!";

fn encode_let_instance(inst: InstanceDef) -> OpDef {
    let alias = inst.alias.unwrap_or_default();
    let sp = inst.span;
    OpDef {
        name: format!("{LET_INSTANCE_PREFIX}{alias}"),
        params: inst.params,
        body: Expr::new(
            ExprKind::ModuleRef {
                prefix: vec![inst.module],
                op: Box::new(Expr::new(ExprKind::RecordLit(inst.substitutions), sp)),
            },
            sp,
        ),
        is_local: true,
        is_recursive: false,
        is_theorem: false,
        span: sp,
    }
}

fn decode_let_instance(def: &OpDef) -> Option<InstanceDef> {
    let suffix = def.name.strip_prefix(LET_INSTANCE_PREFIX)?;
    let ExprKind::ModuleRef { prefix, op } = &def.body.kind else {
        return None;
    };
    let module = prefix.first()?.clone();
    let ExprKind::RecordLit(substitutions) = &op.kind else {
        return None;
    };
    Some(InstanceDef {
        alias: (!suffix.is_empty()).then(|| suffix.to_string()),
        params: def.params.clone(),
        module,
        substitutions: substitutions.clone(),
        is_local: true,
        span: def.span,
    })
}

fn strip_unexpanded_let_instances_expr(expr: &Expr) -> Expr {
    if let ExprKind::Let { defs, body } = &expr.kind {
        let new_defs = defs
            .iter()
            .filter(|d| !d.name.starts_with(LET_INSTANCE_PREFIX))
            .map(|d| {
                let mut nd = d.clone();
                nd.body = strip_unexpanded_let_instances_expr(&d.body);
                nd
            })
            .collect();
        return Expr::new(
            ExprKind::Let {
                defs: new_defs,
                body: Box::new(strip_unexpanded_let_instances_expr(body)),
            },
            expr.span,
        );
    }
    map_expr_children(expr, &strip_unexpanded_let_instances_expr)
}

fn strip_unexpanded_let_instances(module: &mut TlaModule) {
    for d in &mut module.defs {
        d.body = strip_unexpanded_let_instances_expr(&d.body);
    }
    for a in &mut module.assumes {
        a.expr = strip_unexpanded_let_instances_expr(&a.expr);
    }
}

fn qualify_let_imports(
    expr: &Expr,
    qualify: &impl Fn(&mut String, usize) -> Result<(), String>,
    deps: &mut Vec<String>,
) -> Result<Expr, String> {
    let mut result = Ok(());
    let mut mapped =
        map_expr_children_mut(expr, &mut |child| match qualify_let_imports(child, qualify, deps) {
            Ok(value) => value,
            Err(e) => {
                result = Err(e);
                child.clone()
            }
        });
    result?;
    if let ExprKind::Let { defs, .. } = &mut mapped.kind {
        for def in defs {
            if let Some(mut inst) = decode_let_instance(def) {
                qualify(&mut inst.module, inst.span.start)?;
                deps.push(inst.module.clone());
                *def = encode_let_instance(inst);
            }
        }
    }
    Ok(mapped)
}

fn load_instance_module(
    name: &str,
    loader: &ModuleLoader,
    visited: &mut HashSet<String>,
) -> Result<TlaModule, String> {
    if !visited.insert(name.to_owned()) {
        return Err(format!("cyclic INSTANCE {name}"));
    }
    let mut module = merge_extended_modules(loader.graph(name)?);
    expand_aliased_instances_rec(&mut module, loader, visited)?;
    visited.remove(name);
    Ok(module)
}

struct ExpandedInstance {
    defs: Vec<OpDef>,
    alias_renames: HashMap<(String, String), String>,
    param_inst_renames: HashMap<(String, String), String>,
    alias_expr_renames: HashMap<(String, String), Expr>,
}

fn expand_single_instance(
    inst: &InstanceDef,
    sub: &TlaModule,
    parent_consts: &HashSet<String>,
    parent_vars: &HashSet<String>,
    parent_defs: &HashSet<String>,
    is_let_local: bool,
) -> Result<ExpandedInstance, String> {
    let mut alias_renames: HashMap<(String, String), String> = HashMap::new();
    let mut param_inst_renames: HashMap<(String, String), String> = HashMap::new();
    let mut alias_expr_renames: HashMap<(String, String), Expr> = HashMap::new();
    let mut added_defs: Vec<OpDef> = Vec::new();

    // An unaliased INSTANCE imports the target's instance aliases.
    // `I!Thm!2` must name the operator expansion already called `I_Thm`.
    if inst.alias.is_none() {
        for sub_inst in &sub.instances {
            let Some(sub_alias) = &sub_inst.alias else { continue };
            let prefix = format!("{sub_alias}_");
            for def in &sub.defs {
                let Some(rest) = def.name.strip_prefix(&prefix) else { continue };
                if rest.is_empty() {
                    continue;
                }
                alias_renames
                    .entry((sub_alias.clone(), rest.to_string()))
                    .or_insert_with(|| def.name.clone());
            }
        }
    }

    let mut sub_map: HashMap<String, Expr> = HashMap::new();
    for (lhs, rhs) in &inst.substitutions {
        sub_map.insert(lhs.clone(), rhs.clone());
    }
    // Also resolve aliased references to constants/variables of the instanced module
    // (e.g. `N!NoBlock` in MCNano where `NoBlock` is a CONSTANT of `Nano.tla`)!
    if let Some(alias) = &inst.alias {
        for c in &sub.constants {
            match sub_map.get(&c.name) {
                Some(Expr { kind: ExprKind::Ident(n), .. }) => {
                    alias_renames.insert((alias.clone(), c.name.clone()), n.clone());
                }
                Some(expr) if is_let_local => {
                    alias_expr_renames.insert((alias.clone(), c.name.clone()), expr.clone());
                }
                _ => {
                    alias_renames.insert((alias.clone(), c.name.clone()), c.name.clone());
                }
            }
        }
        for v in &sub.variables {
            match sub_map.get(v) {
                Some(Expr { kind: ExprKind::Ident(n), .. }) => {
                    alias_renames.insert((alias.clone(), v.clone()), n.clone());
                }
                Some(expr) if is_let_local => {
                    alias_expr_renames.insert((alias.clone(), v.clone()), expr.clone());
                }
                _ => {
                    alias_renames.insert((alias.clone(), v.clone()), v.clone());
                }
            }
        }
    }

    // Map internal operator definitions of the instanced module to `{alias}_{name}` (or
    // unprefixed `{name}` for unaliased `INSTANCE Mod WITH ...`), unless explicitly substituted
    // or overridden by a same-named constant/var/type in parent.
    let mut to_emit = Vec::new();
    let mut internal_param_ops: HashMap<String, String> = HashMap::new();
    for d in &sub.defs {
        if let Some(rep) = sub_map.get(&d.name) {
            if let Some(alias) = &inst.alias
                && is_let_local
            {
                match &rep.kind {
                    ExprKind::Ident(n) => {
                        alias_renames.insert((alias.clone(), d.name.clone()), n.clone());
                    }
                    _ => {
                        alias_expr_renames.insert((alias.clone(), d.name.clone()), rep.clone());
                    }
                }
            }
            continue;
        }
        if d.params.is_empty()
            && matches!(d.body.kind, ExprKind::NatSet | ExprKind::IntSet)
            && (parent_defs.contains(&d.name) || parent_consts.contains(&d.name))
        {
            continue;
        }
        if (!is_let_local || inst.alias.is_none()) && parent_vars.contains(&d.name) {
            continue;
        }
        if let Some(alias) = &inst.alias {
            let prefixed = format!("{alias}_{}", d.name);
            if !inst.params.is_empty() {
                internal_param_ops.insert(d.name.clone(), prefixed.clone());
                param_inst_renames.insert((alias.clone(), d.name.clone()), prefixed.clone());
                let mut nd = d.clone();
                let mut new_params: Vec<OpParam> = inst.params.clone();
                new_params.extend(nd.params);
                nd.params = new_params;
                to_emit.push((prefixed, nd));
            } else {
                sub_map
                    .insert(d.name.clone(), Expr::new(ExprKind::Ident(prefixed.clone()), d.span));
                alias_renames.insert((alias.clone(), d.name.clone()), prefixed.clone());
                to_emit.push((prefixed, d.clone()));
            }
        } else if is_let_local || !parent_defs.contains(&d.name) {
            to_emit.push((d.name.clone(), d.clone()));
        }
    }

    // The current values of two formals may coincide without their
    // existentially bound successors being the same variable.
    let mut targets = HashSet::new();
    let needs_witnesses = sub.variables.iter().any(|v| {
        let target = match sub_map.get(v).map(|e| &e.kind) {
            Some(ExprKind::Ident(name)) => name,
            None => v,
            _ => return true,
        };
        !parent_vars.contains(target) || !targets.insert(target)
    });
    for (prefixed, mut d) in to_emit {
        let mut local_map = sub_map.clone();
        for p in &d.params {
            local_map.remove(&p.name);
        }
        d.name = prefixed;
        if !inst.params.is_empty() && !internal_param_ops.is_empty() {
            let pnames: Vec<String> = inst.params.iter().map(|p| p.name.clone()).collect();
            d.body = rewrite_param_inst_internal(&d.body, &internal_param_ops, &pnames);
        }
        if needs_witnesses {
            d.body = separate_witnesses(&d.body, sub, false, &mut 4096, 0)?;
        }
        d.body = crate::action::subst_expr(&d.body, &local_map);
        added_defs.push(d);
    }

    Ok(ExpandedInstance { defs: added_defs, alias_renames, param_inst_renames, alias_expr_renames })
}

fn collect_all_idents(expr: &Expr, out: &mut HashSet<String>) {
    if let ExprKind::Ident(n) = &expr.kind {
        out.insert(n.clone());
        return;
    }
    let _ = map_expr_children_mut(expr, &mut |c| {
        collect_all_idents(c, out);
        Expr::new(ExprKind::Bool(false), c.span)
    });
}

#[allow(clippy::too_many_arguments)]
fn expand_let_instances_in_expr(
    expr: &Expr,
    parent_consts: &HashSet<String>,
    parent_vars: &HashSet<String>,
    parent_defs: &HashSet<String>,
    loader: &ModuleLoader,
    visited: &mut HashSet<String>,
) -> Result<Expr, String> {
    if let ExprKind::Let { defs, body } = &expr.kind {
        let mut alias_renames: HashMap<(String, String), String> = HashMap::new();
        let mut param_inst_renames: HashMap<(String, String), String> = HashMap::new();
        let mut alias_expr_renames: HashMap<(String, String), Expr> = HashMap::new();
        let mut tagged_defs: Vec<(OpDef, bool)> = Vec::new();
        let mut had_instance = false;

        for ld in defs {
            let mut rew_body = if !alias_renames.is_empty()
                || !param_inst_renames.is_empty()
                || !alias_expr_renames.is_empty()
            {
                rewrite_alias_refs(
                    &ld.body,
                    &alias_renames,
                    &param_inst_renames,
                    &alias_expr_renames,
                )
            } else {
                ld.body.clone()
            };
            rew_body = expand_let_instances_in_expr(
                &rew_body,
                parent_consts,
                parent_vars,
                parent_defs,
                loader,
                visited,
            )?;

            let mut updated_ld = ld.clone();
            updated_ld.body = rew_body;
            if let Some(inst) = decode_let_instance(&updated_ld) {
                had_instance = true;
                if is_stdlib_module(&inst.module) {
                    continue;
                }
                let sub = load_instance_module(&inst.module, loader, visited)?;
                let expanded = expand_single_instance(
                    &inst,
                    &sub,
                    parent_consts,
                    parent_vars,
                    parent_defs,
                    true,
                )?;
                alias_renames.extend(expanded.alias_renames);
                param_inst_renames.extend(expanded.param_inst_renames);
                alias_expr_renames.extend(expanded.alias_expr_renames);
                for mut d in expanded.defs {
                    d.is_local = true;
                    tagged_defs.push((d, true));
                }
            } else {
                tagged_defs.push((updated_ld, false));
            }
        }

        let mut new_body = if !alias_renames.is_empty()
            || !param_inst_renames.is_empty()
            || !alias_expr_renames.is_empty()
        {
            rewrite_alias_refs(body, &alias_renames, &param_inst_renames, &alias_expr_renames)
        } else {
            (**body).clone()
        };
        new_body = expand_let_instances_in_expr(
            &new_body,
            parent_consts,
            parent_vars,
            parent_defs,
            loader,
            visited,
        )?;

        let final_defs = if had_instance {
            // Keep only user-written LET bindings plus transitively referenced instance defs,
            // preserving declaration order so unused actions/theorems are not evaluated eagerly.
            let mut needed: HashSet<String> = HashSet::new();
            collect_all_idents(&new_body, &mut needed);
            for (d, from_inst) in &tagged_defs {
                if !from_inst {
                    collect_all_idents(&d.body, &mut needed);
                }
            }
            loop {
                let prev = needed.len();
                for (d, from_inst) in &tagged_defs {
                    if *from_inst && needed.contains(&d.name) {
                        collect_all_idents(&d.body, &mut needed);
                    }
                }
                if needed.len() == prev {
                    break;
                }
            }
            tagged_defs
                .into_iter()
                .filter(|(d, from_inst)| !from_inst || needed.contains(&d.name))
                .map(|(d, _)| d)
                .collect()
        } else {
            tagged_defs.into_iter().map(|(d, _)| d).collect()
        };

        return Ok(Expr::new(
            ExprKind::Let { defs: final_defs, body: Box::new(new_body) },
            expr.span,
        ));
    }

    let mut err = None;
    let mapped = map_expr_children_mut(expr, &mut |c| {
        if err.is_some() {
            return c.clone();
        }
        match expand_let_instances_in_expr(
            c,
            parent_consts,
            parent_vars,
            parent_defs,
            loader,
            visited,
        ) {
            Ok(e) => e,
            Err(e) => {
                err = Some(e);
                c.clone()
            }
        }
    });
    err.map_or(Ok(mapped), Err)
}

/// Expand aliased `INSTANCE` declarations (e.g., `V == INSTANCE Voting`,
/// `InChan == INSTANCE Channel WITH Data <- Message, chan <- in`) by loading the target module
/// from `dir`, substituting `WITH` bindings,
/// prefixing its definitions as `{Alias}_{Op}`, and rewriting `Alias!Op` references.
pub fn expand_aliased_instances(merged: &mut TlaModule, dir: &Path) -> Result<(), String> {
    let mut loader = ModuleLoader { repository_root: repository_root(dir), ..Default::default() };
    loader.modules.insert(merged.name.clone(), merged.clone());
    loader.module_dirs.insert(merged.name.clone(), dir.to_path_buf());
    loader.discover(&merged.name, Some(dir))?;
    expand_aliased_instances_rec(merged, &loader, &mut HashSet::new())
}

/// Nearest ancestor of `start` that contains a `.git` entry, the pinned
/// repository checkout an import may be resolved from.
fn repository_root(start: &Path) -> Option<PathBuf> {
    let mut dir = std::path::absolute(start).ok()?;
    loop {
        if dir.join(".git").exists() {
            return Some(dir);
        }
        if !dir.pop() {
            return None;
        }
    }
}

/// Resolve `name` from the repository when it is not beside its importer.
/// Returns `None` when the repository holds no file with that exact name; a
/// name found in more than one place is an error rather than a choice.
fn resolve_in_repository(
    repository: Option<&Path>,
    name: &str,
    local: &Path,
    observer: &mut Option<&mut dyn MigrateObserver>,
) -> Result<Option<PathBuf>, String> {
    let Some(repository) = repository else {
        return Ok(None);
    };
    let Ok(local_abs) = std::path::absolute(local) else {
        return Ok(None);
    };
    let Some(parent) = local_abs.parent() else {
        return Ok(None);
    };
    if !parent.starts_with(repository) {
        return Ok(None);
    }
    let mut matches = Vec::new();
    let mut visited = HashSet::new();
    let mut stack = vec![repository.to_path_buf()];
    let target = format!("{name}.tla");
    while let Some(dir) = stack.pop() {
        // Follow directory symlinks but visit each physical directory once.
        let Ok(canonical) = std::fs::canonicalize(&dir) else { continue };
        if !visited.insert(canonical) {
            continue;
        }
        let Ok(entries) = std::fs::read_dir(&dir) else { continue };
        for entry in entries.flatten() {
            let path = entry.path();
            let Ok(meta) = std::fs::metadata(&path) else { continue };
            if meta.is_dir() {
                if entry.file_name() != ".git" {
                    stack.push(path);
                }
            } else if entry.file_name() == target.as_str() {
                matches.push(path);
            }
        }
    }
    matches.sort();
    match matches.len() {
        0 => Ok(None),
        1 => {
            if let Some(obs) = observer.as_deref_mut() {
                // The importer directory was searched and lacked the module.
                obs.on_missing_probe(local);
                // A later copy elsewhere in the repository would make this
                // resolution ambiguous, a change the manifest cannot see.
                obs.on_incomplete_observation();
            }
            Ok(matches.pop())
        }
        _ => {
            let found: Vec<_> = matches.iter().map(|p| p.display().to_string()).collect();
            Err(format!(
                "ambiguous module {name} in {}: {}",
                repository.display(),
                found.join(", ")
            ))
        }
    }
}

fn expand_aliased_instances_rec(
    merged: &mut TlaModule,
    loader: &ModuleLoader,
    visited: &mut HashSet<String>,
) -> Result<(), String> {
    let instances = merged.instances.clone();
    let parent_consts: HashSet<String> = merged.constants.iter().map(|c| c.name.clone()).collect();
    let parent_vars: HashSet<String> = merged.variables.iter().cloned().collect();
    let parent_defs: HashSet<String> = merged.defs.iter().map(|d| d.name.clone()).collect();

    let mut alias_renames: HashMap<(String, String), String> = HashMap::new();
    let mut param_inst_renames: HashMap<(String, String), String> = HashMap::new();
    let mut added_defs: Vec<OpDef> = Vec::new();

    for inst in &instances {
        if is_stdlib_module(&inst.module) {
            continue;
        }
        // Unaliased `INSTANCE Mod` with NO substitutions is already merged by `load_module_graph`.
        if inst.alias.is_none() && inst.substitutions.is_empty() && inst.params.is_empty() {
            continue;
        }
        let sub = load_instance_module(&inst.module, loader, visited)?;
        let expanded =
            expand_single_instance(inst, &sub, &parent_consts, &parent_vars, &parent_defs, false)?;
        // A module that EXTENDS a shared base re-exports definitions the parent
        // already has, such as `unassigned == CHOOSE n : n \notin Node`. The same
        // expression denotes the same value, so keep the parent's name rather
        // than introducing a second sentinel.
        let mut prefixed_to_orig: HashMap<String, String> = HashMap::new();
        for ((_, orig), prefixed) in &expanded.alias_renames {
            prefixed_to_orig.insert(prefixed.clone(), orig.clone());
        }
        let mut shared: HashMap<String, String> = HashMap::new();
        let mut kept = Vec::new();
        for d in expanded.defs {
            let orig = prefixed_to_orig.get(&d.name);
            if d.params.is_empty()
                && !d.is_theorem
                && !d.is_recursive
                && let Some(orig) = orig
                && merged.defs.iter().any(|p| {
                    p.name == *orig
                        && p.params.is_empty()
                        && !p.is_theorem
                        && !p.is_recursive
                        && p.body == d.body
                })
            {
                shared.insert(d.name.clone(), orig.clone());
                continue;
            }
            kept.push(d);
        }
        alias_renames.extend(expanded.alias_renames.into_iter().map(|(key, target)| {
            let target = shared.get(&target).cloned().unwrap_or(target);
            (key, target)
        }));
        param_inst_renames.extend(expanded.param_inst_renames);
        if !shared.is_empty() {
            let bindings: HashMap<String, Expr> = shared
                .iter()
                .map(|(prefixed, orig)| {
                    (
                        prefixed.clone(),
                        Expr::new(ExprKind::Ident(orig.clone()), crate::ast::Span::default()),
                    )
                })
                .collect();
            for d in &mut kept {
                d.body = crate::action::subst_expr(&d.body, &bindings);
            }
        }
        added_defs.extend(kept);
    }

    let empty_expr_renames = HashMap::new();
    if !alias_renames.is_empty() || !param_inst_renames.is_empty() {
        // Rewrite `Alias!Op`, `Alias!Op(args)`, and parameterized `Alias(a)!Op` in existing defs.
        for d in &mut merged.defs {
            d.body = rewrite_alias_refs(
                &d.body,
                &alias_renames,
                &param_inst_renames,
                &empty_expr_renames,
            );
        }
        for a in &mut merged.assumes {
            a.expr = rewrite_alias_refs(
                &a.expr,
                &alias_renames,
                &param_inst_renames,
                &empty_expr_renames,
            );
        }
    }
    if !added_defs.is_empty() {
        // Prepend instanced defs so type inference sees them before dependent defs.
        let mut existing = std::mem::take(&mut merged.defs);
        added_defs.append(&mut existing);
        merged.defs = added_defs;
    }

    // Expand `LET M == INSTANCE Mod [WITH ...] IN ...` bindings in defs and assumptions.
    let all_parent_defs: HashSet<String> = merged.defs.iter().map(|d| d.name.clone()).collect();
    for d in &mut merged.defs {
        d.body = expand_let_instances_in_expr(
            &d.body,
            &parent_consts,
            &parent_vars,
            &all_parent_defs,
            loader,
            visited,
        )?;
    }
    for a in &mut merged.assumes {
        a.expr = expand_let_instances_in_expr(
            &a.expr,
            &parent_consts,
            &parent_vars,
            &all_parent_defs,
            loader,
            visited,
        )?;
    }

    // Lower higher-order operator calls (e.g. `ChooseOne(S, LAMBDA x : ...)`) and hoist recursive
    // `LET f[x \in S] == ... f[y] ...` definitions into top-level recursive functions, and inline
    // non-recursive parameterized `LET F(x, y) == body IN tail` definitions.
    inline_higher_order_ops(merged);
    inline_let_op_defs(merged);
    hoist_recursive_let_funcs(merged);
    Ok(())
}

// Equality of two nonempty tuples made entirely from copies of the
// same formal, before and after a step, is just equality of that formal.
// Propagate this identity through simple forwarding operators before type
// inference can build an exponentially large nested tuple type.
fn simplify_unchanged_wrappers(module: &mut TlaModule, overrides: &HashMap<String, String>) {
    let mut unchanged = HashSet::new();
    for def in &mut module.defs {
        let [param] = def.params.as_slice() else { continue };
        if def.is_recursive || param.arity != 0 || overrides.contains_key(&def.name) {
            continue;
        }
        let is_param = |e: &Expr| matches!(&e.kind, ExprKind::Ident(n) if n == &param.name);
        match &def.body.kind {
            ExprKind::Infix(InfixOp::Eq, lhs, rhs)
                if matches!(&lhs.kind, ExprKind::Postfix(PostfixOp::Prime, inner) if is_param(inner))
                    && is_param(rhs) => {}
            ExprKind::Apply { callee, args } if matches!(&callee.kind, ExprKind::Ident(n) if unchanged.contains(n)) =>
            {
                let [arg] = args.as_slice() else { continue };
                let ExprKind::TupleLit(items) = &arg.kind else { continue };
                if items.is_empty() || !items.iter().all(is_param) {
                    continue;
                }
                // Keep the left side non-assignable. A compound prime
                // reads an existing successor and cannot bind a free x'.
                let value = Expr::new(ExprKind::TupleLit(vec![items[0].clone()]), arg.span);
                let prime = Expr::new(
                    ExprKind::Postfix(PostfixOp::Prime, Box::new(value.clone())),
                    value.span,
                );
                def.body = Expr::new(
                    ExprKind::Infix(InfixOp::Eq, Box::new(prime), Box::new(value.clone())),
                    def.body.span,
                );
            }
            _ => continue,
        }
        unchanged.insert(def.name.clone());
    }
}

/// TLC addresses a definition's operands with `!1`, `!<<`, `!>>` and `!:`.
/// `!:` is the definition itself; the others are 1-based expression operands.
/// An operator name after `!` is an INSTANCE reference and stays untouched.
fn expand_subexpr_selectors(module: &mut TlaModule) {
    fn selector(expr: &Expr) -> Option<SubexprStep> {
        match &expr.kind {
            ExprKind::Int(n) if *n >= 1 => Some(SubexprStep::Index(*n as usize)),
            ExprKind::Ident(name) => selector_name(name),
            _ => None,
        }
    }
    fn selector_name(name: &str) -> Option<SubexprStep> {
        if let Ok(n) = name.parse::<usize>() {
            return (n >= 1).then_some(SubexprStep::Index(n));
        }
        match name {
            "<<" | "\u{3008}" | "\u{27e8}" => Some(SubexprStep::First),
            ">>" | "\u{3009}" | "\u{27e9}" => Some(SubexprStep::Second),
            ":" => Some(SubexprStep::Identity),
            _ => None,
        }
    }
    fn steps_of(prefix: &[String], op: &Expr) -> Option<(String, Vec<SubexprStep>)> {
        let (head, rest) = prefix.split_first()?;
        let mut steps = Vec::with_capacity(rest.len() + 1);
        for part in rest {
            steps.push(selector_name(part)?);
        }
        steps.push(selector(op)?);
        Some((head.clone(), steps))
    }
    fn operands(expr: &Expr) -> Vec<Expr> {
        match &expr.kind {
            ExprKind::ConjList(_) | ExprKind::Infix(InfixOp::And, _, _) => {
                crate::infer::split_conjuncts(expr).into_iter().cloned().collect()
            }
            ExprKind::DisjList(_) | ExprKind::Infix(InfixOp::Or, _, _) => {
                crate::infer::split_disjuncts(expr).into_iter().cloned().collect()
            }
            ExprKind::Infix(_, left, right)
            | ExprKind::Stutter { action: left, vars: right, .. }
            | ExprKind::Fairness { action: left, vars: right, .. } => {
                vec![(**left).clone(), (**right).clone()]
            }
            ExprKind::Prefix(_, arg) | ExprKind::Postfix(_, arg) => vec![(**arg).clone()],
            ExprKind::If { cond, then_br, else_br } => {
                vec![(**cond).clone(), (**then_br).clone(), (**else_br).clone()]
            }
            _ => Vec::new(),
        }
    }
    fn select(expr: &Expr, step: SubexprStep) -> Option<Expr> {
        match step {
            SubexprStep::Identity => Some(expr.clone()),
            // `P => Q` numbers the operands, not the implication as one conjunct.
            // A plain `!1` on any other formula keeps the emitter's conjunct numbering,
            // where a non-conjunction's only conjunct is the formula itself.
            SubexprStep::Index(n) => {
                if let ExprKind::Infix(InfixOp::Implies, left, right) = &expr.kind {
                    return match n {
                        1 => Some((**left).clone()),
                        2 => Some((**right).clone()),
                        _ => None,
                    };
                }
                let conjs = crate::infer::split_conjuncts(expr);
                if conjs.len() > 1
                    || matches!(
                        expr.kind,
                        ExprKind::ConjList(_) | ExprKind::Infix(InfixOp::And, _, _)
                    )
                {
                    return conjs.get(n - 1).copied().cloned();
                }
                // `(a = b)!1` is `a`, not the whole formula. A name or number has no operand,
                // so `!1` there is the formula the emitter already accepted.
                if let Some(child) = operands(expr).get(n - 1) {
                    return Some(child.clone());
                }
                (n == 1).then(|| expr.clone())
            }
            SubexprStep::First | SubexprStep::Second => {
                let n = if matches!(step, SubexprStep::First) { 1 } else { 2 };
                operands(expr).get(n - 1).cloned()
            }
        }
    }
    fn rewrite(expr: &Expr, defs: &HashMap<String, Expr>, depth: usize) -> Expr {
        if depth > 32 {
            return expr.clone();
        }
        let walked = map_expr_children(expr, &|child| rewrite(child, defs, depth + 1));
        let ExprKind::ModuleRef { prefix, op } = &walked.kind else {
            return walked;
        };
        let Some((head, steps)) = steps_of(prefix, op) else {
            return walked;
        };
        let Some(mut body) = defs.get(&head).cloned() else {
            return walked;
        };
        for step in steps {
            let Some(next) = select(&body, step) else {
                return walked;
            };
            body = next;
        }
        rewrite(&body, defs, depth + 1)
    }

    for _ in 0..module.defs.len().saturating_add(1) {
        let defs: HashMap<String, Expr> = module
            .defs
            .iter()
            .filter(|def| def.params.is_empty())
            .map(|def| (def.name.clone(), def.body.clone()))
            .collect();
        let mut changed = false;
        for def in &mut module.defs {
            let body = rewrite(&def.body, &defs, 0);
            changed |= format!("{body:?}") != format!("{:?}", def.body);
            def.body = body;
        }
        for assume in &mut module.assumes {
            assume.expr = rewrite(&assume.expr, &defs, 0);
        }
        if !changed {
            break;
        }
    }
}

#[derive(Clone, Copy)]
enum SubexprStep {
    Index(usize),
    First,
    Second,
    Identity,
}

/// Inline non-recursive operator calls whose arguments contain primed expressions (e.g.
/// `Send(p, req, memInt, memInt')` where `.cfg` overrides `Send <- MCSend` and
/// `MCSend(p, d, oldMemInt, newMemInt) == newMemInt = <<p, d>>`).
pub fn inline_primed_arg_calls(module: &mut TlaModule, cfg: &crate::cfg::TlcConfig) {
    // `Spec1 == Thm!1` is the theorem's first operand, not a module import.
    // Action recognition only follows names, so resolve the selector first.
    expand_subexpr_selectors(module);
    let mut overrides: HashMap<String, String> = HashMap::new();
    for assign in &cfg.constants {
        if assign.module.is_none()
            && let crate::cfg::AssignKind::Override(target) = &assign.kind
        {
            overrides.insert(assign.name.clone(), target.clone());
        }
    }
    simplify_unchanged_wrappers(module, &overrides);
    primed_projections::inline(module, &overrides);
    // A formal used under prime needs the caller's expression, not its
    // current value. ENABLED binds a successor but still primes the formal.
    let op_defs = module
        .defs
        .iter()
        .map(|d| {
            let mut refs = HashSet::new();
            if !d.params.is_empty() && !d.is_recursive {
                let body = match &d.body.kind {
                    ExprKind::Prefix(PrefixOp::Enabled, inner) => inner,
                    _ => &d.body,
                };
                crate::action::primed_refs(body, &mut refs);
            }
            let primes_formal = d.params.iter().any(|p| refs.contains(&p.name));
            // A value constructor can inspect a field of the successor
            // supplied by another conjunct. Expose that dependency before
            // the assignment scheduler decides which fields need bindings.
            let reads_successor = matches!(
                d.body.kind,
                ExprKind::FuncLit { .. }
                    | ExprKind::RecordLit(_)
                    | ExprKind::TupleLit(_)
                    | ExprKind::SetMap { .. }
                    | ExprKind::SetFilter { .. }
            ) && module.variables.iter().any(|name| refs.contains(name));
            // An operator that only packages its arguments as a tuple can
            // be polymorphic even in a single expression, e.g. (a ++ b) ++ c.
            // Keep every argument exactly once and in evaluation order.
            // A configured replacement is itself a type-inference root.
            // Keep calls visible so its parameter types remain constrained.
            let tuple_constructor = !overrides.values().any(|name| name == &d.name)
                && matches!(&d.body.kind, ExprKind::TupleLit(items)
                if !items.is_empty()
                    && items.len() == d.params.len()
                    && items.iter().zip(&d.params).all(|(item, param)|
                        matches!(&item.kind, ExprKind::Ident(n) if n == &param.name)));
            (d.name.clone(), (d.clone(), primes_formal || reads_successor || tuple_constructor))
        })
        .collect();
    // An action passed as an operator argument must bind the same
    // successor as its caller, including through a named helper.
    let action_argument = crate::infer::action_argument(module);
    for d in &mut module.defs {
        d.body = expand_primed_arg_calls(&d.body, &op_defs, &overrides, &action_argument, 0);
    }
    specialize_recursive_witnesses(module);
}

// A recursive function takes values, but ENABLED rebinds primes in its
// arguments to a different successor. A forwarded n' must refer to that
// inner witness, even when the call is many recursive steps away. Make one
// function per choice of captured state fields, preserving the recursive
// calls and the ordinary argument values everywhere outside ENABLED.
fn specialize_recursive_witnesses(module: &mut TlaModule) {
    fn captures(e: &Expr, names: &mut HashSet<String>) {
        if let ExprKind::Prefix(PrefixOp::Enabled, action) = &e.kind {
            crate::action::free_idents(action, names);
            return;
        }
        map_expr_children_mut(e, &mut |child| {
            captures(child, names);
            Expr::new(ExprKind::Bool(false), child.span)
        });
    }
    fn bind(e: &Expr, def: &OpDef, name: &str, actuals: &HashMap<String, Expr>) -> Expr {
        if let ExprKind::Prefix(PrefixOp::Enabled, _) = &e.kind {
            return crate::action::subst_expr(e, actuals);
        }
        if let ExprKind::Apply { callee, args } = &e.kind
            && matches!(&callee.kind, ExprKind::Ident(n) if n == &def.name)
        {
            if def.params.iter().zip(args).any(|(p, a)| {
                actuals.contains_key(&p.name)
                    && !matches!(&a.kind, ExprKind::Ident(n) if n == &p.name)
            }) {
                return Expr::new(
                    ExprKind::Unsupported(format!(
                        "recursive call changes a primed ENABLED argument of {}",
                        def.name
                    )),
                    e.span,
                );
            }
            let callee = Box::new(Expr::new(ExprKind::Ident(name.to_owned()), callee.span));
            let args = args.iter().map(|a| bind(a, def, name, actuals)).collect();
            return Expr::new(ExprKind::Apply { callee, args }, e.span);
        }
        map_expr_children_mut(e, &mut |child| bind(child, def, name, actuals))
    }
    let mut candidates = HashMap::new();
    for d in &module.defs {
        if !d.is_recursive || d.params.is_empty() {
            continue;
        }
        let mut names = HashSet::new();
        captures(&d.body, &mut names);
        names.retain(|name| d.params.iter().any(|p| name == &p.name));
        if !names.is_empty() {
            candidates.insert(d.name.clone(), (d.clone(), names));
        }
    }
    if candidates.is_empty() {
        return;
    }
    let mut copies = BTreeMap::new();
    let mut used: HashSet<_> = module
        .defs
        .iter()
        .map(|d| d.name.clone())
        .chain(module.variables.iter().cloned())
        .chain(module.constants.iter().map(|c| c.name.clone()))
        .collect();
    let mut specialize = |mut e: Expr| -> Expr {
        let ExprKind::Apply { callee, args } = &mut e.kind else { return e };
        let ExprKind::Ident(n) = &callee.kind else { return e };
        let Some((def, captures)) = candidates.get(n) else { return e };
        let mut key = Vec::new();
        let mut actuals = HashMap::new();
        for (p, a) in def.params.iter().zip(args.iter()) {
            if !captures.contains(&p.name) || !crate::action::expr_has_prime(a) {
                continue;
            }
            if let ExprKind::Postfix(PostfixOp::Prime, arg) = &a.kind
                && let ExprKind::Ident(var) = &arg.kind
                && module.variables.contains(var)
            {
                key.push((p.name.clone(), var.clone()));
                actuals.insert(p.name.clone(), a.clone());
            } else {
                return Expr::new(
                    ExprKind::Unsupported(format!(
                        "compound primed ENABLED argument of recursive operator {n}"
                    )),
                    e.span,
                );
            }
        }
        if key.is_empty() {
            return e;
        }
        let index = copies.len();
        let copy = copies.entry((n.clone(), key)).or_insert_with(|| {
            let mut name = format!("{n}Witness{index}");
            while !used.insert(name.clone()) {
                name.push('_');
            }
            OpDef { body: bind(&def.body, def, &name, &actuals), name, ..def.clone() }
        });
        callee.kind = ExprKind::Ident(copy.name.clone());
        e
    };
    fn rewrite(e: &Expr, specialize: &mut impl FnMut(Expr) -> Expr) -> Expr {
        let expr = map_expr_children_mut(e, &mut |c| rewrite(c, specialize));
        if matches!(expr.kind, ExprKind::Apply { .. }) { specialize(expr) } else { expr }
    }
    for d in &mut module.defs {
        d.body = rewrite(&d.body, &mut specialize);
    }
    module.defs.extend(copies.into_values());
}

// '!' cannot occur inside a source identifier. These names are confined to
// primed occurrences bound by ENABLED and never become fields of State.
pub(crate) const INSTANCE_WITNESS: &str = "!witness!";

fn separate_witnesses(
    e: &Expr,
    module: &TlaModule,
    active: bool,
    remaining: &mut usize,
    depth: usize,
) -> Result<Expr, String> {
    if active {
        if *remaining == 0 || depth > 64 {
            return Err("recursive or oversized ENABLED in a non-injective INSTANCE".into());
        }
        *remaining -= 1;
        let witness =
            |name: &str| Expr::new(ExprKind::Ident(format!("{INSTANCE_WITNESS}{name}")), e.span);
        match &e.kind {
            ExprKind::Postfix(PostfixOp::Prime, a)
                if let ExprKind::Ident(n) = &a.kind
                    && module.variables.contains(n) =>
            {
                return Ok(Expr::new(
                    ExprKind::Postfix(PostfixOp::Prime, Box::new(witness(n))),
                    e.span,
                ));
            }
            ExprKind::Prefix(PrefixOp::Unchanged, a)
                if let ExprKind::Ident(n) = &a.kind
                    && module.variables.contains(n) =>
            {
                let prime =
                    Expr::new(ExprKind::Postfix(PostfixOp::Prime, Box::new(witness(n))), e.span);
                return Ok(Expr::new(
                    ExprKind::Infix(InfixOp::Eq, Box::new(prime), a.clone()),
                    e.span,
                ));
            }
            ExprKind::Prefix(PrefixOp::Unchanged, a) if let ExprKind::TupleLit(items) = &a.kind => {
                let parts = items
                    .iter()
                    .map(|item| {
                        Expr::new(
                            ExprKind::Prefix(PrefixOp::Unchanged, Box::new(item.clone())),
                            item.span,
                        )
                    })
                    .collect();
                return separate_witnesses(
                    &Expr::new(ExprKind::ConjList(parts), e.span),
                    module,
                    true,
                    remaining,
                    depth + 1,
                );
            }
            ExprKind::Apply { callee, args }
                if let ExprKind::Ident(n) = &callee.kind
                    && let Some(def) = module.defs.iter().find(|d| {
                        d.name == *n
                            && d.params.len() == args.len()
                            && d.params.iter().all(|p| p.arity == 0)
                    }) =>
            {
                let bindings =
                    def.params.iter().zip(args).map(|(p, a)| (p.name.clone(), a.clone())).collect();
                let expanded = crate::action::subst_expr(&def.body, &bindings);
                return separate_witnesses(&expanded, module, true, remaining, depth + 1);
            }
            ExprKind::Ident(n)
                if let Some(def) =
                    module.defs.iter().find(|d| d.name == *n && d.params.is_empty()) =>
            {
                return separate_witnesses(&def.body, module, true, remaining, depth + 1);
            }
            _ => {}
        }
    }
    if let ExprKind::Fairness { vars, action, instance_guard: None, .. } = &e.kind {
        // WF_v(A) and SF_v(A) use two different relations. Taken edges
        // evaluate A and v after substitution. ENABLED <<A>>_v binds each
        // source variable's successor independently, even if two current
        // values are the same expression of an outer state variable.
        let relation = separate_witnesses(action, module, true, remaining, depth + 1)?;
        let view = separate_witnesses(vars, module, true, remaining, depth + 1)?;
        let primes = module
            .variables
            .iter()
            .map(|name| {
                let id = Expr::new(ExprKind::Ident(format!("{INSTANCE_WITNESS}{name}")), e.span);
                let prime = Expr::new(ExprKind::Postfix(PostfixOp::Prime, Box::new(id)), e.span);
                (name.clone(), prime)
            })
            .collect();
        let next = crate::action::subst_expr(&view, &primes);
        let changed =
            Expr::new(ExprKind::Infix(InfixOp::Neq, Box::new(next), Box::new(view)), e.span);
        let guard = Expr::new(ExprKind::ConjList(vec![relation, changed]), e.span);
        let mut fair = e.clone();
        if let ExprKind::Fairness { instance_guard, .. } = &mut fair.kind {
            *instance_guard = Some(Box::new(guard));
        }
        return Ok(fair);
    }
    let child_active = active || matches!(&e.kind, ExprKind::Prefix(PrefixOp::Enabled, _));
    let mut error = None;
    let result = map_expr_children_mut(e, &mut |child| match separate_witnesses(
        child,
        module,
        child_active,
        remaining,
        depth + 1,
    ) {
        Ok(mapped) => mapped,
        Err(err) => {
            error = Some(err);
            child.clone()
        }
    });
    error.map_or(Ok(result), Err)
}

fn expand_primed_arg_calls(
    expr: &Expr,
    op_defs: &HashMap<String, (OpDef, bool)>,
    overrides: &HashMap<String, String>,
    action_argument: &impl Fn(&Expr) -> bool,
    depth: usize,
) -> Expr {
    if depth > 8 {
        return expr.clone();
    }
    // A primed chain of value aliases still binds a successor field.
    // Resolve only direct identifier forwarding before action recognition,
    // leaving computed expressions and unrelated LET definitions alone.
    if let ExprKind::Postfix(PostfixOp::Prime, value) = &expr.kind
        && let ExprKind::Let { defs, body } = &value.kind
        && !defs.is_empty()
        && let Some(target) = defs.iter().rev().try_fold(body.as_ref(), |target, def| {
            (def.params.is_empty()
                && matches!(&target.kind, ExprKind::Ident(n) if n == &def.name)
                && matches!(def.body.kind, ExprKind::Ident(_)))
            .then_some(&def.body)
        })
    {
        let prime = ExprKind::Postfix(PostfixOp::Prime, Box::new(target.clone()));
        return Expr::new(prime, expr.span);
    }
    // Scope-only wrappers no longer affect any remaining lowering passes.
    if let ExprKind::Let { defs, body } = &expr.kind
        && defs.is_empty()
    {
        return expand_primed_arg_calls(body, op_defs, overrides, action_argument, depth);
    }
    if let ExprKind::Apply { callee, args } = &expr.kind
        && let ExprKind::Ident(fname) = &callee.kind
    {
        let resolved = overrides.get(fname).unwrap_or(fname);
        if let Some((def, primes_formal)) = op_defs.get(resolved)
            // Recursion must keep its call boundary. Substituting an actual
            // containing a prime can duplicate the entire argument tree on
            // every self-call. The emitter resolves primes at the call site.
            && !def.is_recursive
            && (*primes_formal || args.iter().any(action_argument))
            && def.params.len() == args.len()
            && def.params.iter().all(|p| p.arity == 0)
        {
            let mut val_map: HashMap<String, Expr> = HashMap::new();
            for (p, a) in def.params.iter().zip(args.iter()) {
                val_map.insert(
                    p.name.clone(),
                    expand_primed_arg_calls(a, op_defs, overrides, action_argument, depth + 1),
                );
            }
            let subst = crate::action::subst_expr(&def.body, &val_map);
            return expand_primed_arg_calls(&subst, op_defs, overrides, action_argument, depth + 1);
        }
    }
    map_expr_children(expr, &|c| {
        expand_primed_arg_calls(c, op_defs, overrides, action_argument, depth)
    })
}

/// Inline non-recursive parameterized `LET F(x, y) == body IN tail` operator definitions
/// (e.g. `PaxosCommit`'s `LET Decided(rm, v) == ...`, `CarTalkPuzzle`'s `LET SolutionFor(w, B) == ...`).
pub fn inline_let_op_defs(module: &mut TlaModule) {
    for d in &mut module.defs {
        d.body = inline_let_ops_in_expr(&d.body, 0);
    }
    for a in &mut module.assumes {
        a.expr = inline_let_ops_in_expr(&a.expr, 0);
    }
}

fn inline_let_ops_in_expr(expr: &Expr, depth: usize) -> Expr {
    if depth > 12 {
        return expr.clone();
    }
    let sp = expr.span;
    if let ExprKind::Let { defs, body } = &expr.kind {
        let mut remaining = Vec::new();
        let mut local_ops: HashMap<String, OpDef> = HashMap::new();
        for ld in defs {
            let mut rew_body = inline_let_ops_in_expr(&ld.body, depth + 1);
            if !local_ops.is_empty() {
                rew_body = expand_local_op_calls(&rew_body, &local_ops, depth + 1);
            }
            if !ld.params.is_empty() && !expr_mentions_ident(&rew_body, &ld.name) {
                let mut nd = ld.clone();
                nd.body = rew_body;
                local_ops.insert(ld.name.clone(), nd);
            } else {
                let mut nd = ld.clone();
                nd.body = rew_body;
                remaining.push(nd);
            }
        }
        let mut new_body = inline_let_ops_in_expr(body, depth + 1);
        if !local_ops.is_empty() {
            new_body = expand_local_op_calls(&new_body, &local_ops, depth + 1);
        }
        // Retain the LET boundary until configured property levels are checked.
        return Expr::new(ExprKind::Let { defs: remaining, body: Box::new(new_body) }, sp);
    }
    map_expr_children(expr, &|c| inline_let_ops_in_expr(c, depth))
}

fn expand_local_op_calls(expr: &Expr, local_ops: &HashMap<String, OpDef>, depth: usize) -> Expr {
    if depth > 16 {
        return expr.clone();
    }
    // Convert bare 1+-arg local `LET` operator references passed to higher-order builtins
    // (e.g. `SelectSeq(pending, Filter)` where `LET Filter(e) == e # cmd`) into a `Lambda`!
    if let ExprKind::Ident(n) = &expr.kind
        && let Some(def) = local_ops.get(n)
        && !def.params.is_empty()
    {
        return Expr::new(
            ExprKind::Lambda {
                params: def.params.iter().map(|p| p.name.clone()).collect(),
                body: Box::new(expand_local_op_calls(&def.body, local_ops, depth + 1)),
            },
            expr.span,
        );
    }
    if let ExprKind::Apply { callee, args } = &expr.kind
        && let ExprKind::Ident(n) = &callee.kind
        && let Some(def) = local_ops.get(n)
        && def.params.len() == args.len()
    {
        let rew_args: Vec<Expr> =
            args.iter().map(|a| expand_local_op_calls(a, local_ops, depth + 1)).collect();
        let mut val_map = HashMap::new();
        let mut fn_map = HashMap::new();
        for (p, a) in def.params.iter().zip(rew_args) {
            if p.arity > 0 {
                fn_map.insert(p.name.clone(), a);
            } else {
                val_map.insert(p.name.clone(), a);
            }
        }
        let subst = subst_ho_expr(&def.body, &val_map, &fn_map, depth + 1);
        return expand_local_op_calls(&subst, local_ops, depth + 1);
    }
    map_expr_children(expr, &|c| expand_local_op_calls(c, local_ops, depth))
}

/// Only the standard fold has a dedicated implementation in the emitter.
/// A user-defined recursive operator with the same name may, for example,
/// use a different base case or pass the accumulator second.
fn standard_set_fold(def: &OpDef) -> bool {
    fn ident(expr: &Expr, name: &str) -> bool {
        matches!(&expr.kind, ExprKind::Ident(id) if id == name)
    }
    let [op, acc, set] = def.params.as_slice() else { return false };
    if def.name != "FoldSet" || (op.arity, acc.arity, set.arity) != (2, 0, 0) {
        return false;
    }
    let ExprKind::If { cond, then_br, else_br } = &def.body.kind else { return false };
    let ExprKind::Infix(InfixOp::Eq, lhs, rhs) = &cond.kind else { return false };
    if !ident(lhs, &set.name)
        || !matches!(&rhs.kind, ExprKind::SetLit(items) if items.is_empty())
        || !ident(then_br, &acc.name)
    {
        return false;
    }
    let ExprKind::Let { defs, body } = &else_br.kind else { return false };
    let [chosen] = defs.as_slice() else { return false };
    if !chosen.params.is_empty()
        || def.params.iter().any(|p| p.name == chosen.name)
        || !matches!(&chosen.body.kind,
            ExprKind::Choose { pat: BoundPat::Ident(_), domain: Some(domain), body }
            if ident(domain, &set.name) && matches!(body.kind, ExprKind::Bool(true)))
    {
        return false;
    }
    // The community module also spells the remainder as a local
    // definition: LET T == S \ {w} IN FoldSet(Op, Op(v, w), T).
    let (body, alias) = match &body.kind {
        ExprKind::Let { defs, body } => {
            let [alias] = defs.as_slice() else { return false };
            if !alias.params.is_empty()
                || alias.is_recursive
                || alias.name == chosen.name
                || alias.name == def.name
                || def.params.iter().any(|p| p.name == alias.name)
            {
                return false;
            }
            (body, Some(alias))
        }
        _ => (body, None),
    };
    let ExprKind::Apply { callee, args } = &body.kind else { return false };
    let [f, next, rest] = args.as_slice() else { return false };
    let ExprKind::Apply { callee: combine, args: pair } = &next.kind else { return false };
    let rest = match alias {
        Some(d) if ident(rest, &d.name) => &d.body,
        Some(_) => return false,
        None => rest,
    };
    let ExprKind::Infix(InfixOp::SetMinus, original, removed) = &rest.kind else { return false };
    ident(callee, &def.name)
        && ident(f, &op.name)
        && ident(combine, &op.name)
        && matches!(pair.as_slice(), [a, b] if ident(a, &acc.name) && ident(b, &chosen.name))
        && ident(original, &set.name)
        && matches!(&removed.kind, ExprKind::SetLit(xs)
            if matches!(xs.as_slice(), [x] if ident(x, &chosen.name)))
}

/// Inline calls to operators with higher-order parameters (`P(_)`, `Op(_, _)`) and beta-reduce
/// `LAMBDA` / operator-reference arguments so Spock doesn't need higher-order function values.
pub fn inline_higher_order_ops(module: &mut TlaModule) {
    // Strip any unexpanded LET-bound instance sentinels (e.g. in `migrate_str`, which skips
    // `expand_aliased_instances`) so unresolved `M!Op` references reach the emitter cleanly.
    strip_unexpanded_let_instances(module);
    let mut ho_defs: HashMap<String, OpDef> = module
        .defs
        .iter()
        .filter(|d| d.params.iter().any(|p| p.arity > 0))
        .map(|d| (d.name.clone(), d.clone()))
        .collect();
    if ho_defs.is_empty() {
        return;
    }
    // Local or synthesized operators can mention themselves without
    // carrying a top-level RECURSIVE declaration. Check each body once.
    for def in ho_defs.values_mut() {
        def.is_recursive |= expr_mentions_ident(&def.body, &def.name);
    }
    // Rewrite higher-order definition bodies to a fixpoint so calls from one
    // HO operator to another inline cleanly and mutual recursion is detected.
    let max_passes = ho_defs.len().min(16);
    for _ in 0..max_passes {
        let snapshot = ho_defs.clone();
        let mut changed = false;
        for (name, def) in &mut ho_defs {
            if def.is_recursive {
                continue;
            }
            let mut expanding = vec![name.clone()];
            let rewritten = rewrite_ho_calls(&def.body, &snapshot, 0, &mut expanding);
            if format!("{rewritten:?}") != format!("{:?}", def.body) {
                def.body = rewritten;
                changed = true;
            }
            def.is_recursive |= expr_mentions_ident(&def.body, &def.name);
        }
        if !changed {
            break;
        }
    }
    for d in &mut module.defs {
        if ho_defs.contains_key(&d.name) {
            continue;
        }
        let mut expanding = Vec::new();
        d.body = rewrite_ho_calls(&d.body, &ho_defs, 0, &mut expanding);
    }
    for a in &mut module.assumes {
        let mut expanding = Vec::new();
        a.expr = rewrite_ho_calls(&a.expr, &ho_defs, 0, &mut expanding);
    }
    // Preserve the recursive Apply nodes for consumers of the AST. An
    // unsupported declaration must not fall through to a builtin with
    // the same name when the emitter reaches a call.
    for (name, def) in &ho_defs {
        if def.is_recursive && !standard_set_fold(def) {
            module.unsupported_recursive_ops.insert(name.clone());
        }
    }
    module.defs.retain(|d| !ho_defs.contains_key(&d.name));
}

fn rewrite_ho_calls(
    expr: &Expr,
    ho_defs: &HashMap<String, OpDef>,
    depth: usize,
    expanding: &mut Vec<String>,
) -> Expr {
    if depth > 8 {
        return expr.clone();
    }
    if let ExprKind::Apply { callee, args } = &expr.kind
        && let ExprKind::Ident(name) = &callee.kind
        && let Some(def) = ho_defs.get(name)
        && def.params.len() == args.len()
    {
        // Only rewrite arguments for recursive calls. Expanding their
        // bodies here would duplicate arguments exponentially.
        let recursive = def.is_recursive || expanding.iter().any(|n| n == name);
        let rew_args: Vec<Expr> =
            args.iter().map(|a| rewrite_ho_calls(a, ho_defs, depth + 1, expanding)).collect();
        if recursive {
            return Expr::new(
                ExprKind::Apply { callee: callee.clone(), args: rew_args },
                expr.span,
            );
        }
        let mut val_map: HashMap<String, Expr> = HashMap::new();
        let mut fn_map: HashMap<String, Expr> = HashMap::new();
        for (p, a) in def.params.iter().zip(rew_args) {
            if p.arity > 0 {
                fn_map.insert(p.name.clone(), a);
            } else {
                val_map.insert(p.name.clone(), a);
            }
        }
        let body = instantiate_ho_body(&def.body, &val_map, &fn_map, depth + 1);
        expanding.push(name.clone());
        let result = rewrite_ho_calls(&body, ho_defs, depth + 1, expanding);
        expanding.pop();
        return result;
    }
    map_expr_children_mut(expr, &mut |c| rewrite_ho_calls(c, ho_defs, depth, expanding))
}

// An actual argument may refer to state variables declared after the
// operator definition. Freshen local binders before either substitution,
// including the second substitution when an actual lambda is applied.
fn instantiate_ho_body(
    body: &Expr,
    val_map: &HashMap<String, Expr>,
    fn_map: &HashMap<String, Expr>,
    depth: usize,
) -> Expr {
    let mut free = HashSet::new();
    for arg in val_map.values().chain(fn_map.values()) {
        crate::action::free_idents(arg, &mut free);
    }
    if free.is_empty() {
        return subst_ho_expr(body, val_map, fn_map, depth);
    }
    let fresh = crate::action::avoid_action_capture(body, free);
    subst_ho_expr(&fresh, val_map, fn_map, depth)
}

fn subst_ho_expr(
    expr: &Expr,
    val_map: &HashMap<String, Expr>,
    fn_map: &HashMap<String, Expr>,
    depth: usize,
) -> Expr {
    if depth > 12 {
        return expr.clone();
    }
    let sp = expr.span;
    match &expr.kind {
        ExprKind::Ident(n) => {
            if let Some(rep) = val_map.get(n) {
                return rep.clone();
            }
            if let Some(rep) = fn_map.get(n) {
                return rep.clone();
            }
            expr.clone()
        }
        ExprKind::Apply { callee, args } => {
            let new_args: Vec<Expr> =
                args.iter().map(|a| subst_ho_expr(a, val_map, fn_map, depth)).collect();
            if let ExprKind::Ident(n) = &callee.kind
                && let Some(ho_arg) = fn_map.get(n)
            {
                match &ho_arg.kind {
                    ExprKind::Lambda { params, body } if params.len() == new_args.len() => {
                        let mut inner_vals: HashMap<String, Expr> = HashMap::new();
                        for (p, a) in params.iter().zip(new_args) {
                            inner_vals.insert(p.clone(), a);
                        }
                        return instantiate_ho_body(body, &inner_vals, &HashMap::new(), depth + 1);
                    }
                    _ => {
                        return Expr::new(
                            ExprKind::Apply { callee: Box::new(ho_arg.clone()), args: new_args },
                            sp,
                        );
                    }
                }
            }
            Expr::new(
                ExprKind::Apply {
                    callee: Box::new(subst_ho_expr(callee, val_map, fn_map, depth)),
                    args: new_args,
                },
                sp,
            )
        }
        ExprKind::Quant { kind, bounds, body } => {
            let mut inner_vals = val_map.clone();
            let mut inner_fns = fn_map.clone();
            let new_bounds: Vec<QuantBound> = bounds
                .iter()
                .map(|b| {
                    let dom = subst_ho_expr(&b.domain, &inner_vals, &inner_fns, depth);
                    for p in &b.pats {
                        for n in p.names() {
                            inner_vals.remove(n);
                            inner_fns.remove(n);
                        }
                    }
                    QuantBound { pats: b.pats.clone(), domain: dom }
                })
                .collect();
            Expr::new(
                ExprKind::Quant {
                    kind: *kind,
                    bounds: new_bounds,
                    body: Box::new(subst_ho_expr(body, &inner_vals, &inner_fns, depth)),
                },
                sp,
            )
        }
        ExprKind::UnboundedQuant { kind, vars, body } => {
            let mut inner_vals = val_map.clone();
            let mut inner_fns = fn_map.clone();
            for v in vars {
                inner_vals.remove(v);
                inner_fns.remove(v);
            }
            Expr::new(
                ExprKind::UnboundedQuant {
                    kind: *kind,
                    vars: vars.clone(),
                    body: Box::new(subst_ho_expr(body, &inner_vals, &inner_fns, depth)),
                },
                sp,
            )
        }
        ExprKind::TemporalQuant { kind, vars, body } => {
            let mut inner_vals = val_map.clone();
            let mut inner_fns = fn_map.clone();
            for v in vars {
                inner_vals.remove(v);
                inner_fns.remove(v);
            }
            Expr::new(
                ExprKind::TemporalQuant {
                    kind: *kind,
                    vars: vars.clone(),
                    body: Box::new(subst_ho_expr(body, &inner_vals, &inner_fns, depth)),
                },
                sp,
            )
        }
        ExprKind::Choose { pat, domain, body } => {
            let dom = domain.as_ref().map(|d| Box::new(subst_ho_expr(d, val_map, fn_map, depth)));
            let mut inner_vals = val_map.clone();
            let mut inner_fns = fn_map.clone();
            for n in pat.names() {
                inner_vals.remove(n);
                inner_fns.remove(n);
            }
            Expr::new(
                ExprKind::Choose {
                    pat: pat.clone(),
                    domain: dom,
                    body: Box::new(subst_ho_expr(body, &inner_vals, &inner_fns, depth)),
                },
                sp,
            )
        }
        ExprKind::SetFilter { bound, filter } => {
            let dom = subst_ho_expr(&bound.domain, val_map, fn_map, depth);
            let mut inner_vals = val_map.clone();
            let mut inner_fns = fn_map.clone();
            for p in &bound.pats {
                for n in p.names() {
                    inner_vals.remove(n);
                    inner_fns.remove(n);
                }
            }
            Expr::new(
                ExprKind::SetFilter {
                    bound: Box::new(QuantBound { pats: bound.pats.clone(), domain: dom }),
                    filter: Box::new(subst_ho_expr(filter, &inner_vals, &inner_fns, depth)),
                },
                sp,
            )
        }
        ExprKind::SetMap { expr: body, bounds } => {
            let mut inner_vals = val_map.clone();
            let mut inner_fns = fn_map.clone();
            let new_bounds: Vec<QuantBound> = bounds
                .iter()
                .map(|b| {
                    let dom = subst_ho_expr(&b.domain, &inner_vals, &inner_fns, depth);
                    for p in &b.pats {
                        for n in p.names() {
                            inner_vals.remove(n);
                            inner_fns.remove(n);
                        }
                    }
                    QuantBound { pats: b.pats.clone(), domain: dom }
                })
                .collect();
            Expr::new(
                ExprKind::SetMap {
                    expr: Box::new(subst_ho_expr(body, &inner_vals, &inner_fns, depth)),
                    bounds: new_bounds,
                },
                sp,
            )
        }
        ExprKind::FuncLit { bounds, body } => {
            let mut inner_vals = val_map.clone();
            let mut inner_fns = fn_map.clone();
            let new_bounds: Vec<QuantBound> = bounds
                .iter()
                .map(|b| {
                    let dom = subst_ho_expr(&b.domain, &inner_vals, &inner_fns, depth);
                    for p in &b.pats {
                        for n in p.names() {
                            inner_vals.remove(n);
                            inner_fns.remove(n);
                        }
                    }
                    QuantBound { pats: b.pats.clone(), domain: dom }
                })
                .collect();
            Expr::new(
                ExprKind::FuncLit {
                    bounds: new_bounds,
                    body: Box::new(subst_ho_expr(body, &inner_vals, &inner_fns, depth)),
                },
                sp,
            )
        }
        ExprKind::Let { defs, body } => {
            let mut inner_vals = val_map.clone();
            let mut inner_fns = fn_map.clone();
            let mut new_defs = Vec::with_capacity(defs.len());
            for ld in defs {
                let mut d_vals = inner_vals.clone();
                let mut d_fns = inner_fns.clone();
                for p in &ld.params {
                    d_vals.remove(&p.name);
                    d_fns.remove(&p.name);
                }
                let mut nd = ld.clone();
                nd.body = subst_ho_expr(&ld.body, &d_vals, &d_fns, depth);
                inner_vals.remove(&ld.name);
                inner_fns.remove(&ld.name);
                new_defs.push(nd);
            }
            Expr::new(
                ExprKind::Let {
                    defs: new_defs,
                    body: Box::new(subst_ho_expr(body, &inner_vals, &inner_fns, depth)),
                },
                sp,
            )
        }
        ExprKind::Lambda { params, body } => {
            let mut inner_vals = val_map.clone();
            let mut inner_fns = fn_map.clone();
            for p in params {
                inner_vals.remove(p);
                inner_fns.remove(p);
            }
            Expr::new(
                ExprKind::Lambda {
                    params: params.clone(),
                    body: Box::new(subst_ho_expr(body, &inner_vals, &inner_fns, depth)),
                },
                sp,
            )
        }
        _ => map_expr_children(expr, &|c| subst_ho_expr(c, val_map, fn_map, depth)),
    }
}

/// Hoist recursive `LET f[x \in S] == ... f[y] ... IN tail` into top-level recursive `OpDef`s
/// `{parent}_{f}(x, ...)` and rewrite `f[arg]` into `{parent}_{f}(arg, ...)`.
pub fn hoist_recursive_let_funcs(module: &mut TlaModule) {
    hoist_recursive_functions(module, true);
}

fn hoist_recursive_functions(module: &mut TlaModule, include_top_level: bool) {
    let mut hoisted: Vec<OpDef> = Vec::new();
    let existing_names: HashSet<String> = module.defs.iter().map(|d| d.name.clone()).collect();
    let mut used_names = existing_names;
    for d in &mut module.defs {
        // Hoist top-level recursive function defs `f[x \in S] == ... f[y] ...` (e.g.
        // `nat2node[i \in 0..N-1]` in `EWD998ChanID`) into `f_rec(x)` + `f == [x \in S |-> f_rec(x)]`.
        if include_top_level
            && d.params.is_empty()
            && let ExprKind::FuncLit { bounds, body: fbody } = &d.body.kind
            && bounds.len() == 1
            && bounds[0].pats.len() == 1
            && let BoundPat::Ident(pname) = &bounds[0].pats[0]
            && expr_mentions_ident(fbody, &d.name)
        {
            let mut fn_name = format!("{}_rec", d.name);
            let mut idx = 2;
            while !used_names.insert(fn_name.clone()) {
                fn_name = format!("{}_rec_{idx}", d.name);
                idx += 1;
            }
            let new_fbody = rewrite_func_apply_to_call(fbody, &d.name, &fn_name, &[]);
            hoisted.push(OpDef {
                name: fn_name.clone(),
                params: vec![OpParam { name: pname.clone(), arity: 0 }],
                body: new_fbody,
                is_local: d.is_local,
                is_recursive: true,
                is_theorem: false,
                span: d.span,
            });
            d.body = Expr::new(
                ExprKind::FuncLit {
                    bounds: bounds.clone(),
                    body: Box::new(Expr::new(
                        ExprKind::Apply {
                            callee: Box::new(Expr::new(ExprKind::Ident(fn_name), d.span)),
                            args: vec![Expr::new(ExprKind::Ident(pname.clone()), d.span)],
                        },
                        d.span,
                    )),
                },
                d.span,
            );
        }
        let outer_params: Vec<String> = d.params.iter().map(|p| p.name.clone()).collect();
        d.body =
            hoist_rec_let_in_expr(&d.body, &d.name, &outer_params, &mut used_names, &mut hoisted);
    }
    for (ai, a) in module.assumes.iter_mut().enumerate() {
        let pname = format!("assume_{}", ai + 1);
        a.expr = hoist_rec_let_in_expr(&a.expr, &pname, &[], &mut used_names, &mut hoisted);
    }
    if !hoisted.is_empty() {
        let mut existing = std::mem::take(&mut module.defs);
        hoisted.append(&mut existing);
        module.defs = hoisted;
    }
}

fn hoist_rec_let_in_expr(
    expr: &Expr,
    parent_name: &str,
    outer_params: &[String],
    used_names: &mut HashSet<String>,
    hoisted: &mut Vec<OpDef>,
) -> Expr {
    let sp = expr.span;
    if let ExprKind::Let { defs, body } = &expr.kind {
        let mut remaining_defs: Vec<OpDef> = Vec::new();
        let mut rewrites: Vec<(String, String, Vec<String>)> = Vec::new();
        let mut op_rewrites: Vec<(String, String, Vec<String>)> = Vec::new();
        let mut prior_zero_defs: HashMap<String, Expr> = HashMap::new();
        for ld in defs {
            if ld.params.is_empty()
                && let ExprKind::FuncLit { bounds, body: fbody } = &ld.body.kind
                && !bounds.is_empty()
                && bounds.iter().all(|b| b.pats.len() == 1)
                && expr_mentions_ident(fbody, &ld.name)
            {
                let mut param_names: Vec<String> = Vec::new();
                for b in bounds {
                    match &b.pats[0] {
                        BoundPat::Ident(n) => param_names.push(n.clone()),
                        BoundPat::Tuple(ns) => param_names.extend(ns.iter().cloned()),
                    }
                }
                let mut fn_name = format!("{parent_name}_{}", ld.name);
                let mut idx = 2;
                while !used_names.insert(fn_name.clone()) {
                    fn_name = format!("{parent_name}_{}_{idx}", ld.name);
                    idx += 1;
                }
                let fbody_inlined = if prior_zero_defs.is_empty() {
                    (**fbody).clone()
                } else {
                    crate::action::subst_expr(fbody, &prior_zero_defs)
                };
                let captured: Vec<String> = outer_params
                    .iter()
                    .filter(|op| {
                        !param_names.contains(*op) && expr_mentions_ident(&fbody_inlined, op)
                    })
                    .cloned()
                    .collect();
                let mut new_fbody =
                    rewrite_func_apply_to_call(&fbody_inlined, &ld.name, &fn_name, &captured);
                for (old_f, new_f, cap) in &rewrites {
                    new_fbody = rewrite_func_apply_to_call(&new_fbody, old_f, new_f, cap);
                }
                for (old_o, new_o, cap) in &op_rewrites {
                    new_fbody = rewrite_op_apply_to_call(&new_fbody, old_o, new_o, cap);
                }
                let mut params: Vec<OpParam> =
                    param_names.into_iter().map(|name| OpParam { name, arity: 0 }).collect();
                for c in &captured {
                    params.push(OpParam { name: c.clone(), arity: 0 });
                }
                // Keep the value form for uses such as IN f or DOMAIN f. A
                // point lookup still rewrites to the helper below, so unused
                // members of the domain are never evaluated for that lookup.
                let mut value = ld.clone();
                let args = params
                    .iter()
                    .map(|p| Expr::new(ExprKind::Ident(p.name.clone()), ld.span))
                    .collect();
                let call = ExprKind::Apply {
                    callee: Box::new(Expr::new(ExprKind::Ident(fn_name.clone()), ld.span)),
                    args,
                };
                value.body = Expr::new(
                    ExprKind::FuncLit {
                        bounds: bounds.clone(),
                        body: Box::new(Expr::new(call, ld.span)),
                    },
                    ld.span,
                );
                remaining_defs.push(value);
                hoisted.push(OpDef {
                    name: fn_name.clone(),
                    params,
                    body: new_fbody,
                    is_local: true,
                    is_recursive: true,
                    is_theorem: false,
                    span: ld.span,
                });
                rewrites.push((ld.name.clone(), fn_name, captured));
            } else if !ld.params.is_empty() && expr_mentions_ident(&ld.body, &ld.name) {
                // Hoist recursive local `LET` operators (e.g. `LET RECURSIVE IsLexLeq(s1, s2, i) == ...`
                // in ZSequences, `LET RECURSIVE RS(F, D) == ...` in ReachabilityTest) into top-level defs!
                let mut fn_name = format!("{parent_name}_{}", ld.name);
                let mut idx = 2;
                while !used_names.insert(fn_name.clone()) {
                    fn_name = format!("{parent_name}_{}_{idx}", ld.name);
                    idx += 1;
                }
                let param_names: HashSet<String> =
                    ld.params.iter().map(|p| p.name.clone()).collect();
                let body_inlined = if prior_zero_defs.is_empty() {
                    ld.body.clone()
                } else {
                    let mut sub = prior_zero_defs.clone();
                    for p in &param_names {
                        sub.remove(p);
                    }
                    crate::action::subst_expr(&ld.body, &sub)
                };
                let captured: Vec<String> = outer_params
                    .iter()
                    .filter(|op| {
                        !param_names.contains(*op) && expr_mentions_ident(&body_inlined, op)
                    })
                    .cloned()
                    .collect();
                let mut new_fbody =
                    rewrite_op_apply_to_call(&body_inlined, &ld.name, &fn_name, &captured);
                for (old_f, new_f, cap) in &rewrites {
                    new_fbody = rewrite_func_apply_to_call(&new_fbody, old_f, new_f, cap);
                }
                for (old_o, new_o, cap) in &op_rewrites {
                    new_fbody = rewrite_op_apply_to_call(&new_fbody, old_o, new_o, cap);
                }
                let mut params = ld.params.clone();
                for c in &captured {
                    params.push(OpParam { name: c.clone(), arity: 0 });
                }
                hoisted.push(OpDef {
                    name: fn_name.clone(),
                    params,
                    body: new_fbody,
                    is_local: true,
                    is_recursive: true,
                    is_theorem: false,
                    span: ld.span,
                });
                op_rewrites.push((ld.name.clone(), fn_name, captured));
            } else {
                let mut nd = ld.clone();
                nd.body =
                    hoist_rec_let_in_expr(&nd.body, parent_name, outer_params, used_names, hoisted);
                for (old_f, new_f, cap) in &rewrites {
                    nd.body = rewrite_func_apply_to_call(&nd.body, old_f, new_f, cap);
                }
                for (old_o, new_o, cap) in &op_rewrites {
                    nd.body = rewrite_op_apply_to_call(&nd.body, old_o, new_o, cap);
                }
                if nd.params.is_empty() {
                    prior_zero_defs.insert(nd.name.clone(), nd.body.clone());
                }
                remaining_defs.push(nd);
            }
        }
        let mut body_outer = outer_params.to_vec();
        for rd in &remaining_defs {
            if rd.params.is_empty() && !body_outer.iter().any(|x| x == &rd.name) {
                body_outer.push(rd.name.clone());
            }
        }
        let mut new_body =
            hoist_rec_let_in_expr(body, parent_name, &body_outer, used_names, hoisted);
        for (old_f, new_f, cap) in &rewrites {
            new_body = rewrite_func_apply_to_call(&new_body, old_f, new_f, cap);
        }
        for (old_o, new_o, cap) in &op_rewrites {
            new_body = rewrite_op_apply_to_call(&new_body, old_o, new_o, cap);
        }
        // Point-only uses have become calls. Never materialize a function
        // for those uses, especially when the recursive domain is infinite.
        for (name, _, _) in &rewrites {
            if !expr_mentions_ident(&new_body, name)
                && !remaining_defs
                    .iter()
                    .any(|d| d.name != *name && expr_mentions_ident(&d.body, name))
            {
                remaining_defs.retain(|d| d.name != *name);
            }
        }
        // Retain the LET boundary until configured property levels are checked.
        return Expr::new(ExprKind::Let { defs: remaining_defs, body: Box::new(new_body) }, sp);
    }
    if let ExprKind::Quant { kind, bounds, body } = &expr.kind {
        let new_bounds: Vec<QuantBound> = bounds
            .iter()
            .map(|b| QuantBound {
                pats: b.pats.clone(),
                domain: hoist_rec_let_in_expr(
                    &b.domain,
                    parent_name,
                    outer_params,
                    used_names,
                    hoisted,
                ),
            })
            .collect();
        let mut inner_params = outer_params.to_vec();
        for b in bounds {
            for p in &b.pats {
                for n in p.names() {
                    if !inner_params.iter().any(|x| x == n) {
                        inner_params.push(n.to_string());
                    }
                }
            }
        }
        let new_body = hoist_rec_let_in_expr(body, parent_name, &inner_params, used_names, hoisted);
        return Expr::new(
            ExprKind::Quant { kind: *kind, bounds: new_bounds, body: Box::new(new_body) },
            sp,
        );
    }
    if let ExprKind::FuncLit { bounds, body } = &expr.kind {
        let new_bounds: Vec<QuantBound> = bounds
            .iter()
            .map(|b| QuantBound {
                pats: b.pats.clone(),
                domain: hoist_rec_let_in_expr(
                    &b.domain,
                    parent_name,
                    outer_params,
                    used_names,
                    hoisted,
                ),
            })
            .collect();
        let mut inner_params = outer_params.to_vec();
        for b in bounds {
            for p in &b.pats {
                for n in p.names() {
                    if !inner_params.iter().any(|x| x == n) {
                        inner_params.push(n.to_string());
                    }
                }
            }
        }
        let new_body = hoist_rec_let_in_expr(body, parent_name, &inner_params, used_names, hoisted);
        return Expr::new(ExprKind::FuncLit { bounds: new_bounds, body: Box::new(new_body) }, sp);
    }
    map_expr_children_mut(expr, &mut |c| {
        hoist_rec_let_in_expr(c, parent_name, outer_params, used_names, hoisted)
    })
}

fn expr_mentions_ident(expr: &Expr, target: &str) -> bool {
    match &expr.kind {
        ExprKind::Ident(n) => n == target,
        ExprKind::Int(_)
        | ExprKind::Str(_)
        | ExprKind::Bool(_)
        | ExprKind::NatSet
        | ExprKind::IntSet
        | ExprKind::BoolSet
        | ExprKind::StrSet
        | ExprKind::PrevFuncVal
        | ExprKind::Unsupported(_) => false,
        ExprKind::Prefix(_, a) | ExprKind::Postfix(_, a) | ExprKind::FieldAccess(a, _) => {
            expr_mentions_ident(a, target)
        }
        ExprKind::Infix(_, a, b) => {
            expr_mentions_ident(a, target) || expr_mentions_ident(b, target)
        }
        ExprKind::ConjList(xs)
        | ExprKind::DisjList(xs)
        | ExprKind::SetLit(xs)
        | ExprKind::TupleLit(xs) => xs.iter().any(|x| expr_mentions_ident(x, target)),
        ExprKind::Apply { callee, args } | ExprKind::FuncApply { base: callee, args } => {
            expr_mentions_ident(callee, target)
                || args.iter().any(|a| expr_mentions_ident(a, target))
        }
        ExprKind::If { cond, then_br, else_br } => {
            expr_mentions_ident(cond, target)
                || expr_mentions_ident(then_br, target)
                || expr_mentions_ident(else_br, target)
        }
        ExprKind::Case { arms, other } => {
            arms.iter()
                .any(|(c, v)| expr_mentions_ident(c, target) || expr_mentions_ident(v, target))
                || other.as_ref().is_some_and(|o| expr_mentions_ident(o, target))
        }
        ExprKind::Let { defs, body } => {
            defs.iter().any(|d| expr_mentions_ident(&d.body, target))
                || expr_mentions_ident(body, target)
        }
        ExprKind::Quant { bounds, body, .. }
        | ExprKind::FuncLit { bounds, body }
        | ExprKind::SetMap { expr: body, bounds } => {
            bounds.iter().any(|b| expr_mentions_ident(&b.domain, target))
                || expr_mentions_ident(body, target)
        }
        ExprKind::UnboundedQuant { body, .. } | ExprKind::TemporalQuant { body, .. } => {
            expr_mentions_ident(body, target)
        }
        ExprKind::Choose { domain, body, .. } => {
            domain.as_ref().is_some_and(|d| expr_mentions_ident(d, target))
                || expr_mentions_ident(body, target)
        }
        ExprKind::SetFilter { bound, filter } => {
            expr_mentions_ident(&bound.domain, target) || expr_mentions_ident(filter, target)
        }
        ExprKind::FuncSet { domain, codomain } => {
            expr_mentions_ident(domain, target) || expr_mentions_ident(codomain, target)
        }
        ExprKind::RecordLit(fs) | ExprKind::RecordSet(fs) => {
            fs.iter().any(|(_, v)| expr_mentions_ident(v, target))
        }
        ExprKind::Except { base, updates } => {
            expr_mentions_ident(base, target)
                || updates.iter().any(|u| {
                    expr_mentions_ident(&u.value, target)
                        || u.path.iter().any(|p| match p {
                            ExceptStep::Index(es) => {
                                es.iter().any(|e| expr_mentions_ident(e, target))
                            }
                            ExceptStep::Field(_) => false,
                        })
                })
        }
        ExprKind::Stutter { action, vars, .. } | ExprKind::Fairness { action, vars, .. } => {
            expr_mentions_ident(action, target) || expr_mentions_ident(vars, target)
        }
        ExprKind::Lambda { body, .. } => expr_mentions_ident(body, target),
        ExprKind::ModuleRef { op, .. } => expr_mentions_ident(op, target),
    }
}

fn rewrite_func_apply_to_call(
    expr: &Expr,
    old_name: &str,
    new_fn: &str,
    captured: &[String],
) -> Expr {
    let sp = expr.span;
    if let ExprKind::FuncApply { base, args } = &expr.kind
        && let ExprKind::Ident(n) = &base.kind
        && n == old_name
        && !args.is_empty()
    {
        let mut new_args: Vec<Expr> = Vec::new();
        for a in args {
            // Unpack `cr[<<n, v>>]` tuple arg into flattened params matching `BoundPat::Tuple`.
            if args.len() == 1
                && let ExprKind::TupleLit(items) = &a.kind
            {
                for item in items {
                    new_args.push(rewrite_func_apply_to_call(item, old_name, new_fn, captured));
                }
            } else {
                new_args.push(rewrite_func_apply_to_call(a, old_name, new_fn, captured));
            }
        }
        for c in captured {
            new_args.push(Expr::new(ExprKind::Ident(c.clone()), sp));
        }
        return Expr::new(
            ExprKind::Apply {
                callee: Box::new(Expr::new(ExprKind::Ident(new_fn.to_string()), base.span)),
                args: new_args,
            },
            sp,
        );
    }
    map_expr_children(expr, &|c| rewrite_func_apply_to_call(c, old_name, new_fn, captured))
}

fn rewrite_op_apply_to_call(
    expr: &Expr,
    old_name: &str,
    new_fn: &str,
    captured: &[String],
) -> Expr {
    let sp = expr.span;
    if let ExprKind::Apply { callee, args } = &expr.kind
        && let ExprKind::Ident(n) = &callee.kind
        && n == old_name
    {
        let mut new_args: Vec<Expr> =
            args.iter().map(|a| rewrite_op_apply_to_call(a, old_name, new_fn, captured)).collect();
        for c in captured {
            new_args.push(Expr::new(ExprKind::Ident(c.clone()), sp));
        }
        return Expr::new(
            ExprKind::Apply {
                callee: Box::new(Expr::new(ExprKind::Ident(new_fn.to_string()), callee.span)),
                args: new_args,
            },
            sp,
        );
    }
    map_expr_children(expr, &|c| rewrite_op_apply_to_call(c, old_name, new_fn, captured))
}

fn map_expr_children<F: Fn(&Expr) -> Expr>(expr: &Expr, f: &F) -> Expr {
    map_expr_children_mut(expr, &mut |c| f(c))
}

pub(super) fn map_expr_children_mut<F: FnMut(&Expr) -> Expr>(expr: &Expr, f: &mut F) -> Expr {
    let sp = expr.span;
    let kind = match &expr.kind {
        ExprKind::Ident(_)
        | ExprKind::Int(_)
        | ExprKind::Str(_)
        | ExprKind::Bool(_)
        | ExprKind::NatSet
        | ExprKind::IntSet
        | ExprKind::BoolSet
        | ExprKind::StrSet
        | ExprKind::PrevFuncVal
        | ExprKind::Unsupported(_) => {
            return expr.clone();
        }
        ExprKind::Prefix(op, a) => ExprKind::Prefix(*op, Box::new(f(a))),
        ExprKind::Postfix(op, a) => ExprKind::Postfix(*op, Box::new(f(a))),
        ExprKind::Infix(op, a, b) => ExprKind::Infix(op.clone(), Box::new(f(a)), Box::new(f(b))),
        ExprKind::ConjList(xs) => ExprKind::ConjList(xs.iter().map(&mut *f).collect()),
        ExprKind::DisjList(xs) => ExprKind::DisjList(xs.iter().map(&mut *f).collect()),
        ExprKind::Apply { callee, args } => ExprKind::Apply {
            callee: Box::new(f(callee)),
            args: args.iter().map(&mut *f).collect(),
        },
        ExprKind::FuncApply { base, args } => ExprKind::FuncApply {
            base: Box::new(f(base)),
            args: args.iter().map(&mut *f).collect(),
        },
        ExprKind::FieldAccess(a, field) => ExprKind::FieldAccess(Box::new(f(a)), field.clone()),
        ExprKind::If { cond, then_br, else_br } => ExprKind::If {
            cond: Box::new(f(cond)),
            then_br: Box::new(f(then_br)),
            else_br: Box::new(f(else_br)),
        },
        ExprKind::Case { arms, other } => ExprKind::Case {
            arms: arms.iter().map(|(c, v)| (f(c), f(v))).collect(),
            other: other.as_ref().map(|o| Box::new(f(o))),
        },
        ExprKind::Let { defs, body } => ExprKind::Let {
            defs: defs
                .iter()
                .map(|d| {
                    let mut nd = d.clone();
                    nd.body = f(&d.body);
                    nd
                })
                .collect(),
            body: Box::new(f(body)),
        },
        ExprKind::Quant { kind, bounds, body } => ExprKind::Quant {
            kind: *kind,
            bounds: bounds
                .iter()
                .map(|b| QuantBound { pats: b.pats.clone(), domain: f(&b.domain) })
                .collect(),
            body: Box::new(f(body)),
        },
        ExprKind::UnboundedQuant { kind, vars, body } => {
            ExprKind::UnboundedQuant { kind: *kind, vars: vars.clone(), body: Box::new(f(body)) }
        }
        ExprKind::TemporalQuant { kind, vars, body } => {
            ExprKind::TemporalQuant { kind: *kind, vars: vars.clone(), body: Box::new(f(body)) }
        }
        ExprKind::Choose { pat, domain, body } => ExprKind::Choose {
            pat: pat.clone(),
            domain: domain.as_ref().map(|d| Box::new(f(d))),
            body: Box::new(f(body)),
        },
        ExprKind::SetLit(xs) => ExprKind::SetLit(xs.iter().map(&mut *f).collect()),
        ExprKind::SetFilter { bound, filter } => ExprKind::SetFilter {
            bound: Box::new(QuantBound { pats: bound.pats.clone(), domain: f(&bound.domain) }),
            filter: Box::new(f(filter)),
        },
        ExprKind::SetMap { expr: body, bounds } => ExprKind::SetMap {
            expr: Box::new(f(body)),
            bounds: bounds
                .iter()
                .map(|b| QuantBound { pats: b.pats.clone(), domain: f(&b.domain) })
                .collect(),
        },
        ExprKind::TupleLit(xs) => ExprKind::TupleLit(xs.iter().map(&mut *f).collect()),
        ExprKind::FuncLit { bounds, body } => ExprKind::FuncLit {
            bounds: bounds
                .iter()
                .map(|b| QuantBound { pats: b.pats.clone(), domain: f(&b.domain) })
                .collect(),
            body: Box::new(f(body)),
        },
        ExprKind::FuncSet { domain, codomain } => {
            ExprKind::FuncSet { domain: Box::new(f(domain)), codomain: Box::new(f(codomain)) }
        }
        ExprKind::RecordLit(fs) => {
            ExprKind::RecordLit(fs.iter().map(|(k, v)| (k.clone(), f(v))).collect())
        }
        ExprKind::RecordSet(fs) => {
            ExprKind::RecordSet(fs.iter().map(|(k, v)| (k.clone(), f(v))).collect())
        }
        ExprKind::Except { base, updates } => ExprKind::Except {
            base: Box::new(f(base)),
            updates: updates
                .iter()
                .map(|u| ExceptUpdate {
                    path: u
                        .path
                        .iter()
                        .map(|p| match p {
                            ExceptStep::Field(n) => ExceptStep::Field(n.clone()),
                            ExceptStep::Index(es) => {
                                ExceptStep::Index(es.iter().map(&mut *f).collect())
                            }
                        })
                        .collect(),
                    value: f(&u.value),
                })
                .collect(),
        },
        ExprKind::Stutter { no_stutter, action, vars } => ExprKind::Stutter {
            no_stutter: *no_stutter,
            action: Box::new(f(action)),
            vars: Box::new(f(vars)),
        },
        ExprKind::Fairness { strong, vars, action, shadowed, instance_guard } => {
            ExprKind::Fairness {
                strong: *strong,
                shadowed: shadowed.clone(),
                instance_guard: instance_guard.as_ref().map(|e| Box::new(f(e))),
                vars: Box::new(f(vars)),
                action: Box::new(f(action)),
            }
        }
        ExprKind::Lambda { params, body } => {
            ExprKind::Lambda { params: params.clone(), body: Box::new(f(body)) }
        }
        ExprKind::ModuleRef { prefix, op } => {
            ExprKind::ModuleRef { prefix: prefix.clone(), op: Box::new(f(op)) }
        }
    };
    Expr::new(kind, sp)
}

fn rewrite_param_inst_internal(
    expr: &Expr,
    op_map: &HashMap<String, String>,
    inst_params: &[String],
) -> Expr {
    let sp = expr.span;
    match &expr.kind {
        ExprKind::Ident(n) => {
            if let Some(prefixed) = op_map.get(n) {
                let args: Vec<Expr> =
                    inst_params.iter().map(|p| Expr::new(ExprKind::Ident(p.clone()), sp)).collect();
                return Expr::new(
                    ExprKind::Apply {
                        callee: Box::new(Expr::new(ExprKind::Ident(prefixed.clone()), sp)),
                        args,
                    },
                    sp,
                );
            }
            expr.clone()
        }
        ExprKind::Apply { callee, args } => {
            if let ExprKind::Ident(n) = &callee.kind
                && let Some(prefixed) = op_map.get(n)
            {
                let mut new_args: Vec<Expr> =
                    inst_params.iter().map(|p| Expr::new(ExprKind::Ident(p.clone()), sp)).collect();
                for a in args {
                    new_args.push(rewrite_param_inst_internal(a, op_map, inst_params));
                }
                return Expr::new(
                    ExprKind::Apply {
                        callee: Box::new(Expr::new(ExprKind::Ident(prefixed.clone()), callee.span)),
                        args: new_args,
                    },
                    sp,
                );
            }
            map_expr_children(expr, &|c| rewrite_param_inst_internal(c, op_map, inst_params))
        }
        _ => map_expr_children(expr, &|c| rewrite_param_inst_internal(c, op_map, inst_params)),
    }
}

/// `J!ThmC!1` is a selector into the aliased operator, not an operator named `1`.
fn rewrite_aliased_selector(
    prefix: &[String],
    op: &Expr,
    renames: &HashMap<(String, String), String>,
    span: Span,
) -> Option<Expr> {
    fn selector_token(name: &str) -> bool {
        name.parse::<usize>().ok().is_some_and(|n| n >= 1)
            || matches!(name, "<<" | ">>" | ":" | "\u{3008}" | "\u{3009}" | "\u{27e8}" | "\u{27e9}")
    }
    fn selector_expr(expr: &Expr) -> bool {
        match &expr.kind {
            ExprKind::Int(n) if *n >= 1 => true,
            ExprKind::Ident(name) => selector_token(name),
            _ => false,
        }
    }
    let (alias, rest) = prefix.split_first()?;
    let mut name = Vec::new();
    let mut selectors = Vec::new();
    for part in rest {
        if selector_token(part) {
            if name.is_empty() {
                return None;
            }
            selectors.push(part.clone());
        } else if !selectors.is_empty() {
            return None;
        } else {
            name.push(part.as_str());
        }
    }
    if !selector_expr(op) {
        return None;
    }
    let renamed = renames.get(&(alias.clone(), name.join("_")))?;
    let mut new_prefix = vec![renamed.clone()];
    new_prefix.extend(selectors);
    Some(Expr::new(ExprKind::ModuleRef { prefix: new_prefix, op: Box::new(op.clone()) }, span))
}

fn rewrite_alias_refs(
    expr: &Expr,
    renames: &HashMap<(String, String), String>,
    param_renames: &HashMap<(String, String), String>,
    expr_renames: &HashMap<(String, String), Expr>,
) -> Expr {
    let sp = expr.span;
    if let ExprKind::Let { defs, body } = &expr.kind
        && defs.iter().any(|d| d.name.starts_with(LET_INSTANCE_PREFIX))
    {
        let mut active_renames = renames.clone();
        let mut active_param = param_renames.clone();
        let mut active_expr = expr_renames.clone();
        let mut new_defs = Vec::with_capacity(defs.len());
        for ld in defs {
            let mut nd = ld.clone();
            nd.body = rewrite_alias_refs(&ld.body, &active_renames, &active_param, &active_expr);
            if let Some(alias) = ld.name.strip_prefix(LET_INSTANCE_PREFIX)
                && !alias.is_empty()
            {
                active_renames.retain(|(a, _), _| a != alias);
                active_param.retain(|(a, _), _| a != alias);
                active_expr.retain(|(a, _), _| a != alias);
            }
            new_defs.push(nd);
        }
        let new_body = rewrite_alias_refs(body, &active_renames, &active_param, &active_expr);
        return Expr::new(ExprKind::Let { defs: new_defs, body: Box::new(new_body) }, sp);
    }
    if let ExprKind::ModuleRef { prefix, op } = &expr.kind
        && prefix.len() >= 2
        && let Some(rewritten) = rewrite_aliased_selector(prefix, op, renames, sp)
    {
        return rewrite_alias_refs(&rewritten, renames, param_renames, expr_renames);
    }
    if let ExprKind::ModuleRef { prefix, op } = &expr.kind
        && prefix.len() >= 2
    {
        let alias = &prefix[0];
        let mid = prefix[1..].join("_");
        match &op.kind {
            ExprKind::Ident(name) => {
                let key = format!("{mid}_{name}");
                if let Some(prefixed) = renames.get(&(alias.clone(), key)) {
                    return Expr::new(ExprKind::Ident(prefixed.clone()), sp);
                }
            }
            ExprKind::Apply { callee, args } => {
                if let ExprKind::Ident(name) = &callee.kind {
                    let key = format!("{mid}_{name}");
                    if let Some(prefixed) = renames.get(&(alias.clone(), key)) {
                        let new_args = args
                            .iter()
                            .map(|a| rewrite_alias_refs(a, renames, param_renames, expr_renames))
                            .collect();
                        return Expr::new(
                            ExprKind::Apply {
                                callee: Box::new(Expr::new(
                                    ExprKind::Ident(prefixed.clone()),
                                    callee.span,
                                )),
                                args: new_args,
                            },
                            sp,
                        );
                    }
                }
            }
            _ => {}
        }
    }
    if let ExprKind::ModuleRef { prefix, op } = &expr.kind
        && prefix.len() == 1
    {
        let raw_alias = &prefix[0];
        // Handle parameterized instance ref `P(Succ)!Reachable0` -> `P_Reachable0(Succ)`!
        if let Some(lparen) = raw_alias.find('(')
            && raw_alias.ends_with(')')
        {
            let alias = raw_alias[..lparen].trim();
            let args_str = &raw_alias[lparen + 1..raw_alias.len() - 1];
            let inst_args: Vec<Expr> = args_str
                .split(',')
                .map(|s| {
                    let t = s.trim();
                    if let Ok(n) = t.parse::<i64>() {
                        Expr::new(ExprKind::Int(n), sp)
                    } else if t == "TRUE" {
                        Expr::new(ExprKind::Bool(true), sp)
                    } else if t == "FALSE" {
                        Expr::new(ExprKind::Bool(false), sp)
                    } else if t.starts_with('"') && t.ends_with('"') && t.len() >= 2 {
                        Expr::new(ExprKind::Str(t[1..t.len() - 1].to_string()), sp)
                    } else {
                        Expr::new(ExprKind::Ident(t.to_string()), sp)
                    }
                })
                .collect();
            match &op.kind {
                ExprKind::Ident(name) => {
                    if let Some(prefixed) = param_renames.get(&(alias.to_string(), name.clone())) {
                        return Expr::new(
                            ExprKind::Apply {
                                callee: Box::new(Expr::new(ExprKind::Ident(prefixed.clone()), sp)),
                                args: inst_args,
                            },
                            sp,
                        );
                    }
                }
                ExprKind::Apply { callee, args } => {
                    if let ExprKind::Ident(name) = &callee.kind
                        && let Some(prefixed) =
                            param_renames.get(&(alias.to_string(), name.clone()))
                    {
                        let mut new_args = inst_args;
                        for a in args {
                            new_args.push(rewrite_alias_refs(
                                a,
                                renames,
                                param_renames,
                                expr_renames,
                            ));
                        }
                        return Expr::new(
                            ExprKind::Apply {
                                callee: Box::new(Expr::new(
                                    ExprKind::Ident(prefixed.clone()),
                                    callee.span,
                                )),
                                args: new_args,
                            },
                            sp,
                        );
                    }
                }
                _ => {}
            }
        }
        let alias = raw_alias;
        match &op.kind {
            ExprKind::Ident(name) => {
                if let Some(prefixed) = renames.get(&(alias.clone(), name.clone())) {
                    return Expr::new(ExprKind::Ident(prefixed.clone()), sp);
                }
                if let Some(rep) = expr_renames.get(&(alias.clone(), name.clone())) {
                    return rep.clone();
                }
            }
            ExprKind::Apply { callee, args } => {
                if let ExprKind::Ident(name) = &callee.kind {
                    if let Some(prefixed) = renames.get(&(alias.clone(), name.clone())) {
                        let new_args = args
                            .iter()
                            .map(|a| rewrite_alias_refs(a, renames, param_renames, expr_renames))
                            .collect();
                        return Expr::new(
                            ExprKind::Apply {
                                callee: Box::new(Expr::new(
                                    ExprKind::Ident(prefixed.clone()),
                                    callee.span,
                                )),
                                args: new_args,
                            },
                            sp,
                        );
                    }
                    if let Some(rep) = expr_renames.get(&(alias.clone(), name.clone())) {
                        let new_args = args
                            .iter()
                            .map(|a| rewrite_alias_refs(a, renames, param_renames, expr_renames))
                            .collect();
                        return Expr::new(
                            ExprKind::Apply { callee: Box::new(rep.clone()), args: new_args },
                            sp,
                        );
                    }
                }
            }
            _ => {}
        }
    }
    map_expr_children(expr, &|c| rewrite_alias_refs(c, renames, param_renames, expr_renames))
}

fn span_of(node: Node<'_>) -> Span {
    let pos = node.start_position();
    Span { line: pos.row + 1, col: pos.column + 1, start: node.start_byte(), end: node.end_byte() }
}

fn text_of<'a>(node: Node<'a>, src: &'a str) -> &'a str {
    &src[node.start_byte()..node.end_byte()]
}

fn is_comment_or_line(kind: &str) -> bool {
    matches!(
        kind,
        "comment"
            | "block_comment"
            | "single_line"
            | "double_line"
            | "header_line"
            | "pcal_algorithm"
    )
}

/// TLA+ operator spellings such as (+) and \oplus share a symbol in the
/// concrete grammar. Use that identity for declarations and uses in this scope,
/// before selecting any built-in arithmetic or sequence semantics.
#[derive(Clone)]
struct Lowering<'a> {
    source: &'a str,
    symbols: HashMap<&'static str, String>,
}

impl std::ops::Deref for Lowering<'_> {
    type Target = str;
    fn deref(&self) -> &str {
        self.source
    }
}

impl Lowering<'_> {
    fn declare(&mut self, node: Node<'_>) {
        if node.kind() == "extends"
            && node
                .named_children(&mut node.walk())
                .any(|m| m.kind() == "identifier_ref" && text_of(m, self) == "Bags")
        {
            // Use names outside the TLA+ identifier grammar. User definitions
            // and formal parameters still take precedence in their own scope.
            self.symbols.insert("oplus", "$bag_sum".into());
            self.symbols.insert("ominus", "$bag_difference".into());
            self.symbols.insert("sqsubseteq", "$subbag".into());
        } else if matches!(node.kind(), "local_definition" | "constant_declaration") {
            for child in node.named_children(&mut node.walk()) {
                self.declare(child);
            }
        } else if node.kind() == "operator_declaration"
            && let Some(name) = node.child_by_field_name("name")
            && name.kind().ends_with("_op_symbol")
            && let Some(symbol) = name.named_child(0)
        {
            // Keep the spelling used by a symbolic constant's .cfg override.
            self.symbols.insert(symbol.kind(), text_of(name, self).to_owned());
        } else if node.kind() == "operator_definition"
            && let Some(name) = node.child_by_field_name("name")
            && name.kind().ends_with("_op_symbol")
            && let Some(symbol) = name.named_child(0)
        {
            let mut id = format!("op_{}", symbol.kind());
            while self.source.contains(&id) {
                id.push('_');
            }
            self.symbols.insert(symbol.kind(), id);
        }
    }

    fn unary(&self, sym: &str, operand: Expr, node: Node<'_>) -> Expr {
        let sp = span_of(node);
        if let Some(name) = self.symbols.get(sym) {
            return Lowering::call(name, vec![operand], sp);
        }
        if sym == "prime" {
            return Expr::new(ExprKind::Postfix(PostfixOp::Prime, Box::new(operand)), sp);
        }
        let op = match sym {
            "lnot" => PrefixOp::Not,
            "negative" => PrefixOp::Neg,
            "domain" => PrefixOp::Domain,
            "powerset" => PrefixOp::Powerset,
            "union" => PrefixOp::Union,
            "unchanged" => PrefixOp::Unchanged,
            "enabled" => PrefixOp::Enabled,
            "always" => PrefixOp::Always,
            "eventually" => PrefixOp::Eventually,
            _ => {
                return Expr::new(ExprKind::Unsupported(text_of(node, self).into()), sp);
            }
        };
        // Fold negative integer literal `-1` directly into `Int(-1)`.
        if op == PrefixOp::Neg
            && let ExprKind::Int(n) = operand.kind
        {
            return Expr::new(ExprKind::Int(-n), sp);
        }
        Expr::new(ExprKind::Prefix(op, Box::new(operand)), sp)
    }

    fn infix(&self, sym: &str, lhs: Expr, rhs: Expr, sp: Span) -> Expr {
        if let Some(name) = self.symbols.get(sym) {
            return Lowering::call(name, vec![lhs, rhs], sp);
        }
        let op = match sym {
            "land" => InfixOp::And,
            "lor" => InfixOp::Or,
            "implies" => InfixOp::Implies,
            "iff" | "equiv" => InfixOp::Iff,
            "eq" => InfixOp::Eq,
            "neq" => InfixOp::Neq,
            "lt" => InfixOp::Lt,
            "leq" => InfixOp::Le,
            "gt" => InfixOp::Gt,
            "geq" => InfixOp::Ge,
            "in" => InfixOp::In,
            "notin" => InfixOp::NotIn,
            "subseteq" => InfixOp::SubsetEq,
            "cup" => InfixOp::Cup,
            "cap" => InfixOp::Cap,
            "setminus" => InfixOp::SetMinus,
            "dots_2" => InfixOp::Range,
            "plus" => InfixOp::Add,
            "minus" => InfixOp::Sub,
            "mul" => InfixOp::Mul,
            "div" => InfixOp::Div,
            "mod" => InfixOp::Mod,
            "pow" => InfixOp::Pow,
            "circ" => InfixOp::Concat,
            "times" => InfixOp::CartProd,
            "leads_to" => InfixOp::LeadsTo,
            "plus_arrow" => InfixOp::Guarantees,
            "map_to" => InfixOp::MapTo,
            "compose" => InfixOp::FuncOverride,
            "cdot" => InfixOp::Compose,
            _ => {
                // A symbolic operator can also arrive from EXTENDS.
                return Lowering::call(&format!("op_{sym}"), vec![lhs, rhs], sp);
            }
        };
        Expr::new(ExprKind::Infix(op, Box::new(lhs), Box::new(rhs)), sp)
    }

    fn call(name: &str, args: Vec<Expr>, span: Span) -> Expr {
        Expr::new(
            ExprKind::Apply {
                callee: Box::new(Expr::new(ExprKind::Ident(name.into()), span)),
                args,
            },
            span,
        )
    }
}

fn lower_module(node: Node<'_>, src: &str) -> Result<TlaModule, String> {
    let mut scope = Lowering { source: src, symbols: HashMap::new() };
    for child in node.named_children(&mut node.walk()) {
        scope.declare(child);
    }
    let src = &scope;
    let name = node
        .child_by_field_name("name")
        .map(|n| text_of(n, src).to_string())
        .unwrap_or_else(|| "Module".to_string());

    let mut extends = Vec::new();
    let mut constants = Vec::new();
    let mut variables = Vec::new();
    let mut variable_names = HashSet::new();
    let mut assumes = Vec::new();
    let mut defs = Vec::new();
    let mut instances = Vec::new();
    let mut recursive_names = HashMap::new();

    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        if is_comment_or_line(child.kind()) {
            continue;
        }
        match child.kind() {
            "extends" => {
                let mut c = child.walk();
                for ch in child.named_children(&mut c) {
                    if ch.kind() == "identifier_ref" {
                        extends.push(text_of(ch, src).to_string());
                    }
                }
            }
            "constant_declaration" => {
                let mut c = child.walk();
                for ch in child.named_children(&mut c) {
                    match ch.kind() {
                        "identifier" => constants.push(ConstDecl {
                            name: text_of(ch, src).to_string(),
                            arity: 0,
                            span: span_of(ch),
                        }),
                        "operator_declaration" => {
                            if let Some(n) = ch.child_by_field_name("name") {
                                let arity = count_op_decl_params(ch);
                                constants.push(ConstDecl {
                                    name: text_of(n, src).to_string(),
                                    arity,
                                    span: span_of(ch),
                                });
                            }
                        }
                        _ => {}
                    }
                }
            }
            "variable_declaration" => {
                let mut c = child.walk();
                for ch in child.named_children(&mut c) {
                    // TLC warns on duplicate VARIABLE declarations but
                    // still checks a single field under that name.
                    if ch.kind() == "identifier" && variable_names.insert(text_of(ch, src)) {
                        variables.push(text_of(ch, src).to_string());
                    }
                }
            }
            "assumption" => {
                let aname = child.child_by_field_name("name").map(|n| text_of(n, src).to_string());
                if let Some(expr_node) = find_last_expr_child(child) {
                    let expr = lower_expr(expr_node, src);
                    let span = span_of(child);
                    if let Some(ref name) = aname
                        && !defs.iter().any(|d: &OpDef| d.name == *name)
                    {
                        defs.push(OpDef {
                            name: name.clone(),
                            params: Vec::new(),
                            body: expr.clone(),
                            is_local: false,
                            is_recursive: false,
                            is_theorem: false,
                            span,
                        });
                    }
                    assumes.push(AssumeDecl { name: aname, expr, span });
                }
            }
            "recursive_declaration" => {
                let mut c = child.walk();
                for ch in child.named_children(&mut c) {
                    if ch.kind() == "identifier" {
                        recursive_names.insert(text_of(ch, src), ch.start_byte());
                    } else if ch.kind() == "operator_declaration"
                        && let Some(n) = ch.child_by_field_name("name")
                    {
                        recursive_names.insert(text_of(n, src), n.start_byte());
                    }
                }
            }
            "operator_definition" => {
                let mut def = lower_op_def(child, src, false);
                if recursive_names.contains_key(def.name.as_str()) {
                    def.is_recursive = true;
                }
                defs.push(def);
            }
            "function_definition" => {
                let mut def = lower_func_def(child, src, false);
                if recursive_names.contains_key(def.name.as_str()) {
                    def.is_recursive = true;
                }
                defs.push(def);
            }
            "module_definition" => {
                if let Some(inst) = lower_module_def(child, src, false) {
                    instances.push(inst);
                }
            }
            "instance" => {
                instances.push(lower_instance(child, None, vec![], false, src));
            }
            "local_definition" => {
                let mut c = child.walk();
                for ch in child.named_children(&mut c) {
                    match ch.kind() {
                        "operator_definition" => {
                            let mut def = lower_op_def(ch, src, true);
                            if recursive_names.contains_key(def.name.as_str()) {
                                def.is_recursive = true;
                            }
                            defs.push(def);
                        }
                        "function_definition" => {
                            let mut def = lower_func_def(ch, src, true);
                            if recursive_names.contains_key(def.name.as_str()) {
                                def.is_recursive = true;
                            }
                            defs.push(def);
                        }
                        "module_definition" => {
                            if let Some(inst) = lower_module_def(ch, src, true) {
                                instances.push(inst);
                            }
                        }
                        "instance" => {
                            instances.push(lower_instance(ch, None, vec![], true, src));
                        }
                        _ => {}
                    }
                }
            }
            // Named theorems (`THEOREM T1 == \A x \in Nat: ...`) can be referenced in `ASSUME T1`.
            // Only lower a theorem whose name doesn't shadow an existing operator definition!
            "theorem" => {
                if let Some(stmt_n) = child.child_by_field_name("statement") {
                    if stmt_n.kind() == "operator_definition" {
                        let d = lower_op_def(stmt_n, src, false);
                        if !d.name.is_empty() && !defs.iter().any(|ex| ex.name == d.name) {
                            defs.push(OpDef { is_theorem: true, ..d });
                        }
                    } else if let Some(name_n) = child.child_by_field_name("name") {
                        let tname = text_of(name_n, src).trim().to_string();
                        if !tname.is_empty() && !defs.iter().any(|ex| ex.name == tname) {
                            let body = lower_expr(stmt_n, src);
                            defs.push(OpDef {
                                name: tname,
                                params: Vec::new(),
                                body,
                                is_local: false,
                                is_recursive: false,
                                is_theorem: true,
                                span: span_of(child),
                            });
                        }
                    }
                } else {
                    // Fallback: `THEOREM Name == body` where tree-sitter attaches `operator_definition`
                    // as the first named child before any proof.
                    let mut cursor = child.walk();
                    for child in child.named_children(&mut cursor) {
                        if child.kind() == "operator_definition" {
                            let d = lower_op_def(child, src, false);
                            if !d.name.is_empty() && !defs.iter().any(|ex| ex.name == d.name) {
                                defs.push(OpDef { is_theorem: true, ..d });
                            }
                            break;
                        }
                    }
                }
            }
            // Proof directives & nested modules — skip for model migration.
            "use_or_hide" | "module" => {}
            _ => {}
        }
    }

    // Before module merging makes every definition visible, check direct
    // aliases against source order. An undeclared cycle is an error even
    // when unused. RECURSIVE only admits uses after the declaration.
    let mut definitions = HashSet::new();
    for def in defs.iter().rev() {
        if variable_names.contains(def.name.as_str()) {
            return Err(format!("{} is both a variable and an operator", def.name));
        }
        definitions.insert(def.name.as_str());
        if def.params.is_empty()
            && let ExprKind::Ident(target) = &def.body.kind
            && definitions.contains(target.as_str())
            && !recursive_names.get(target.as_str()).is_some_and(|at| *at < def.span.start)
        {
            return Err(format!("{} references {target} before its declaration", def.name));
        }
    }
    // Check source declarations before a .cfg value can hide a conflict.
    for constant in &constants {
        if variable_names.contains(constant.name.as_str())
            || definitions.contains(constant.name.as_str())
        {
            return Err(format!("conflicting declaration for constant {}", constant.name));
        }
    }
    if variables.is_empty() && constants.is_empty() && instances.is_empty() && !assumes.is_empty() {
        selectors::expand(node, src, &defs, &mut assumes);
    }

    Ok(TlaModule {
        name,
        extends,
        constants,
        variables,
        assumes,
        defs,
        instances,
        unsupported_recursive_ops: Default::default(),
        span: span_of(node),
    })
}

fn count_op_decl_params(node: Node<'_>) -> usize {
    // The grammar marks the underscores of Op(_, _) as parameters,
    // but the same placeholders in _+_ have no field name.
    node.named_children(&mut node.walk()).filter(|n| n.kind() == "placeholder").count()
}

fn lower_op_params(node: Node<'_>, src: &str) -> Vec<OpParam> {
    let mut params = Vec::new();
    let mut c = node.walk();
    for ch in node.children_by_field_name("parameter", &mut c) {
        match ch.kind() {
            "identifier" => params.push(OpParam { name: text_of(ch, src).to_string(), arity: 0 }),
            "operator_declaration" => {
                if let Some(n) = ch.child_by_field_name("name") {
                    params.push(OpParam {
                        name: text_of(n, src).to_string(),
                        arity: count_op_decl_params(ch),
                    });
                }
            }
            _ => {}
        }
    }
    params
}

fn lower_op_def(node: Node<'_>, src: &Lowering<'_>, is_local: bool) -> OpDef {
    let name = node
        .child_by_field_name("name")
        .map(|n| {
            n.named_child(0)
                .and_then(|symbol| src.symbols.get(symbol.kind()))
                .cloned()
                .unwrap_or_else(|| text_of(n, src).to_owned())
        })
        .unwrap_or_default();
    let params = lower_op_params(node, src);
    // Symbolic formals belong to this body only. Resolve them before
    // selecting built-in arithmetic or a module-level operator.
    let mut local = None;
    for ch in node.children_by_field_name("parameter", &mut node.walk()) {
        if ch.kind() == "operator_declaration"
            && let Some(name) = ch.child_by_field_name("name")
            && name.kind().ends_with("_op_symbol")
            && let Some(symbol) = name.named_child(0)
        {
            let scope = local.get_or_insert_with(|| src.clone());
            scope.symbols.insert(symbol.kind(), text_of(name, src).to_owned());
        }
    }
    let src = local.as_ref().unwrap_or(src);
    let body = node
        .child_by_field_name("definition")
        .map(|n| lower_expr(n, src))
        .unwrap_or_else(|| Expr::new(ExprKind::Unsupported("empty def".into()), span_of(node)));
    OpDef {
        name,
        params,
        body,
        is_local,
        is_recursive: false,
        is_theorem: false,
        span: span_of(node),
    }
}

/// `f[x \in S] == body` is equivalent to `f == [x \in S |-> body]`.
fn lower_func_def(node: Node<'_>, src: &Lowering<'_>, is_local: bool) -> OpDef {
    let name =
        node.child_by_field_name("name").map(|n| text_of(n, src).to_string()).unwrap_or_default();
    let mut bounds = Vec::new();
    let mut c = node.walk();
    for ch in node.named_children(&mut c) {
        if ch.kind() == "quantifier_bound" {
            bounds.push(lower_quant_bound(ch, src));
        }
    }
    let body_expr =
        node.child_by_field_name("definition").map(|n| lower_expr(n, src)).unwrap_or_else(|| {
            Expr::new(ExprKind::Unsupported("empty func def".into()), span_of(node))
        });
    let body = Expr::new(ExprKind::FuncLit { bounds, body: Box::new(body_expr) }, span_of(node));
    OpDef {
        name,
        params: vec![],
        body,
        is_local,
        is_recursive: false,
        is_theorem: false,
        span: span_of(node),
    }
}

fn lower_module_def(node: Node<'_>, src: &Lowering<'_>, is_local: bool) -> Option<InstanceDef> {
    let alias = node.child_by_field_name("name").map(|n| text_of(n, src).to_string());
    let params = lower_op_params(node, src);
    let def = node.child_by_field_name("definition")?;
    Some(lower_instance(def, alias, params, is_local, src))
}

fn lower_instance(
    node: Node<'_>,
    alias: Option<String>,
    params: Vec<OpParam>,
    is_local: bool,
    src: &Lowering<'_>,
) -> InstanceDef {
    let mut module = String::new();
    let mut substitutions = Vec::new();
    let mut c = node.walk();
    for ch in node.named_children(&mut c) {
        match ch.kind() {
            "identifier_ref" if module.is_empty() => {
                module = text_of(ch, src).to_string();
            }
            "substitution" => {
                let mut sc = ch.walk();
                let named: Vec<_> = ch
                    .named_children(&mut sc)
                    .filter(|n| !is_comment_or_line(n.kind()) && n.kind() != "gets")
                    .collect();
                if named.len() >= 2 {
                    let lhs = text_of(named[0], src).to_string();
                    let rhs = lower_expr(named[1], src);
                    substitutions.push((lhs, rhs));
                }
            }
            _ => {}
        }
    }
    InstanceDef { alias, params, module, substitutions, is_local, span: span_of(node) }
}

fn find_last_expr_child<'a>(node: Node<'a>) -> Option<Node<'a>> {
    let mut c = node.walk();
    let mut last = None;
    for ch in node.named_children(&mut c) {
        if !is_comment_or_line(ch.kind()) && !matches!(ch.kind(), "def_eq" | "identifier") {
            last = Some(ch);
        }
    }
    last
}

fn lower_quant_bound(node: Node<'_>, src: &Lowering<'_>) -> QuantBound {
    let mut pats = Vec::new();
    let mut c = node.walk();
    for ch in node.children_by_field_name("intro", &mut c) {
        match ch.kind() {
            "identifier" => pats.push(BoundPat::Ident(text_of(ch, src).to_string())),
            "tuple_of_identifiers" => {
                let mut tc = ch.walk();
                let names = ch
                    .named_children(&mut tc)
                    .filter(|n| n.kind() == "identifier")
                    .map(|n| text_of(n, src).to_string())
                    .collect();
                pats.push(BoundPat::Tuple(names));
            }
            _ => {}
        }
    }
    let domain = node.child_by_field_name("set").map(|n| lower_expr(n, src)).unwrap_or_else(|| {
        Expr::new(ExprKind::Unsupported("missing bound domain".into()), span_of(node))
    });
    QuantBound { pats, domain }
}

fn expr_children<'a>(node: Node<'a>) -> Vec<Node<'a>> {
    let mut c = node.walk();
    node.named_children(&mut c)
        .filter(|n| {
            !is_comment_or_line(n.kind())
                && !matches!(
                    n.kind(),
                    "all_map_to"
                        | "maps_to"
                        | "def_eq"
                        | "langle_bracket"
                        | "rangle_bracket"
                        | "rangle_bracket_sub"
                        | "bullet_conj"
                        | "bullet_disj"
                        | "case_box"
                        | "case_arrow"
                        | "label_as"
                        | "set_in"
                )
        })
        .collect()
}

fn lower_expr(node: Node<'_>, src: &Lowering<'_>) -> Expr {
    let sp = span_of(node);
    match node.kind() {
        "parentheses" => {
            if let Some(inner) = expr_children(node).into_iter().next() {
                lower_expr(inner, src)
            } else {
                Expr::new(ExprKind::Unsupported(text_of(node, src).into()), sp)
            }
        }
        "label" => {
            if let Some(inner) = node.child_by_field_name("expression") {
                // Like LET, a label introduces a scope rather than a direct
                // operator application for the temporal operand check.
                let body = Box::new(lower_expr(inner, src));
                Expr::new(ExprKind::Let { defs: Vec::new(), body }, sp)
            } else {
                Expr::new(ExprKind::Unsupported(text_of(node, src).into()), sp)
            }
        }
        "boolean" => {
            let b = text_of(node, src) == "TRUE";
            Expr::new(ExprKind::Bool(b), sp)
        }
        "nat_number" => {
            let n = text_of(node, src).parse::<i64>().unwrap_or(0);
            Expr::new(ExprKind::Int(n), sp)
        }
        "hex_number" => {
            let raw = text_of(node, src).trim_start_matches("\\h").trim_start_matches("\\H");
            let n = i64::from_str_radix(raw, 16).unwrap_or(0);
            Expr::new(ExprKind::Int(n), sp)
        }
        "binary_number" => {
            let raw = text_of(node, src).trim_start_matches("\\b").trim_start_matches("\\B");
            let n = i64::from_str_radix(raw, 2).unwrap_or(0);
            Expr::new(ExprKind::Int(n), sp)
        }
        "octal_number" => {
            let raw = text_of(node, src).trim_start_matches("\\o").trim_start_matches("\\O");
            let n = i64::from_str_radix(raw, 8).unwrap_or(0);
            Expr::new(ExprKind::Int(n), sp)
        }
        "string" => {
            let raw = text_of(node, src);
            let inner = raw.strip_prefix('"').and_then(|s| s.strip_suffix('"')).unwrap_or(raw);
            Expr::new(ExprKind::Str(unescape_tla_str(inner)), sp)
        }
        "nat_number_set" => Expr::new(ExprKind::NatSet, sp),
        "int_number_set" => Expr::new(ExprKind::IntSet, sp),
        "real_number_set" => Expr::new(ExprKind::Ident("Real".into()), sp),
        "boolean_set" => Expr::new(ExprKind::BoolSet, sp),
        "string_set" => Expr::new(ExprKind::StrSet, sp),
        "identifier_ref" | "identifier" => {
            let t = text_of(node, src);
            match t {
                "TRUE" => Expr::new(ExprKind::Bool(true), sp),
                "FALSE" => Expr::new(ExprKind::Bool(false), sp),
                "BOOLEAN" => Expr::new(ExprKind::BoolSet, sp),
                "Nat" => Expr::new(ExprKind::NatSet, sp),
                "Int" => Expr::new(ExprKind::IntSet, sp),
                "STRING" => Expr::new(ExprKind::StrSet, sp),
                _ => Expr::new(ExprKind::Ident(t.to_string()), sp),
            }
        }
        "prev_func_val" => Expr::new(ExprKind::PrevFuncVal, sp),

        "conj_list" => {
            let mut items = Vec::new();
            let mut c = node.walk();
            for ch in node.named_children(&mut c) {
                if ch.kind() == "conj_item"
                    && let Some(e) = expr_children(ch).into_iter().next()
                {
                    items.push(lower_expr(e, src));
                }
            }
            Expr::new(ExprKind::ConjList(items), sp)
        }
        "disj_list" => {
            let mut items = Vec::new();
            let mut c = node.walk();
            for ch in node.named_children(&mut c) {
                if ch.kind() == "disj_item"
                    && let Some(e) = expr_children(ch).into_iter().next()
                {
                    items.push(lower_expr(e, src));
                }
            }
            Expr::new(ExprKind::DisjList(items), sp)
        }

        "bound_prefix_op" => {
            let sym = node.child_by_field_name("symbol").map(|n| n.kind()).unwrap_or("");
            let rhs = node
                .child_by_field_name("rhs")
                .map(|n| lower_expr(n, src))
                .unwrap_or_else(|| Expr::new(ExprKind::Unsupported("missing rhs".into()), sp));
            src.unary(sym, rhs, node)
        }

        "bound_postfix_op" => {
            let sym = node.child_by_field_name("symbol").map(|n| n.kind()).unwrap_or("");
            let lhs = node
                .child_by_field_name("lhs")
                .map(|n| lower_expr(n, src))
                .unwrap_or_else(|| Expr::new(ExprKind::Unsupported("missing lhs".into()), sp));
            src.unary(sym, lhs, node)
        }

        "bound_infix_op" => {
            let sym_node = node.child_by_field_name("symbol");
            let sym = sym_node.map(|n| n.kind()).unwrap_or("");
            let operand = |field: &str| {
                let Some(n) = node.child_by_field_name(field) else {
                    return Expr::new(ExprKind::Unsupported(format!("missing {field}")), sp);
                };
                let mut value = lower_expr(n, src);
                // A \X B \X C constructs triples, but A \X (B \X C)
                // constructs pairs. Only flatten the ungrouped chain.
                if sym == "times"
                    && n.kind() == "parentheses"
                    && let ExprKind::Infix(op @ InfixOp::CartProd, _, _) = &mut value.kind
                {
                    *op = InfixOp::GroupedCartProd;
                }
                value
            };
            let lhs = operand("lhs");
            let rhs = operand("rhs");
            src.infix(sym, lhs, rhs, sp)
        }

        // TLA+ also permits binary symbols in prefix position, e.g. +(x, y).
        "bound_nonfix_op" => {
            if let Some(name) = node.child_by_field_name("symbol")
                && let Some(symbol) = name.named_child(0)
            {
                let args: Vec<_> = expr_children(node).into_iter().filter(|&n| n != name).collect();
                if name.kind() == "infix_op_symbol"
                    && let [lhs, rhs] = args.as_slice()
                {
                    return src.infix(
                        symbol.kind(),
                        lower_expr(*lhs, src),
                        lower_expr(*rhs, src),
                        sp,
                    );
                }
                if matches!(name.kind(), "prefix_op_symbol" | "postfix_op_symbol")
                    && let [arg] = args.as_slice()
                {
                    return src.unary(symbol.kind(), lower_expr(*arg, src), node);
                }
            }
            Expr::new(ExprKind::Unsupported(text_of(node, src).into()), sp)
        }

        // Higher-order operators may accept a symbol as an actual parameter.
        // Wrap built-in operations in lambdas for the ordinary beta reducer.
        "infix_op_symbol" | "prefix_op_symbol" | "postfix_op_symbol" => {
            let Some(symbol) = node.named_child(0) else {
                return Expr::new(ExprKind::Unsupported(text_of(node, src).into()), sp);
            };
            if let Some(name) = src.symbols.get(symbol.kind()) {
                return Expr::new(ExprKind::Ident(name.clone()), sp);
            }
            let arg = |s: &str| Expr::new(ExprKind::Ident(s.to_owned()), sp);
            let (params, body) = if node.kind() == "infix_op_symbol" {
                (
                    vec!["_lhs".into(), "_rhs".into()],
                    src.infix(symbol.kind(), arg("_lhs"), arg("_rhs"), sp),
                )
            } else {
                (vec!["_arg".into()], src.unary(symbol.kind(), arg("_arg"), node))
            };
            Expr::new(ExprKind::Lambda { params, body: Box::new(body) }, sp)
        }

        "bound_op" => {
            let callee = node
                .child_by_field_name("name")
                .map(|n| lower_expr(n, src))
                .unwrap_or_else(|| Expr::new(ExprKind::Unsupported("missing callee".into()), sp));
            let mut args = Vec::new();
            let mut c = node.walk();
            for ch in node.children_by_field_name("parameter", &mut c) {
                if ch.is_named() {
                    args.push(lower_expr(ch, src));
                }
            }
            Expr::new(ExprKind::Apply { callee: Box::new(callee), args }, sp)
        }

        "prefixed_op" => {
            let mut prefix = Vec::new();
            if let Some(p) = node.child_by_field_name("prefix") {
                let mut c = p.walk();
                for ch in p.named_children(&mut c) {
                    prefix.push(text_of(ch, src).trim_end_matches('!').to_string());
                }
            }
            let op = match node.child_by_field_name("op") {
                Some(n) if n.kind() == "bound_nonfix_op" => {
                    if let Some(name) = n.child_by_field_name("symbol")
                        && let Some(symbol) = name.named_child(0)
                    {
                        let args: Vec<Expr> = expr_children(n)
                            .into_iter()
                            .filter(|&c| c != name)
                            .map(|c| lower_expr(c, src))
                            .collect();
                        Expr::new(
                            ExprKind::Apply {
                                callee: Box::new(Expr::new(
                                    ExprKind::Ident(format!("op_{}", symbol.kind())),
                                    span_of(name),
                                )),
                                args,
                            },
                            span_of(n),
                        )
                    } else {
                        lower_expr(n, src)
                    }
                }
                Some(n) if n.kind().ends_with("_op_symbol") => {
                    if let Some(symbol) = n.named_child(0) {
                        Expr::new(ExprKind::Ident(format!("op_{}", symbol.kind())), span_of(n))
                    } else {
                        lower_expr(n, src)
                    }
                }
                Some(n) => lower_expr(n, src),
                None => Expr::new(ExprKind::Unsupported("missing prefixed op".into()), sp),
            };
            Expr::new(ExprKind::ModuleRef { prefix, op: Box::new(op) }, sp)
        }

        "subexpression" => {
            let mut prefix = Vec::new();
            let mut nav: Option<Expr> = None;
            let mut c = node.walk();
            for ch in node.named_children(&mut c) {
                match ch.kind() {
                    "subexpr_prefix" => {
                        let mut pc = ch.walk();
                        for pch in ch.named_children(&mut pc) {
                            let raw = text_of(pch, src).trim_end_matches('!').to_string();
                            if !raw.is_empty() {
                                prefix.push(raw);
                            }
                        }
                    }
                    "subexpr_tree_nav" => {
                        let raw = text_of(ch, src).trim();
                        if let Ok(n) = raw.parse::<i64>() {
                            nav = Some(Expr::new(ExprKind::Int(n), span_of(ch)));
                        } else {
                            nav = Some(Expr::new(ExprKind::Ident(raw.to_string()), span_of(ch)));
                        }
                    }
                    _ => {}
                }
            }
            let op = nav
                .unwrap_or_else(|| Expr::new(ExprKind::Unsupported(text_of(node, src).into()), sp));
            Expr::new(ExprKind::ModuleRef { prefix, op: Box::new(op) }, sp)
        }

        "bounded_quantification" => {
            let kind = match node.child_by_field_name("quantifier").map(|n| n.kind()) {
                Some("exists") => QuantKind::Exists,
                _ => QuantKind::Forall,
            };
            let mut bounds = Vec::new();
            let mut c = node.walk();
            for ch in node.children_by_field_name("bound", &mut c) {
                if ch.kind() == "quantifier_bound" {
                    bounds.push(lower_quant_bound(ch, src));
                }
            }
            let body =
                node.child_by_field_name("expression").map(|n| lower_expr(n, src)).unwrap_or_else(
                    || Expr::new(ExprKind::Unsupported("missing quant body".into()), sp),
                );
            Expr::new(ExprKind::Quant { kind, bounds, body: Box::new(body) }, sp)
        }

        "unbounded_quantification" => {
            let (is_temporal, kind) = match node.child_by_field_name("quantifier").map(|n| n.kind())
            {
                Some("temporal_exists") => (true, QuantKind::Exists),
                Some("temporal_forall") => (true, QuantKind::Forall),
                Some("exists") => (false, QuantKind::Exists),
                _ => (false, QuantKind::Forall),
            };
            let mut vars = Vec::new();
            let mut c = node.walk();
            for ch in node.children_by_field_name("intro", &mut c) {
                if ch.kind() == "identifier" {
                    vars.push(text_of(ch, src).to_string());
                }
            }
            let body =
                node.child_by_field_name("expression").map(|n| lower_expr(n, src)).unwrap_or_else(
                    || Expr::new(ExprKind::Unsupported("missing quant body".into()), sp),
                );
            if is_temporal {
                Expr::new(ExprKind::TemporalQuant { kind, vars, body: Box::new(body) }, sp)
            } else {
                Expr::new(ExprKind::UnboundedQuant { kind, vars, body: Box::new(body) }, sp)
            }
        }

        "choose" => {
            let pat = match node.child_by_field_name("intro") {
                Some(n) if n.kind() == "tuple_of_identifiers" => {
                    let mut tc = n.walk();
                    let names = n
                        .named_children(&mut tc)
                        .filter(|x| x.kind() == "identifier")
                        .map(|x| text_of(x, src).to_string())
                        .collect();
                    BoundPat::Tuple(names)
                }
                Some(n) => BoundPat::Ident(text_of(n, src).to_string()),
                None => BoundPat::Ident("_".to_string()),
            };
            let domain = node.child_by_field_name("set").map(|n| Box::new(lower_expr(n, src)));
            let body =
                node.child_by_field_name("expression").map(|n| lower_expr(n, src)).unwrap_or_else(
                    || Expr::new(ExprKind::Unsupported("missing choose body".into()), sp),
                );
            Expr::new(ExprKind::Choose { pat, domain, body: Box::new(body) }, sp)
        }

        "if_then_else" => {
            let cond = node
                .child_by_field_name("if")
                .map(|n| lower_expr(n, src))
                .unwrap_or_else(|| Expr::new(ExprKind::Bool(false), sp));
            let then_br = node
                .child_by_field_name("then")
                .map(|n| lower_expr(n, src))
                .unwrap_or_else(|| Expr::new(ExprKind::Bool(false), sp));
            let else_br = node
                .child_by_field_name("else")
                .map(|n| lower_expr(n, src))
                .unwrap_or_else(|| Expr::new(ExprKind::Bool(false), sp));
            Expr::new(
                ExprKind::If {
                    cond: Box::new(cond),
                    then_br: Box::new(then_br),
                    else_br: Box::new(else_br),
                },
                sp,
            )
        }

        "case" => {
            let mut arms = Vec::new();
            let mut other = None;
            let mut c = node.walk();
            for ch in node.named_children(&mut c) {
                match ch.kind() {
                    "case_arm" => {
                        let kids = expr_children(ch);
                        if kids.len() >= 2 {
                            arms.push((lower_expr(kids[0], src), lower_expr(kids[1], src)));
                        }
                    }
                    "other_arm" => {
                        if let Some(e) = expr_children(ch).into_iter().next() {
                            other = Some(Box::new(lower_expr(e, src)));
                        }
                    }
                    _ => {}
                }
            }
            Expr::new(ExprKind::Case { arms, other }, sp)
        }

        "let_in" => {
            let mut scope = src.clone();
            for child in node.children_by_field_name("definitions", &mut node.walk()) {
                scope.declare(child);
            }
            let src = &scope;
            let mut defs = Vec::new();
            let mut c = node.walk();
            for ch in node.children_by_field_name("definitions", &mut c) {
                match ch.kind() {
                    "operator_definition" => defs.push(lower_op_def(ch, src, true)),
                    "function_definition" => defs.push(lower_func_def(ch, src, true)),
                    "module_definition" => {
                        if let Some(inst) = lower_module_def(ch, src, true)
                            && !is_stdlib_module(&inst.module)
                        {
                            defs.push(encode_let_instance(inst));
                        }
                    }
                    "instance" => {
                        let inst = lower_instance(ch, None, vec![], true, src);
                        if !is_stdlib_module(&inst.module) {
                            defs.push(encode_let_instance(inst));
                        }
                    }
                    _ => {}
                }
            }
            let body = node
                .child_by_field_name("expression")
                .map(|n| lower_expr(n, src))
                .unwrap_or_else(|| Expr::new(ExprKind::Unsupported("missing let body".into()), sp));
            Expr::new(ExprKind::Let { defs, body: Box::new(body) }, sp)
        }

        "finite_set_literal" => {
            let elems = expr_children(node).into_iter().map(|n| lower_expr(n, src)).collect();
            Expr::new(ExprKind::SetLit(elems), sp)
        }

        "set_filter" => {
            let bound = node
                .child_by_field_name("generator")
                .map(|n| lower_quant_bound(n, src))
                .unwrap_or_else(|| QuantBound {
                    pats: vec![],
                    domain: Expr::new(ExprKind::SetLit(vec![]), sp),
                });
            let filter = node
                .child_by_field_name("filter")
                .map(|n| lower_expr(n, src))
                .unwrap_or_else(|| Expr::new(ExprKind::Bool(true), sp));
            Expr::new(ExprKind::SetFilter { bound: Box::new(bound), filter: Box::new(filter) }, sp)
        }

        "set_map" => {
            let expr =
                node.child_by_field_name("map").map(|n| lower_expr(n, src)).unwrap_or_else(|| {
                    Expr::new(ExprKind::Unsupported("missing set_map expr".into()), sp)
                });
            let mut bounds = Vec::new();
            let mut c = node.walk();
            for ch in node.children_by_field_name("generator", &mut c) {
                if ch.kind() == "quantifier_bound" {
                    bounds.push(lower_quant_bound(ch, src));
                }
            }
            Expr::new(ExprKind::SetMap { expr: Box::new(expr), bounds }, sp)
        }

        "function_literal" => {
            let mut bounds = Vec::new();
            let mut body_node = None;
            let mut c = node.walk();
            for ch in node.named_children(&mut c) {
                if is_comment_or_line(ch.kind()) || ch.kind() == "all_map_to" {
                    continue;
                }
                if ch.kind() == "quantifier_bound" {
                    bounds.push(lower_quant_bound(ch, src));
                } else {
                    body_node = Some(ch);
                }
            }
            let body = body_node.map(|n| lower_expr(n, src)).unwrap_or_else(|| {
                Expr::new(ExprKind::Unsupported("missing func body".into()), sp)
            });
            Expr::new(ExprKind::FuncLit { bounds, body: Box::new(body) }, sp)
        }

        "set_of_functions" => {
            let kids = expr_children(node);
            if kids.len() >= 2 {
                Expr::new(
                    ExprKind::FuncSet {
                        domain: Box::new(lower_expr(kids[0], src)),
                        codomain: Box::new(lower_expr(kids[1], src)),
                    },
                    sp,
                )
            } else {
                Expr::new(ExprKind::Unsupported(text_of(node, src).into()), sp)
            }
        }

        "function_evaluation" => {
            let kids = expr_children(node);
            if kids.len() >= 2 {
                let base = lower_expr(kids[0], src);
                let args = kids[1..].iter().map(|&k| lower_expr(k, src)).collect();
                Expr::new(ExprKind::FuncApply { base: Box::new(base), args }, sp)
            } else {
                Expr::new(ExprKind::Unsupported(text_of(node, src).into()), sp)
            }
        }

        "record_literal" => {
            let mut fields = Vec::new();
            let mut c = node.walk();
            let kids: Vec<_> = node
                .named_children(&mut c)
                .filter(|n| !is_comment_or_line(n.kind()) && n.kind() != "all_map_to")
                .collect();
            let mut i = 0;
            while i + 1 < kids.len() {
                let fname = text_of(kids[i], src).to_string();
                let fval = lower_expr(kids[i + 1], src);
                fields.push((fname, fval));
                i += 2;
            }
            Expr::new(ExprKind::RecordLit(fields), sp)
        }

        "set_of_records" => {
            let mut fields = Vec::new();
            let mut c = node.walk();
            let kids: Vec<_> =
                node.named_children(&mut c).filter(|n| !is_comment_or_line(n.kind())).collect();
            let mut i = 0;
            while i + 1 < kids.len() {
                let fname = text_of(kids[i], src).to_string();
                let fset = lower_expr(kids[i + 1], src);
                fields.push((fname, fset));
                i += 2;
            }
            Expr::new(ExprKind::RecordSet(fields), sp)
        }

        "record_value" => {
            let kids = expr_children(node);
            if kids.len() >= 2 {
                let base = lower_expr(kids[0], src);
                let field = text_of(kids[1], src).to_string();
                Expr::new(ExprKind::FieldAccess(Box::new(base), field), sp)
            } else {
                Expr::new(ExprKind::Unsupported(text_of(node, src).into()), sp)
            }
        }

        "tuple_literal" => {
            let elems = expr_children(node).into_iter().map(|n| lower_expr(n, src)).collect();
            Expr::new(ExprKind::TupleLit(elems), sp)
        }

        "except" => {
            let base = node
                .child_by_field_name("expr_to_update")
                .map(|n| lower_expr(n, src))
                .unwrap_or_else(|| {
                    Expr::new(ExprKind::Unsupported("missing except base".into()), sp)
                });
            let mut updates = Vec::new();
            let mut c = node.walk();
            for ch in node.named_children(&mut c) {
                if ch.kind() == "except_update" {
                    let mut path = Vec::new();
                    let mut sc = ch.walk();
                    for spec in ch.children_by_field_name("update_specifier", &mut sc) {
                        if spec.kind() == "except_update_specifier" {
                            let mut spc = spec.walk();
                            for step in spec.named_children(&mut spc) {
                                match step.kind() {
                                    "except_update_fn_appl" => {
                                        let args = expr_children(step)
                                            .into_iter()
                                            .map(|n| lower_expr(n, src))
                                            .collect();
                                        path.push(ExceptStep::Index(args));
                                    }
                                    "except_update_record_field" => {
                                        if let Some(f) = expr_children(step).into_iter().next() {
                                            path.push(ExceptStep::Field(
                                                text_of(f, src).to_string(),
                                            ));
                                        }
                                    }
                                    _ => {}
                                }
                            }
                        }
                    }
                    let val = ch
                        .child_by_field_name("new_val")
                        .map(|n| lower_expr(n, src))
                        .unwrap_or_else(|| {
                            Expr::new(
                                ExprKind::Unsupported("missing except val".into()),
                                span_of(ch),
                            )
                        });
                    updates.push(ExceptUpdate { path, value: val });
                }
            }
            Expr::new(ExprKind::Except { base: Box::new(base), updates }, sp)
        }

        "fairness" => {
            let raw = text_of(node, src);
            let strong = raw.starts_with("SF_");
            let kids = expr_children(node);
            if kids.len() >= 2 {
                Expr::new(
                    ExprKind::Fairness {
                        strong,
                        shadowed: Vec::new(),
                        instance_guard: None,
                        vars: Box::new(lower_expr(kids[0], src)),
                        action: Box::new(lower_expr(kids[1], src)),
                    },
                    sp,
                )
            } else {
                Expr::new(ExprKind::Unsupported(raw.into()), sp)
            }
        }

        "step_expr_or_stutter" | "step_expr_no_stutter" => {
            let no_stutter = node.kind() == "step_expr_no_stutter";
            let kids = expr_children(node);
            if kids.len() >= 2 {
                Expr::new(
                    ExprKind::Stutter {
                        no_stutter,
                        action: Box::new(lower_expr(kids[0], src)),
                        vars: Box::new(lower_expr(kids[1], src)),
                    },
                    sp,
                )
            } else {
                Expr::new(ExprKind::Unsupported(text_of(node, src).into()), sp)
            }
        }

        "lambda" => {
            let mut params = Vec::new();
            let mut body_node = None;
            let mut c = node.walk();
            for ch in node.named_children(&mut c) {
                if is_comment_or_line(ch.kind()) {
                    continue;
                }
                if ch.kind() == "identifier" {
                    params.push(text_of(ch, src).to_string());
                } else {
                    body_node = Some(ch);
                }
            }
            let body = body_node.map(|n| lower_expr(n, src)).unwrap_or_else(|| {
                Expr::new(ExprKind::Unsupported("missing lambda body".into()), sp)
            });
            Expr::new(ExprKind::Lambda { params, body: Box::new(body) }, sp)
        }

        _ => Expr::new(ExprKind::Unsupported(text_of(node, src).into()), sp),
    }
}

fn unescape_tla_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut chars = s.chars();
    while let Some(c) = chars.next() {
        if c == '\\' {
            match chars.next() {
                Some('n') => out.push('\n'),
                Some('t') => out.push('\t'),
                Some('r') => out.push('\r'),
                Some('"') => out.push('"'),
                Some('\\') => out.push('\\'),
                Some(other) => {
                    out.push('\\');
                    out.push(other);
                }
                None => out.push('\\'),
            }
        } else {
            out.push(c);
        }
    }
    out
}
