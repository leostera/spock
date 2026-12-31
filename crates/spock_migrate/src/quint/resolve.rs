//! Module graph loading, import/export/instance flattening, and target module selection.

use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};

use crate::{
    observe::MigrateObserver,
    quint::{ast::*, parse::parse_quint},
};

/// A flattened, self-contained Quint module ready for type inference and Spock emission.
#[derive(Clone, Debug)]
pub struct ResolvedModule {
    pub name: String,
    pub decls: Vec<QDecl>,
    /// Concrete values supplied for `const` declarations via `import M(c = e).*`.
    pub const_bindings: HashMap<String, QExpr>,
    /// Operator names imported from external helper files (`from "..."`) — eligible for tree-shaking
    /// if never referenced by the target module.
    pub external_ops: HashSet<String>,
    /// Diagnostics produced during module resolution (e.g., missing external files).
    pub diagnostics: Vec<String>,
}

/// Resolve an in-memory Quint source string (no filesystem imports).
pub fn resolve_str(src: &str, target_module: Option<&str>) -> Result<ResolvedModule, String> {
    let file = parse_quint(src)?;
    if file.modules.is_empty() {
        return Err("quint file contains no `module` declarations".to_string());
    }
    let mut modules: HashMap<String, QModule> = HashMap::new();
    let order: Vec<String> = file.modules.iter().map(|m| m.name.clone()).collect();
    for m in file.modules {
        modules.insert(m.name.clone(), m);
    }
    resolve_from_map(&modules, &order, target_module, None)
}

/// Resolve a `.qnt` file on disk, following `from "..."` imports relative to its directory.
pub fn resolve_file(path: &Path, target_module: Option<&str>) -> Result<ResolvedModule, String> {
    resolve_file_with_observer(path, target_module, &mut None)
}

pub(crate) fn resolve_file_with_observer(
    path: &Path,
    target_module: Option<&str>,
    observer: &mut Option<&mut dyn MigrateObserver>,
) -> Result<ResolvedModule, String> {
    let src = std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
    if let Some(obs) = observer.as_deref_mut() {
        obs.on_file_read(path, &src);
    }
    let entry_file = parse_quint(&src)?;
    if entry_file.modules.is_empty() {
        return Err(format!("{}: contains no `module` declarations", path.display()));
    }

    let mut modules: HashMap<String, QModule> = HashMap::new();
    let order: Vec<String> = entry_file.modules.iter().map(|m| m.name.clone()).collect();
    let base_dir = path.parent().unwrap_or_else(|| Path::new(".")).to_path_buf();

    let mut pending_files: Vec<(PathBuf, String)> = Vec::new();
    for m in entry_file.modules {
        collect_from_paths(&m, &base_dir, &mut pending_files);
        modules.insert(m.name.clone(), m);
    }

    let mut visited_files: HashMap<PathBuf, VisitedFile> = HashMap::new();
    let canonical = path.canonicalize().unwrap_or_else(|_| path.to_path_buf());
    visited_files.insert(
        canonical,
        VisitedFile {
            parent_canon: canonical_parent(path, &base_dir),
            has_relative_imports: !pending_files.is_empty(),
            parse_failed: false,
            content: Some(src),
        },
    );

    // Traversal order is deterministic (LIFO pending stack). If every processed candidate keeps
    // the same bytes and canonical identity and every missing probe remains absent, resolution
    // replays exactly; the parent/parse heuristics below are belt-and-braces for any edge case.
    let mut missing_diags = Vec::new();
    while let Some((dir, rel)) = pending_files.pop() {
        let mut candidate = dir.join(&rel);
        if candidate.extension().is_none() {
            candidate.set_extension("qnt");
        }
        let canon = candidate.canonicalize().unwrap_or_else(|_| candidate.clone());
        if let Some(prev) = visited_files.get(&canon) {
            if let Some(obs) = observer.as_deref_mut() {
                if prev.parse_failed {
                    obs.on_incomplete_observation();
                } else if prev.has_relative_imports {
                    let cand_parent = canonical_parent(&candidate, &dir);
                    if cand_parent.is_none() || cand_parent != prev.parent_canon {
                        obs.on_incomplete_observation();
                    }
                }
                match std::fs::read_to_string(&candidate) {
                    Ok(dep_src) => {
                        if prev.content.as_deref() != Some(dep_src.as_str()) {
                            obs.on_incomplete_observation();
                        }
                        obs.on_file_read(&candidate, &dep_src);
                    }
                    Err(e)
                        if matches!(
                            e.kind(),
                            std::io::ErrorKind::NotFound | std::io::ErrorKind::NotADirectory
                        ) =>
                    {
                        if prev.content.is_some() {
                            obs.on_incomplete_observation();
                        }
                        obs.on_missing_probe(&candidate);
                    }
                    Err(_) => obs.on_incomplete_observation(),
                }
            }
            continue;
        }
        match std::fs::read_to_string(&candidate) {
            Ok(dep_src) => {
                if let Some(obs) = observer.as_deref_mut() {
                    obs.on_file_read(&candidate, &dep_src);
                }
                let mut has_relative_imports = false;
                let mut parse_failed = false;
                match parse_quint(&dep_src) {
                    Ok(dep_file) => {
                        let dep_dir = candidate.parent().unwrap_or(&dir).to_path_buf();
                        let before = pending_files.len();
                        for m in dep_file.modules {
                            collect_from_paths(&m, &dep_dir, &mut pending_files);
                            modules.entry(m.name.clone()).or_insert(m);
                        }
                        has_relative_imports = pending_files.len() > before;
                    }
                    Err(e) => {
                        parse_failed = true;
                        missing_diags.push(format!("failed to parse `{rel}`: {e}"));
                    }
                }
                visited_files.insert(
                    canon,
                    VisitedFile {
                        parent_canon: canonical_parent(&candidate, &dir),
                        has_relative_imports,
                        parse_failed,
                        content: Some(dep_src),
                    },
                );
            }
            Err(e) => {
                if matches!(
                    e.kind(),
                    std::io::ErrorKind::NotFound | std::io::ErrorKind::NotADirectory
                ) {
                    if let Some(obs) = observer.as_deref_mut() {
                        obs.on_missing_probe(&candidate);
                    }
                } else if let Some(obs) = observer.as_deref_mut() {
                    obs.on_incomplete_observation();
                }
                visited_files.insert(
                    canon,
                    VisitedFile {
                        parent_canon: canonical_parent(&candidate, &dir),
                        has_relative_imports: false,
                        parse_failed: false,
                        content: None,
                    },
                );
                missing_diags.push(format!("could not load imported file `{rel}`"));
            }
        }
    }

    let mut resolved = resolve_from_map(&modules, &order, target_module, Some(&base_dir))?;
    resolved.diagnostics.extend(missing_diags);
    Ok(resolved)
}

struct VisitedFile {
    parent_canon: Option<PathBuf>,
    has_relative_imports: bool,
    parse_failed: bool,
    content: Option<String>,
}

fn canonical_parent(path: &Path, fallback_dir: &Path) -> Option<PathBuf> {
    let dir = match path.parent() {
        Some(p) if !p.as_os_str().is_empty() => p,
        _ => fallback_dir,
    };
    if dir.as_os_str().is_empty() {
        Path::new(".").canonicalize().ok()
    } else {
        dir.canonicalize().ok()
    }
}

fn collect_from_paths(m: &QModule, dir: &Path, out: &mut Vec<(PathBuf, String)>) {
    for d in &m.decls {
        match d {
            QDecl::Import(QImport { from: Some(f), .. })
            | QDecl::Instance(QInstance { from: Some(f), .. }) => {
                out.push((dir.to_path_buf(), f.clone()));
            }
            _ => {}
        }
    }
}

fn resolve_from_map(
    modules: &HashMap<String, QModule>,
    entry_order: &[String],
    target_module: Option<&str>,
    _base_dir: Option<&Path>,
) -> Result<ResolvedModule, String> {
    // Choose which module in the entry file to migrate.
    let chosen_name = if let Some(req) = target_module {
        if modules.contains_key(req) {
            req.to_string()
        } else {
            // Fall back to heuristic selection if `--model` is a custom model name.
            pick_primary_module(modules, entry_order)
        }
    } else {
        pick_primary_module(modules, entry_order)
    };

    let mut diags = Vec::new();
    let mut const_bindings = HashMap::new();
    let mut external_ops = HashSet::new();
    let mut seen_decls: HashSet<String> = HashSet::new();
    let mut stack: HashSet<String> = HashSet::new();
    let entry_set: HashSet<String> = entry_order.iter().cloned().collect();
    let decls = flatten_module(
        &chosen_name,
        None,
        &HashMap::new(),
        modules,
        &entry_set,
        &mut const_bindings,
        &mut external_ops,
        &mut seen_decls,
        &mut stack,
        &mut diags,
        true,
    );

    Ok(ResolvedModule {
        name: chosen_name,
        decls,
        const_bindings,
        external_ops,
        diagnostics: diags,
    })
}

fn pick_primary_module(modules: &HashMap<String, QModule>, entry_order: &[String]) -> String {
    // Prefer the last module in the file that has vars, actions, or instantiates another module
    // (e.g., `two_phase_commit_3` instantiating `two_phase_commit`, or `instances`, or `imports`).
    let mut best: Option<(i32, String)> = None;
    for (idx, name) in entry_order.iter().enumerate() {
        let Some(m) = modules.get(name) else { continue };
        let has_vars = m.decls.iter().any(|d| matches!(d, QDecl::Var { .. }));
        let has_consts = m.decls.iter().any(|d| matches!(d, QDecl::Const { .. }));
        let has_init = m.decls.iter().any(|d| {
            matches!(d, QDecl::Oper(op) if op.qualifier == QQualifier::Action && (op.name == "init" || op.name == "Init"))
        });
        let has_step = m.decls.iter().any(|d| {
            matches!(d, QDecl::Oper(op) if op.qualifier == QQualifier::Action && matches!(op.name.as_str(), "step" | "next" | "Next" | "Step"))
        });
        let has_instance = m.decls.iter().any(|d| matches!(d, QDecl::Instance(_)));
        let has_import = m.decls.iter().any(|d| matches!(d, QDecl::Import(_)));

        let mut score = idx as i32;
        if has_init {
            score += 60;
        }
        if has_step {
            score += 80;
        }
        if has_vars {
            score += 50;
        }
        if has_instance {
            score += 220;
        }
        if has_import && !has_consts {
            score += 90;
        }
        if has_consts {
            score -= 80;
        }
        if best.as_ref().is_none_or(|(s, _)| score >= *s) {
            best = Some((score, name.clone()));
        }
    }
    best.map(|(_, n)| n).unwrap_or_else(|| entry_order.last().cloned().unwrap_or_default())
}

#[allow(clippy::too_many_arguments)]
fn flatten_module(
    mod_name: &str,
    prefix: Option<&str>,
    overrides: &HashMap<String, QExpr>,
    modules: &HashMap<String, QModule>,
    entry_modules: &HashSet<String>,
    const_bindings: &mut HashMap<String, QExpr>,
    external_ops: &mut HashSet<String>,
    seen_decls: &mut HashSet<String>,
    stack: &mut HashSet<String>,
    diags: &mut Vec<String>,
    include_non_exported_imports: bool,
) -> Vec<QDecl> {
    let Some(module) = modules.get(mod_name) else {
        diags.push(format!("imported module `{mod_name}` not found"));
        return Vec::new();
    };
    let stack_key = format!("{}:{}", mod_name, prefix.unwrap_or(""));
    if !stack.insert(stack_key.clone()) {
        return Vec::new();
    }

    let is_external = !entry_modules.contains(mod_name);
    // Collect names defined locally in this module so we can prefix internal references.
    let local_names: HashSet<String> = collect_defined_names(module);
    // Track local `import Mod as Alias` bindings so `export Alias.*` resolves `Alias` -> `Mod`.
    let mut import_aliases: HashMap<String, String> = HashMap::new();

    let mut out = Vec::new();

    for decl in &module.decls {
        match decl {
            QDecl::Import(imp) => {
                if let QImportKind::Qualified { alias: Some(a) } = &imp.kind {
                    import_aliases.insert(a.clone(), imp.module.clone());
                }
                if !include_non_exported_imports {
                    continue;
                }
                match &imp.kind {
                    QImportKind::Star => {
                        let sub = flatten_module(
                            &imp.module,
                            prefix,
                            &HashMap::new(),
                            modules,
                            entry_modules,
                            const_bindings,
                            external_ops,
                            seen_decls,
                            stack,
                            diags,
                            false,
                        );
                        out.extend(sub);
                    }
                    QImportKind::Item(item) => {
                        let sub = flatten_module(
                            &imp.module,
                            prefix,
                            &HashMap::new(),
                            modules,
                            entry_modules,
                            const_bindings,
                            external_ops,
                            seen_decls,
                            stack,
                            diags,
                            false,
                        );
                        for d in sub {
                            if decl_name(&d).is_none_or(|n| n == item)
                                || matches!(
                                    d,
                                    QDecl::TypeAbstract { .. }
                                        | QDecl::TypeAlias { .. }
                                        | QDecl::TypeSum { .. }
                                        | QDecl::Const { .. }
                                )
                            {
                                out.push(d);
                            }
                        }
                    }
                    QImportKind::Qualified { alias } => {
                        let base_alias = alias.as_deref().unwrap_or(&imp.module);
                        let combined = match prefix {
                            Some(p) => format!("{p}::{base_alias}"),
                            None => base_alias.to_string(),
                        };
                        let sub = flatten_module(
                            &imp.module,
                            Some(&combined),
                            &HashMap::new(),
                            modules,
                            entry_modules,
                            const_bindings,
                            external_ops,
                            seen_decls,
                            stack,
                            diags,
                            false,
                        );
                        out.extend(sub);
                    }
                }
            }
            QDecl::Export(exp) => {
                let target_mod =
                    import_aliases.get(&exp.module).map(String::as_str).unwrap_or(&exp.module);
                match &exp.kind {
                    QImportKind::Star => {
                        let sub = flatten_module(
                            target_mod,
                            prefix,
                            &HashMap::new(),
                            modules,
                            entry_modules,
                            const_bindings,
                            external_ops,
                            seen_decls,
                            stack,
                            diags,
                            false,
                        );
                        out.extend(sub);
                    }
                    QImportKind::Item(item) => {
                        let sub = flatten_module(
                            target_mod,
                            prefix,
                            &HashMap::new(),
                            modules,
                            entry_modules,
                            const_bindings,
                            external_ops,
                            seen_decls,
                            stack,
                            diags,
                            false,
                        );
                        for d in sub {
                            if decl_name(&d).is_none_or(|n| n == item) {
                                out.push(d);
                            }
                        }
                    }
                    QImportKind::Qualified { alias } => {
                        let base_alias = alias.as_deref().unwrap_or(&exp.module);
                        let combined = match prefix {
                            Some(p) => format!("{p}::{base_alias}"),
                            None => base_alias.to_string(),
                        };
                        let sub = flatten_module(
                            target_mod,
                            Some(&combined),
                            &HashMap::new(),
                            modules,
                            entry_modules,
                            const_bindings,
                            external_ops,
                            seen_decls,
                            stack,
                            diags,
                            false,
                        );
                        out.extend(sub);
                    }
                }
            }
            QDecl::Instance(inst) => {
                let mut inst_overrides = HashMap::new();
                for (k, v) in &inst.overrides {
                    inst_overrides.insert(k.clone(), v.clone());
                }
                let combined_prefix = match (&inst.alias, prefix) {
                    (Some(a), Some(p)) => Some(format!("{p}::{a}")),
                    (Some(a), None) => Some(a.clone()),
                    (None, Some(p)) => Some(p.to_string()),
                    (None, None) => None,
                };
                let sub = flatten_module(
                    &inst.module,
                    combined_prefix.as_deref(),
                    &inst_overrides,
                    modules,
                    entry_modules,
                    const_bindings,
                    external_ops,
                    seen_decls,
                    stack,
                    diags,
                    true,
                );
                out.extend(sub);
            }
            other => {
                let rewritten = rewrite_decl(other, prefix, &local_names, overrides);
                if is_external && let QDecl::Oper(op) = &rewritten {
                    external_ops.insert(op.name.clone());
                }
                // If this is a `const` with an override value, record its binding!
                if let QDecl::Const { name, .. } = &rewritten {
                    let orig_name = match other {
                        QDecl::Const { name, .. } => name.as_str(),
                        _ => name.as_str(),
                    };
                    if let Some(val) = overrides.get(orig_name) {
                        const_bindings.insert(name.clone(), val.clone());
                    }
                }
                if let Some(key) = decl_dedup_key(&rewritten)
                    && !seen_decls.insert(key)
                {
                    continue;
                }
                out.push(rewritten);
            }
        }
    }

    stack.remove(&stack_key);
    out
}

fn collect_defined_names(module: &QModule) -> HashSet<String> {
    let mut names = HashSet::new();
    for d in &module.decls {
        match d {
            QDecl::Const { name, .. }
            | QDecl::Var { name, .. }
            | QDecl::TypeAbstract { name }
            | QDecl::TypeAlias { name, .. } => {
                names.insert(name.clone());
            }
            QDecl::TypeSum { name, variants, .. } => {
                names.insert(name.clone());
                for v in variants {
                    names.insert(v.label.clone());
                }
            }
            QDecl::Oper(op) => {
                names.insert(op.name.clone());
            }
            _ => {}
        }
    }
    names
}

fn decl_name(d: &QDecl) -> Option<&str> {
    match d {
        QDecl::Const { name, .. }
        | QDecl::Var { name, .. }
        | QDecl::Assume { name, .. }
        | QDecl::TypeAbstract { name }
        | QDecl::TypeAlias { name, .. }
        | QDecl::TypeSum { name, .. } => Some(name.as_str()),
        QDecl::Oper(op) => Some(op.name.as_str()),
        _ => None,
    }
}

fn decl_dedup_key(d: &QDecl) -> Option<String> {
    match d {
        QDecl::Const { name, .. } => Some(format!("const:{name}")),
        QDecl::Var { name, .. } => Some(format!("var:{name}")),
        QDecl::TypeAbstract { name } => Some(format!("type:{name}")),
        QDecl::TypeAlias { name, .. } => Some(format!("type:{name}")),
        QDecl::TypeSum { name, .. } => Some(format!("type:{name}")),
        QDecl::Oper(op) => Some(format!("oper:{}", op.name)),
        QDecl::Assume { name, .. } => Some(format!("assume:{name}")),
        _ => None,
    }
}

fn qualify(prefix: Option<&str>, name: &str) -> String {
    match prefix {
        Some(p) => format!("{p}::{name}"),
        None => name.to_string(),
    }
}

fn rewrite_decl(
    decl: &QDecl,
    prefix: Option<&str>,
    local_names: &HashSet<String>,
    overrides: &HashMap<String, QExpr>,
) -> QDecl {
    if prefix.is_none() && overrides.is_empty() {
        return decl.clone();
    }
    let bound = HashSet::new();
    match decl {
        QDecl::Const { name, ty } => {
            QDecl::Const { name: qualify(prefix, name), ty: rewrite_type(ty, prefix, local_names) }
        }
        QDecl::Var { name, ty } => {
            QDecl::Var { name: qualify(prefix, name), ty: rewrite_type(ty, prefix, local_names) }
        }
        QDecl::Assume { name, expr } => QDecl::Assume {
            name: qualify(prefix, name),
            expr: rewrite_expr(expr, prefix, local_names, overrides, &bound),
        },
        QDecl::TypeAbstract { name } => QDecl::TypeAbstract { name: qualify(prefix, name) },
        QDecl::TypeAlias { name, type_vars, ty } => QDecl::TypeAlias {
            name: qualify(prefix, name),
            type_vars: type_vars.clone(),
            ty: rewrite_type(ty, prefix, local_names),
        },
        QDecl::TypeSum { name, type_vars, variants } => QDecl::TypeSum {
            name: qualify(prefix, name),
            type_vars: type_vars.clone(),
            variants: variants
                .iter()
                .map(|v| QVariant {
                    label: v.label.clone(),
                    payload: v.payload.as_ref().map(|t| rewrite_type(t, prefix, local_names)),
                })
                .collect(),
        },
        QDecl::Oper(op) => {
            let mut op_bound = bound.clone();
            for (p, _) in &op.params {
                op_bound.insert(p.clone());
            }
            QDecl::Oper(QOperDef {
                qualifier: op.qualifier,
                name: qualify(prefix, &op.name),
                params: op
                    .params
                    .iter()
                    .map(|(p, t)| {
                        (p.clone(), t.as_ref().map(|ty| rewrite_type(ty, prefix, local_names)))
                    })
                    .collect(),
                ret_ty: op.ret_ty.as_ref().map(|ty| rewrite_type(ty, prefix, local_names)),
                body: op
                    .body
                    .as_ref()
                    .map(|e| rewrite_expr(e, prefix, local_names, overrides, &op_bound)),
            })
        }
        QDecl::ValDestruct { is_pure, pattern, expr } => QDecl::ValDestruct {
            is_pure: *is_pure,
            pattern: pattern.clone(),
            expr: rewrite_expr(expr, prefix, local_names, overrides, &bound),
        },
        other => other.clone(),
    }
}

fn rewrite_type(ty: &QType, prefix: Option<&str>, local_names: &HashSet<String>) -> QType {
    match ty {
        QType::Int | QType::Str | QType::Bool | QType::Unit => ty.clone(),
        QType::Set(t) => QType::Set(Box::new(rewrite_type(t, prefix, local_names))),
        QType::List(t) => QType::List(Box::new(rewrite_type(t, prefix, local_names))),
        QType::Map(k, v) => QType::Map(
            Box::new(rewrite_type(k, prefix, local_names)),
            Box::new(rewrite_type(v, prefix, local_names)),
        ),
        QType::Oper(ps, r) => QType::Oper(
            ps.iter().map(|t| rewrite_type(t, prefix, local_names)).collect(),
            Box::new(rewrite_type(r, prefix, local_names)),
        ),
        QType::Tuple(ts) => {
            QType::Tuple(ts.iter().map(|t| rewrite_type(t, prefix, local_names)).collect())
        }
        QType::Record { fields, row_var } => QType::Record {
            fields: fields
                .iter()
                .map(|(f, t)| (f.clone(), rewrite_type(t, prefix, local_names)))
                .collect(),
            row_var: row_var.clone(),
        },
        QType::Named(n) => {
            if local_names.contains(n) {
                QType::Named(qualify(prefix, n))
            } else {
                QType::Named(n.clone())
            }
        }
        QType::App(n, args) => QType::App(
            if local_names.contains(n) { qualify(prefix, n) } else { n.clone() },
            args.iter().map(|t| rewrite_type(t, prefix, local_names)).collect(),
        ),
    }
}

fn rewrite_expr(
    expr: &QExpr,
    prefix: Option<&str>,
    local_names: &HashSet<String>,
    overrides: &HashMap<String, QExpr>,
    bound: &HashSet<String>,
) -> QExpr {
    match expr {
        QExpr::Int(_) | QExpr::Bool(_) | QExpr::Str(_) | QExpr::Unit => expr.clone(),
        QExpr::Ident(name) => {
            if !bound.contains(name) {
                if let Some(ov) = overrides.get(name)
                    && prefix.is_some()
                {
                    // For aliased instances, substitute override directly or refer to prefixed const.
                    return ov.clone();
                }
                if local_names.contains(name) {
                    return QExpr::Ident(qualify(prefix, name));
                }
            }
            QExpr::Ident(name.clone())
        }
        QExpr::Tuple(es) => QExpr::Tuple(
            es.iter().map(|e| rewrite_expr(e, prefix, local_names, overrides, bound)).collect(),
        ),
        QExpr::List(es) => QExpr::List(
            es.iter().map(|e| rewrite_expr(e, prefix, local_names, overrides, bound)).collect(),
        ),
        QExpr::Record(elems) => QExpr::Record(
            elems
                .iter()
                .map(|el| match el {
                    QRecElem::Field(f, v) => QRecElem::Field(
                        f.clone(),
                        rewrite_expr(v, prefix, local_names, overrides, bound),
                    ),
                    QRecElem::Spread(v) => {
                        QRecElem::Spread(rewrite_expr(v, prefix, local_names, overrides, bound))
                    }
                })
                .collect(),
        ),
        QExpr::Pair(a, b) => QExpr::Pair(
            Box::new(rewrite_expr(a, prefix, local_names, overrides, bound)),
            Box::new(rewrite_expr(b, prefix, local_names, overrides, bound)),
        ),
        QExpr::Unary(op, e) => {
            QExpr::Unary(*op, Box::new(rewrite_expr(e, prefix, local_names, overrides, bound)))
        }
        QExpr::Binary(op, a, b) => QExpr::Binary(
            *op,
            Box::new(rewrite_expr(a, prefix, local_names, overrides, bound)),
            Box::new(rewrite_expr(b, prefix, local_names, overrides, bound)),
        ),
        QExpr::AndBlock(es) => QExpr::AndBlock(
            es.iter().map(|e| rewrite_expr(e, prefix, local_names, overrides, bound)).collect(),
        ),
        QExpr::OrBlock(es) => QExpr::OrBlock(
            es.iter().map(|e| rewrite_expr(e, prefix, local_names, overrides, bound)).collect(),
        ),
        QExpr::AllBlock(es) => QExpr::AllBlock(
            es.iter().map(|e| rewrite_expr(e, prefix, local_names, overrides, bound)).collect(),
        ),
        QExpr::AnyBlock(es) => QExpr::AnyBlock(
            es.iter().map(|e| rewrite_expr(e, prefix, local_names, overrides, bound)).collect(),
        ),
        QExpr::Assign { var, value } => QExpr::Assign {
            var: if local_names.contains(var) { qualify(prefix, var) } else { var.clone() },
            value: Box::new(rewrite_expr(value, prefix, local_names, overrides, bound)),
        },
        QExpr::Call { callee, args } => QExpr::Call {
            callee: if !bound.contains(callee) && local_names.contains(callee) {
                qualify(prefix, callee)
            } else {
                callee.clone()
            },
            args: args
                .iter()
                .map(|a| rewrite_expr(a, prefix, local_names, overrides, bound))
                .collect(),
        },
        QExpr::DotCall { recv, method, args } => QExpr::DotCall {
            recv: Box::new(rewrite_expr(recv, prefix, local_names, overrides, bound)),
            method: method.clone(),
            args: args.as_ref().map(|as_| {
                as_.iter().map(|a| rewrite_expr(a, prefix, local_names, overrides, bound)).collect()
            }),
        },
        QExpr::Index { target, index } => QExpr::Index {
            target: Box::new(rewrite_expr(target, prefix, local_names, overrides, bound)),
            index: Box::new(rewrite_expr(index, prefix, local_names, overrides, bound)),
        },
        QExpr::IfElse { cond, then_br, else_br } => QExpr::IfElse {
            cond: Box::new(rewrite_expr(cond, prefix, local_names, overrides, bound)),
            then_br: Box::new(rewrite_expr(then_br, prefix, local_names, overrides, bound)),
            else_br: Box::new(rewrite_expr(else_br, prefix, local_names, overrides, bound)),
        },
        QExpr::Match { scrutinee, arms } => QExpr::Match {
            scrutinee: Box::new(rewrite_expr(scrutinee, prefix, local_names, overrides, bound)),
            arms: arms
                .iter()
                .map(|arm| {
                    let mut arm_bound = bound.clone();
                    if let QMatchPat::Variant { binding: Some(b), .. } = &arm.pattern {
                        arm_bound.insert(b.clone());
                    }
                    QMatchArm {
                        pattern: arm.pattern.clone(),
                        body: rewrite_expr(&arm.body, prefix, local_names, overrides, &arm_bound),
                    }
                })
                .collect(),
        },
        QExpr::Lambda { params, body } => {
            let mut lam_bound = bound.clone();
            for p in params {
                match p {
                    QLambdaParam::Ident(n) => {
                        lam_bound.insert(n.clone());
                    }
                    QLambdaParam::Tuple(ns) => {
                        for n in ns {
                            lam_bound.insert(n.clone());
                        }
                    }
                }
            }
            QExpr::Lambda {
                params: params.clone(),
                body: Box::new(rewrite_expr(body, prefix, local_names, overrides, &lam_bound)),
            }
        }
        QExpr::LetIn { binding, body } => {
            let mut body_bound = bound.clone();
            let new_binding = match binding.as_ref() {
                QDecl::Oper(op) => {
                    body_bound.insert(op.name.clone());
                    let mut op_bound = bound.clone();
                    for (p, _) in &op.params {
                        op_bound.insert(p.clone());
                    }
                    QDecl::Oper(QOperDef {
                        qualifier: op.qualifier,
                        name: op.name.clone(),
                        params: op
                            .params
                            .iter()
                            .map(|(p, t)| {
                                (
                                    p.clone(),
                                    t.as_ref().map(|ty| rewrite_type(ty, prefix, local_names)),
                                )
                            })
                            .collect(),
                        ret_ty: op.ret_ty.as_ref().map(|ty| rewrite_type(ty, prefix, local_names)),
                        body: op
                            .body
                            .as_ref()
                            .map(|e| rewrite_expr(e, prefix, local_names, overrides, &op_bound)),
                    })
                }
                QDecl::ValDestruct { is_pure, pattern, expr } => {
                    match pattern {
                        QDestructPat::Tuple(ns) | QDestructPat::Record(ns) => {
                            for n in ns {
                                body_bound.insert(n.clone());
                            }
                        }
                    }
                    QDecl::ValDestruct {
                        is_pure: *is_pure,
                        pattern: pattern.clone(),
                        expr: rewrite_expr(expr, prefix, local_names, overrides, bound),
                    }
                }
                other => other.clone(),
            };
            QExpr::LetIn {
                binding: Box::new(new_binding),
                body: Box::new(rewrite_expr(body, prefix, local_names, overrides, &body_bound)),
            }
        }
    }
}
