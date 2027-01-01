//! Idiomatic, optimizing Spock code emitter with formatting and type-check validation.

mod apalache;
mod closed_tables;
mod enabled;
mod fixed_function;
mod guard_order;
mod init_fields;
mod model_types;
mod record_scopes;
mod record_variants;
mod recursive_maps;
mod singleton_maps;
mod variant_state;

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use crate::action::{
    FairnessSpec, SpecStructure, SplitTagVar, analyze_tag_set_splitting, collect_unchanged_vars,
    detect_inline_subactions, expr_has_prime, extract_symmetry_types, extract_tag_guard,
    free_idents, is_action_disjunction, is_action_expr, primed_refs, subst_expr, unpack_spec,
};
use crate::ast::*;
use crate::cfg::TlcConfig;
use crate::infer::{
    Diagnostic, Ty, TypeEnv, eval_const_int_str, extract_string_set, flatten_cup,
    is_type_invariant_name, split_conjuncts, split_disjuncts, to_pascal, to_snake,
    try_range_extend_cup, try_range_type,
};

#[derive(Clone, Debug)]
pub struct EmitOptions {
    /// Model name to emit in `model <name> { .. }`.
    pub model_name: Option<String>,
    /// Enable semantics-preserving Spock optimizations (tag-set splitting, TypeOK elision,
    /// guard hoisting, small-set disjunction, emptiness/exists rewrites, etc.).
    pub optimize: bool,
    /// Keep `TypeOK` in `invariants = [...]` even when statically enforced by `State` types.
    pub keep_typeok: bool,
    /// Source filename for header comment.
    pub source_name: Option<String>,
}

impl Default for EmitOptions {
    fn default() -> Self {
        Self { model_name: None, optimize: true, keep_typeok: false, source_name: None }
    }
}

#[derive(Clone, Debug)]
pub struct EmitOutput {
    pub code: String,
    pub formatted: bool,
    pub typecheck_errors: Vec<String>,
    pub diagnostics: Vec<Diagnostic>,
    pub optimizations_applied: Vec<String>,
}

#[derive(Clone, Copy)]
enum SetTest {
    Finite,
    Empty,
    /// (finite, empty) for a single Cartesian factor.
    Factor,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum FoldDirection {
    /// Reduce a set in any order with `op(acc, elem)`.
    Set,
    /// Walk a sequence front to back with `op(acc, elem)`.
    Left,
    /// Walk a sequence back to front with `op(elem, acc)`.
    Right,
}

struct Emitter<'a> {
    model_types: model_types::ModelTypes,
    module: &'a TlaModule,
    cfg: &'a TlcConfig,
    env: &'a TypeEnv,
    opts: &'a EmitOptions,
    defs: HashMap<&'a str, &'a OpDef>,
    print_wrappers: HashSet<String>,
    var_set: HashSet<&'a str>,
    spec: SpecStructure,
    inline_subactions: HashSet<String>,
    split_vars: HashMap<String, SplitTagVar>,
    needs_unsplit_layout: bool,
    /// TLA+ op name -> Spock method/fn name.
    op_names: HashMap<String, String>,
    /// Specialized predicate bodies reached in positive action positions.
    guard_methods: BTreeMap<String, String>,
    /// Expensive constant-level 0-arg pure TLA+ ops hoisted to Spock `const` (evaluated once at
    /// startup instead of re-running `choose r in maps(...)` on every state!).
    const_hoisted_ops: HashMap<String, String>,
    /// TLA+ var name -> Spock State field name.
    var_names: HashMap<String, String>,
    /// Optimizations log for user visibility.
    opts_applied: Vec<String>,
    /// Extra diagnostics collected during emission.
    diagnostics: Vec<Diagnostic>,
    /// Unsupported constructs (e.g. unported INSTANCE refinement properties) that must prevent
    /// false-positive verification.
    unsupported_errors: Vec<String>,
    /// Whether the module uses integer exponentiation `a ^ b` (`InfixOp::Pow`).
    uses_pow: bool,
    /// Whether the module uses bitwise XOR (`a ^^ b` from `Bitwise`).
    uses_bitxor: bool,
    /// Bounded-sequence recursive helpers keyed by rendered element type `T` -> fn name.
    seqs_exact_helpers: BTreeMap<String, String>,
    seqs_upto_helpers: BTreeMap<String, String>,
    /// Sequence-builder helpers `fn _seq_from_N(n: Int, f: fn(Int) -> T) -> Seq<T>` keyed by `T`.
    seq_from_helpers: BTreeMap<String, String>,
    /// Int-keyed map -> sequence helpers `fn _map_seq_N(m, hi) -> Seq<T>` keyed by `T`.
    map_seq_helpers: BTreeMap<String, String>,
    /// `Sequences!SelectSeq(s, pred)` helpers keyed by rendered elem type `T` -> fn name.
    select_seq_helpers: BTreeMap<String, String>,
    /// Undirected-graph strong-connectivity helpers keyed by rendered node type `T` -> fn name.
    graph_conn_helpers: BTreeMap<String, String>,
    /// `Relation!TransitiveClosure(R, S)` helpers keyed by rendered elem type `T` -> fn name.
    tc_helpers: BTreeMap<String, String>,
    /// `SequencesExt!LongestCommonPrefix(S)` helpers keyed by rendered elem type `T` -> fn name.
    lcp_helpers: BTreeMap<String, String>,
    /// `Graphs!IsTreeWithRoot(G, r)` helpers keyed by rendered node type `T` -> fn name.
    tree_root_helpers: BTreeMap<String, String>,
    /// General synthesized pure helper functions (`(name, full_source)`).
    extra_helpers: Vec<(String, String)>,
    /// Synthesized helper methods emitted inside `impl State` (`(name, full_source)`).
    state_extra_helpers: Vec<(String, String)>,
    /// Predicate name to helper name and its ordered state arguments.
    init_state_helpers: HashMap<String, (String, Vec<String>)>,
}

/// Scope context while emitting expressions inside a function/action.
#[derive(Clone)]
struct Scope {
    in_state_method: bool,
    in_init: bool,
    /// Field arguments are distinct from TLA+ parameters that shadow a variable.
    state_var_locals: HashMap<String, String>,
    print_depth: usize,
    in_step_prop: bool,
    /// Local variable renames: TLA+ name -> Spock name.
    locals: HashMap<String, String>,
    /// Outer locals still used by an expression moved inside a new binder.
    reserved_locals: HashSet<String>,
    /// Local variable inferred types (for Option wrapping, enum disambiguation, Seq 1->0 indexing).
    local_tys: HashMap<String, Ty>,
    /// Substitutions for primed variables that were bound via `let x_next = ...;` (topo-sort).
    primed_locals: HashMap<String, String>,
    /// Primed LET aliases must be re-evaluated against the successor of ENABLED.
    successor_aliases: HashMap<String, Expr>,
    /// Temporally-quantified variables (`exists_var` / `forall_var`) in scope:
    /// TLA+ name -> Spock local name. Inside step predicates (`in_step_prop`), `x'` -> `after(sp)`.
    temporal_vars: HashMap<String, String>,
    /// A necessary condition on every state of the suffix being checked.
    /// Used only for future temporal state predicates, never binder domains.
    suffix_guard: Option<String>,
    /// Current `@` replacement inside `EXCEPT`.
    at_expr: Option<String>,
    /// Type of `@` inside `EXCEPT` (so `@[2]` on a Tuple emits `.1`!).
    at_ty: Option<Ty>,
    /// Variable bound via `require let Variant { f1, f2 } = m;` -> map `m` -> (field -> local).
    destructured_fields: HashMap<String, HashMap<String, String>>,
}

// A wrapper can pass an unevaluated argument through other operators
// before Print demands it. Track those calls back to their actual arguments.
fn print_wrappers(module: &TlaModule, env: &TypeEnv) -> HashSet<String> {
    let mut callers = HashMap::<String, Vec<&str>>::new();
    for def in module.defs.iter().filter(|d| !d.params.is_empty()) {
        let mut names = HashSet::new();
        free_idents(&def.body, &mut names);
        for name in names {
            callers.entry(name).or_default().push(&def.name);
        }
    }
    for (name, target) in &env.cfg_overrides {
        callers.entry(target.clone()).or_default().push(name);
    }
    let mut work: Vec<_> = ["Print", "PrintT"]
        .into_iter()
        .filter(|n| !module.defs.iter().any(|d| d.name == *n))
        .collect();
    let mut wrappers = HashSet::new();
    while let Some(name) = work.pop() {
        if let Some(parents) = callers.remove(name) {
            for parent in parents {
                if wrappers.insert(parent.to_owned()) {
                    work.push(parent);
                }
            }
        }
    }
    wrappers
}

impl Scope {
    fn on_suffix(&self, condition: String) -> Self {
        let mut inner = self.clone();
        inner.suffix_guard = Some(match &self.suffix_guard {
            Some(outer) if outer != &condition => format!("({outer}) && ({condition})"),
            _ => condition,
        });
        inner
    }

    fn guard_predicate(&self, body: String) -> String {
        match &self.suffix_guard {
            Some(g) => format!("({g}) && ({body})"),
            None => body,
        }
    }

    fn new(in_state_method: bool) -> Self {
        Self {
            in_state_method,
            in_init: false,
            state_var_locals: HashMap::new(),
            print_depth: 0,
            in_step_prop: false,
            locals: HashMap::new(),
            reserved_locals: HashSet::new(),
            local_tys: HashMap::new(),
            primed_locals: HashMap::new(),
            successor_aliases: HashMap::new(),
            temporal_vars: HashMap::new(),
            suffix_guard: None,
            at_expr: None,
            at_ty: None,
            destructured_fields: HashMap::new(),
        }
    }
}

pub fn emit_spock(
    module: &TlaModule,
    cfg: &TlcConfig,
    env: &TypeEnv,
    opts: &EmitOptions,
) -> EmitOutput {
    emit_layout(module, cfg, env, opts, Some(module))
}

// Keep the original branch structure available if the chosen layout
// alone leaves incompatible helpers and inference needs a complete slice.
pub(super) fn emit_configured(
    module: &TlaModule,
    cfg: &TlcConfig,
    opts: &EmitOptions,
) -> EmitOutput {
    let selected = crate::configured_records::specialize(module, cfg);
    let env = crate::infer::infer_module(&selected, cfg);
    let output = emit_layout(&selected, cfg, &env, opts, Some(module));
    if output.typecheck_errors.is_empty()
        && !output.diagnostics.is_empty()
        && let Some(clean) = record_scopes::assumption_records(module, cfg, opts)
    {
        return clean;
    }
    if !output.typecheck_errors.is_empty()
        && let Some(fixed) = crate::configured_records::comparisons(&selected, cfg)
    {
        let env = crate::infer::infer_module(&fixed, cfg);
        let retry = emit_layout(&fixed, cfg, &env, opts, None);
        if retry.typecheck_errors.is_empty() && retry.diagnostics.is_empty() {
            return retry;
        }
    }
    if !output.typecheck_errors.is_empty()
        && let Some(indexed) = indexed_set_rows(&selected)
    {
        let env = crate::infer::infer_module(&indexed, cfg);
        let retry = emit_layout(&indexed, cfg, &env, opts, None);
        if retry.typecheck_errors.is_empty() && retry.diagnostics.is_empty() {
            return retry;
        }
    }
    if !output.typecheck_errors.is_empty() {
        for specialize in
            [apalache::specialize, closed_tables::specialize, singleton_maps::specialize]
        {
            let Some(tables) = specialize(&selected, cfg) else { continue };
            let env = crate::infer::infer_module(&tables, cfg);
            let retry = emit_layout(&tables, cfg, &env, opts, None);
            if retry.typecheck_errors.is_empty() && retry.diagnostics.is_empty() {
                return retry;
            }
        }
        if let Some(rows) = variant_state::specialize(&selected, cfg) {
            let env = crate::infer::infer_with_string_enums(&rows, cfg, false);
            let retry = emit_layout(&rows, cfg, &env, opts, None);
            if retry.typecheck_errors.is_empty() && retry.diagnostics.is_empty() {
                return retry;
            }
        }
        if let Some(retry) = record_scopes::retry(&selected, cfg, opts) {
            return retry;
        }
    }
    if !output.typecheck_errors.is_empty()
        && let Some(retry) = record_variants::retry(&selected, cfg, opts)
    {
        return retry;
    }
    output
}

/// An unused TypeOK can supply the only usable layout for one variable
/// and contradict the assignments to another. Change inference seeds only,
/// keeping every definition, predicate and configured obligation in place.
/// Only replace the original diagnostics with a clean, typechecked model.
fn retry_unchecked_hints(
    module: &TlaModule,
    cfg: &TlcConfig,
    opts: &EmitOptions,
    hints: usize,
    errors: usize,
) -> Option<EmitOutput> {
    let emit = |ignored: &BTreeSet<usize>| {
        let env = crate::infer::infer_without_hints(module, cfg, ignored);
        emit_layout(module, cfg, &env, opts, None)
    };
    let improve = |mut ignored: BTreeSet<usize>, mut best: usize| {
        for hint in 0..hints {
            let mut candidate = ignored.clone();
            if !candidate.remove(&hint) {
                candidate.insert(hint);
            }
            let result = emit(&candidate);
            if result.typecheck_errors.is_empty() && result.diagnostics.is_empty() {
                return Some(result);
            }
            if result.typecheck_errors.len() < best {
                (ignored, best) = (candidate, result.typecheck_errors.len());
            }
        }
        None
    };
    if let Some(result) = improve(BTreeSet::new(), errors) {
        return Some(result);
    }
    // Two wrong hints can agree with each other. Start without either
    // and restore only hints that reduce the number of type errors.
    if hints == 1 {
        return None;
    }
    let ignored = (0..hints).collect();
    let none = emit(&ignored);
    if none.typecheck_errors.is_empty() && none.diagnostics.is_empty() {
        return Some(none);
    }
    improve(ignored, none.typecheck_errors.len())
}

/// Use the same left-biased union for executable expressions and configured
/// constants. Keep each operand outside the comprehension so it runs once.
pub(crate) fn render_function_override(l: &str, r: &str, args: &str, key: &str) -> String {
    format!(
        "{{ let {args} = ({l}, {r}); \
         {{ {key} -> if {args}.0.contains_key({key}) {{ {args}.0[{key}] }} \
         else {{ {args}.1[{key}] }} for {key} in {args}.0.keys() | {args}.1.keys() }} }}"
    )
}

// A tuple of sets in a comprehension can represent an adjacency map.
// Dynamic indexing requires a homogeneous map, while ordinary tuples have
// statically numbered fields. Retry with the equivalent TLA+ function
// 1 :> a @@ 2 :> b ... on distinct keys. Keep every binding and filter.
fn indexed_set_rows(module: &TlaModule) -> Option<TlaModule> {
    let mut result = None;
    for (index, def) in module.defs.iter().enumerate() {
        let ExprKind::SetFilter { bound, .. } = &def.body.kind else { continue };
        let ExprKind::SetMap { expr, bounds } = &bound.domain.kind else { continue };
        let ExprKind::TupleLit(items) = &expr.kind else { continue };
        let is_set = |e: &Expr| match &e.kind {
            ExprKind::SetLit(_) => true,
            ExprKind::Ident(n) => bounds.iter().any(|b| {
                b.pats.iter().any(|pat| matches!(pat,BoundPat::Ident(k) if k == n))
                    && match &b.domain.kind {
                        ExprKind::Prefix(PrefixOp::Powerset, _) => true,
                        ExprKind::SetLit(rows) => {
                            rows.iter().all(|x| matches!(x.kind, ExprKind::SetLit(_)))
                        }
                        _ => false,
                    }
            }),
            _ => false,
        };
        if !(2..=32).contains(&items.len()) || !items.iter().all(is_set) {
            continue;
        }
        let span = expr.span;
        let entries = items.iter().enumerate().map(|(i, v)| {
            let key = Expr::new(ExprKind::Int((i + 1) as i64), span);
            Expr::new(ExprKind::Infix(InfixOp::MapTo, Box::new(key), Box::new(v.clone())), span)
        });
        let row = entries.reduce(|a, b| {
            Expr::new(ExprKind::Infix(InfixOp::FuncOverride, Box::new(a), Box::new(b)), span)
        })?;
        let body = &mut result.get_or_insert_with(|| module.clone()).defs[index].body;
        let ExprKind::SetFilter { bound, .. } = &mut body.kind else { unreachable!() };
        let ExprKind::SetMap { expr, .. } = &mut bound.domain.kind else { unreachable!() };
        **expr = row;
    }
    result
}

fn emit_layout(
    module: &TlaModule,
    cfg: &TlcConfig,
    env: &TypeEnv,
    opts: &EmitOptions,
    original: Option<&TlaModule>,
) -> EmitOutput {
    use crate::cfg::{AssignKind, CfgVal};
    // A conflicting source assignment cannot be resolved by picking a
    // different emitted identifier. Do not return an executable model.
    let mut bindings = HashMap::new();
    for a in cfg.constants.iter().filter(|a| a.module.is_none()) {
        if let Some(previous) = bindings.insert(&a.name, &a.kind)
            && previous != &a.kind
            && (matches!(previous, AssignKind::Value(CfgVal::ModelValue(_)))
                || matches!(a.kind, AssignKind::Value(CfgVal::ModelValue(_))))
        {
            let reason =
                format!("ambiguous model value for {}: conflicting .cfg assignments", a.name);
            return EmitOutput {
                code: String::new(),
                formatted: false,
                typecheck_errors: vec![reason],
                diagnostics: env.diagnostics.clone(),
                optimizations_applied: vec![],
            };
        }
    }
    // Option has only one None. Even sentinels introduced in separate domains
    // can meet later through state equality or assignment. Until we preserve
    // their identities, refuse before producing a runnable, lossy model.
    if env.sentinels.len() > 1 {
        let mut used = HashSet::new();
        for def in &module.defs {
            free_idents(&def.body, &mut used);
        }
        for assumption in &module.assumes {
            free_idents(&assumption.expr, &mut used);
        }
        used.extend(env.cfg_overrides.values().cloned());
        let mut names: Vec<_> =
            used.into_iter().filter(|n| env.sentinels.contains_key(n)).collect();
        if names.len() > 1 {
            names.sort();
            return EmitOutput {
                code: String::new(),
                formatted: false,
                typecheck_errors: vec![format!(
                    "cannot distinguish multiple sentinels ({}) as Option::None",
                    names.join(", ")
                )],
                diagnostics: env.diagnostics.clone(),
                optimizations_applied: vec![],
            };
        }
    }

    let defs: HashMap<&str, &OpDef> = module.defs.iter().map(|d| (d.name.as_str(), d)).collect();
    let var_set: HashSet<&str> = module.variables.iter().map(String::as_str).collect();
    let spec = unpack_spec(module, cfg);
    let inline_subactions = detect_inline_subactions(module, env, &spec);
    let split_vars = analyze_tag_set_splitting(module, env, opts.optimize);

    let mut op_names = HashMap::new();
    let mut used_names: HashSet<String> = HashSet::new();
    // Reserve `init` and `next` first. When `init_op` is also listed in `.cfg` `INVARIANTS`,
    // keep `"init"` reserved for `action init() -> State` so the state invariant function gets
    // its own distinct method name (e.g. `inv`, or `init_fn` if the op itself is named `Init`).
    if let Some(i) = &spec.init_op {
        used_names.insert("init".into());
        if !cfg.invariants.contains(i) {
            op_names.insert(i.clone(), "init".into());
        }
    }
    if let Some(n) = &spec.next_op {
        op_names.insert(n.clone(), "next".into());
        used_names.insert("next".into());
    }
    for d in &module.defs {
        if op_names.contains_key(&d.name) {
            continue;
        }
        let base = to_snake(&d.name);
        let mut sname = base.clone();
        if used_names.contains(&sname) {
            let suffix =
                if env.ops.get(&d.name).is_some_and(|s| s.is_action) { "act" } else { "fn" };
            sname = format!("{base}_{suffix}");
            let mut n = 2;
            while used_names.contains(&sname) {
                sname = format!("{base}_{n}");
                n += 1;
            }
        }
        used_names.insert(sname.clone());
        op_names.insert(d.name.clone(), sname);
    }

    let mut var_names = HashMap::new();
    for v in &module.variables {
        var_names.insert(v.clone(), to_snake(v));
    }

    let mut opts_applied = Vec::new();
    if !split_vars.is_empty() {
        for sv in split_vars.values() {
            opts_applied.push(format!(
                "tag-set splitting: split `{}` into {} per-tag sets",
                sv.tla_var,
                sv.tags.len()
            ));
        }
    }
    if !env.enums.is_empty() {
        opts_applied.push(format!(
            "string-set enums: synthesized {} compact unit enum(s)",
            env.enums.len()
        ));
        let labels: BTreeMap<_, _> = env.enums.values().map(|e| (&e.name, &e.variants)).collect();
        let json = serde_json::to_string(&labels)
            .expect("enum labels contain only strings")
            .replace('\u{0085}', "\\u0085")
            .replace('\u{2028}', "\\u2028")
            .replace('\u{2029}', "\\u2029");
        opts_applied.push(format!("string-set labels: {json}"));
    }
    // Trace readers validate the string-set header against unit enums.
    // Synthetic atoms use a distinct header even if their names coincide.
    if !env.str_atom_members.is_empty() {
        let mut labels: BTreeMap<&str, Vec<(&str, &str)>> = BTreeMap::new();
        for (literal, (name, constant)) in &env.str_atom_members {
            if let Some(atom) = env
                .consts
                .values()
                .find(|c| c.spock_name == *constant)
                .and_then(|c| c.model_value.as_deref())
            {
                labels.entry(name).or_default().push((literal, atom));
            }
        }
        for pairs in labels.values_mut() {
            pairs.sort_unstable();
        }
        let json = serde_json::to_string(&labels)
            .expect("atom labels contain only strings")
            .replace('\u{0085}', "\\u0085")
            .replace('\u{2028}', "\\u2028")
            .replace('\u{2029}', "\\u2029");
        opts_applied.push(format!("string-atom labels: {json}"));
    }
    // Sum injections are transparent in TLA+. A tagged record, on the
    // other hand, needs its original discriminant *and* field spellings
    // back. Preserve that distinction even for nullary constructors.
    if !env.sums.is_empty() || !env.tagged_enums.is_empty() {
        let mut labels = Vec::new();
        for sum in env.sums.values() {
            for (ctor, _) in &sum.variants {
                labels.push((&sum.name, ctor, None));
            }
        }
        for tagged in env.tagged_enums.values() {
            for v in &tagged.variants {
                let fields: Vec<_> = v.fields.iter().map(|(name, _)| name).collect();
                let tag = if env.model_value_tags {
                    serde_json::json!({"atom": &v.tla_tag})
                } else {
                    serde_json::json!(&v.tla_tag)
                };
                let record = (&tagged.tag_field, tag, fields);
                labels.push((&tagged.name, &v.ctor_name, Some(record)));
            }
        }
        let json = serde_json::to_string(&labels)
            .expect("variant labels contain only strings")
            .replace('\u{0085}', "\\u0085")
            .replace('\u{2028}', "\\u2028")
            .replace('\u{2029}', "\\u2029");
        opts_applied.push(format!("variant labels: {json}"));
    }
    if !env.sentinels.is_empty() {
        opts_applied.push("sentinel collapse: lowered None sentinel to Option<T>".into());
        // Only a single sentinel can be inverted unambiguously when reading a
        // counterexample. Keep the optimization log limited to plain identifiers.
        if env.sentinels.len() == 1
            && let Some(name) = env.sentinels.keys().next()
            && !name.is_empty()
            && name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
        {
            opts_applied.push(format!("sentinel name: {name}"));
        }
    }

    let mut em = Emitter {
        model_types: model_types::ModelTypes::default(),
        module,
        cfg,
        env,
        opts,
        print_wrappers: print_wrappers(module, env),
        defs,
        var_set,
        spec,
        inline_subactions,
        split_vars,
        needs_unsplit_layout: false,
        op_names,
        guard_methods: BTreeMap::new(),
        const_hoisted_ops: HashMap::new(),
        var_names,
        opts_applied,
        diagnostics: env.diagnostics.clone(),
        unsupported_errors: Vec::new(),
        uses_pow: false,
        uses_bitxor: false,
        seqs_exact_helpers: BTreeMap::new(),
        seqs_upto_helpers: BTreeMap::new(),
        seq_from_helpers: BTreeMap::new(),
        map_seq_helpers: BTreeMap::new(),
        select_seq_helpers: BTreeMap::new(),
        graph_conn_helpers: BTreeMap::new(),
        tc_helpers: BTreeMap::new(),
        lcp_helpers: BTreeMap::new(),
        tree_root_helpers: BTreeMap::new(),
        extra_helpers: Vec::new(),
        state_extra_helpers: Vec::new(),
        init_state_helpers: HashMap::new(),
    };

    let raw = em.render_file();
    // A split bucket layout only implements typed singleton insertions.
    // A whole-set replacement, removal or other unsupported update must
    // still take effect. Re-emit once with the ordinary message set.
    if em.needs_unsplit_layout {
        let plain = EmitOptions { optimize: false, ..opts.clone() };
        return emit_layout(module, cfg, env, &plain, original);
    }

    // Format with `spock_syntax::format`!
    let (code, formatted) = match spock_syntax::format(&raw) {
        Ok(pretty) => (pretty, true),
        Err(_) => (raw, false),
    };

    // Self-check with `spock_types::load_all`!
    let mut typecheck_errors = match spock_types::load_all("migrated.spock", &code, None) {
        Ok(_) => vec![],
        Err(errs) => errs.into_iter().map(|d| d.message).collect(),
    };
    if !typecheck_errors.is_empty()
        && em.unsupported_errors.is_empty()
        && let Some(sequences) = env.integer_sequence_layout()
    {
        let retry = emit_layout(module, cfg, &sequences, opts, None);
        if retry.typecheck_errors.is_empty() {
            return retry;
        }
    }
    // Unconfigured TypeOK constraints can suggest Seq<Nat> for a helper
    // while the actual sequence stored by its callers is Seq<Int>. Container
    // types are invariant. Try widening the signatures, leaving state types
    // and configured membership predicates untouched.
    if original.is_some()
        && !typecheck_errors.is_empty()
        && em.unsupported_errors.is_empty()
        && env
            .ops
            .values()
            .any(|op| op.params.iter().any(|(_, ty)| matches!(ty, Ty::Seq(t) if **t == Ty::Nat)))
    {
        let mut wide = env.clone();
        for op in wide.ops.values_mut() {
            for (_, ty) in &mut op.params {
                if matches!(ty, Ty::Seq(t) if **t == Ty::Nat) {
                    *ty = Ty::Seq(Box::new(Ty::Int));
                }
            }
        }
        let retry = emit_layout(module, cfg, &wide, opts, None);
        if retry.typecheck_errors.is_empty() && retry.diagnostics.is_empty() {
            return retry;
        }
    }
    // String enums are a storage optimization. A shared operator or record field
    // can mix several such domains and arbitrary strings. Re-infer the whole module
    // with TLA+ strings so types, constants and membership checks agree.
    // A field can also mix a string literal with a model value, even if
    // no string domain was large enough to become an enum. A copied tag
    // can require a structural record with a string field. Retry only once.
    let mixed_fields = !env.structs.is_empty()
        && (!env.tagged_enums.is_empty()
            || !env.atom_types.is_empty()
            || env.vars.values().any(|ty| matches!(ty, Ty::Str | Ty::Struct(_))));
    let mixed_state = !env.atom_types.is_empty()
        && env.vars.values().any(|ty| {
            matches!(ty, Ty::Str | Ty::Atom(_) | Ty::Tuple(_))
                || matches!(ty, Ty::Map(_, v) if matches!(&**v, Ty::Str | Ty::Int | Ty::Atom(_)))
        });
    if !typecheck_errors.is_empty()
        && em.unsupported_errors.is_empty()
        && (!env.enums.is_empty() || (original.is_some() && (mixed_fields || mixed_state)))
    {
        let mut plain = crate::infer::infer_with_string_enums(module, cfg, false);
        plain.coalesce_record_storage();
        if plain.enums.is_empty() {
            let retry = emit_layout(module, cfg, &plain, opts, None);
            if retry.typecheck_errors.is_empty() {
                return retry;
            }
        }
    }
    if original.is_some()
        && !typecheck_errors.is_empty()
        && em.unsupported_errors.is_empty()
        && let Some(specialized) = recursive_maps::specialize(module, env)
    {
        let env = crate::infer::infer_module(&specialized, cfg);
        let retry = emit_layout(&specialized, cfg, &env, opts, None);
        if retry.typecheck_errors.is_empty() && retry.diagnostics.is_empty() {
            return retry;
        }
    }
    if original.is_some()
        && !typecheck_errors.is_empty()
        && em.unsupported_errors.is_empty()
        && let Some(specialized) = recursive_maps::state_calls(module, env)
    {
        let env = crate::infer::infer_module(&specialized, cfg);
        let retry = emit_layout(&specialized, cfg, &env, opts, None);
        if retry.typecheck_errors.is_empty() && retry.diagnostics.is_empty() {
            return retry;
        }
    }
    // An overridden definition may itself enumerate an infinite domain.
    // Check its selected implementation with only the reachable callers.
    if original.is_some()
        && (!typecheck_errors.is_empty() || !em.unsupported_errors.is_empty())
        && let Some(used) = em.selected_helpers()
    {
        let env = crate::infer::infer_with_string_enums(&used, cfg, false);
        let retry = emit_layout(&used, cfg, &env, opts, None);
        if retry.typecheck_errors.is_empty() && retry.diagnostics.is_empty() {
            return retry;
        }
    }
    // A helper outside the configured specification can impose a type
    // on a state variable that conflicts with its actual use. Retry the
    // same reachable operators without those unused definitions. Keep
    // overrides, instance resolution and symmetry out of this fallback.
    if original.is_some()
        && !typecheck_errors.is_empty()
        && em.unsupported_errors.is_empty()
        && cfg.constants.is_empty()
        && cfg.symmetry.is_none()
        && cfg.alias.is_none()
        && module.instances.is_empty()
        && let Some(spec) = &cfg.specification
    {
        let mut live = em.compute_reachable_ops(&HashSet::new());
        live.insert(spec.clone());
        live.extend(cfg.properties.iter().cloned());
        let mut pending: Vec<_> = live.iter().cloned().collect();
        while let Some(name) = pending.pop() {
            if let Some(def) = em.defs.get(name.as_str()) {
                let mut refs = HashSet::new();
                free_idents(&def.body, &mut refs);
                pending.extend(refs.into_iter().filter(|n| live.insert(n.clone())));
            }
        }
        if module.defs.iter().any(|d| !live.contains(&d.name)) {
            let mut used = module.clone();
            used.defs.retain(|d| live.contains(&d.name));
            let env = crate::infer::infer_with_string_enums(&used, cfg, false);
            let retry = emit_layout(&used, cfg, &env, opts, None);
            if retry.typecheck_errors.is_empty() && retry.diagnostics.is_empty() {
                return retry;
            }
        }
    }
    // Keep the original diagnostics unless the configured slice checks
    // without any warnings. Unsupported syntax is never a layout failure.
    if let Some(original) = original
        && !typecheck_errors.is_empty()
        && em.unsupported_errors.is_empty()
        && let Some(selected) = crate::configured_records::slice(original, cfg)
    {
        let slice = selected.module;
        // A pinned collection layout keeps the original atom domains and
        // symmetry. A shared record carrier would permute fixed sentinels,
        // so that fallback must explore the full state space.
        let mut layout = cfg.clone();
        let env = if selected.collection_layout {
            crate::infer::infer_with_string_enums(&slice, cfg, false)
        } else {
            layout.symmetry = None;
            crate::infer::infer_specialized(&slice, &layout)
        };
        let mut retry = emit_layout(&slice, &layout, &env, opts, None);
        if retry.typecheck_errors.is_empty() && retry.diagnostics.is_empty() {
            if let Some(sym) = &cfg.symmetry
                && layout.symmetry.is_none()
            {
                retry.diagnostics.push(Diagnostic {
                    message: format!("SYMMETRY {sym} disabled: shared model-value type includes fixed atoms, exploring unreduced states"),
                    span: None,
                });
            }
            return retry;
        }
    }
    // Append can contribute different record layouts to a sequence. A
    // nested EXCEPT can do the same to a field inside a map of records.
    // Limit the latter retry to modules without model-value domains, so
    // joining fields cannot merge unrelated atoms.
    if original.is_some()
        && !typecheck_errors.is_empty()
        && em.unsupported_errors.is_empty()
        && cfg.symmetry.is_none()
        && env.structs.len() > 1
        && env.vars.values().any(|t| {
            matches!(t, Ty::Seq(_))
                || matches!(t, Ty::Map(_, v) if env.atom_types.is_empty() && matches!(**v, Ty::Struct(_)))
        })
    {
        let records = crate::infer::infer_specialized(module, cfg);
        let has_record_history = records.vars.values().any(|ty| {
            let Ty::Seq(inner) = ty else { return false };
            let event = match inner.as_ref() {
                Ty::Seq(item) => item.as_ref(),
                other => other,
            };
            matches!(event, Ty::Sum(n) if records.record_sum(n).is_some())
        });
        let joined_map_field = env.atom_types.is_empty() && records.vars.values().any(|ty| {
            let Ty::Map(_, value) = ty else { return false };
            let Ty::Struct(name) = &**value else { return false };
            records.structs.get(name).is_some_and(|sd| {
                sd.fields.iter().any(|(_, ty)| matches!(ty, Ty::Sum(n) if records.record_sum(n).is_some()))
            })
        });
        if has_record_history || joined_map_field {
            let retry = emit_layout(module, cfg, &records, opts, None);
            if retry.typecheck_errors.is_empty() && retry.diagnostics.is_empty() {
                return retry;
            }
        }
    }
    if original.is_some()
        && !typecheck_errors.is_empty()
        && em.unsupported_errors.is_empty()
        && env.unchecked_hints > 0
        && let Some(retry) =
            retry_unchecked_hints(module, cfg, opts, env.unchecked_hints, typecheck_errors.len())
    {
        return retry;
    }
    typecheck_errors.extend(em.unsupported_errors);

    EmitOutput {
        code,
        formatted,
        typecheck_errors,
        diagnostics: em.diagnostics,
        optimizations_applied: em.opts_applied,
    }
}

impl<'a> Emitter<'a> {
    fn render_file(&mut self) -> String {
        let mut out = String::new();
        let src_label = self.opts.source_name.as_deref().unwrap_or(&self.module.name);
        out.push_str(&format!("// Migrated from {src_label} by `spock migrate`.\n\n"));

        // 1. Atom types (`type RM;`).
        for at in self.env.atom_types.values() {
            out.push_str(&format!("type {};\n\n", at.spock_name));
        }

        // 2. Constants (`const N: Int;`), skipping unreferenced bare model-value constants
        // like `Other = other` in GermanControl.cfg.
        let used_consts = self.collect_referenced_consts();
        self.model_types = model_types::ModelTypes::collect(self, &used_consts);
        for ci in self.env.consts.values() {
            if self.is_unused_bare_mv_const(ci, &used_consts) {
                continue;
            }
            out.push_str(&format!("const {}: {};\n\n", ci.spock_name, ci.ty.render()));
        }

        // 3. Type aliases (`type Node = 0..N;`).
        for (name, ty) in &self.env.aliases {
            out.push_str(&format!("type {name} = {};\n\n", ty.render()));
        }

        // 4. Unit enums (`type Color = | White | Black`).
        for ed in self.env.enums.values() {
            let variants: Vec<String> = ed.variants.iter().map(|(_, v)| format!("| {v}")).collect();
            out.push_str(&format!("type {} = {}\n\n", ed.name, variants.join(" ")));
        }
        // A merged string-set enum keeps one declaration, while a tuple override
        // can still name the constant (`Set<KeyEntries>`). Alias that name to
        // the element type already given to the constant.
        for (name, target) in self.missing_const_element_aliases() {
            out.push_str(&format!("type {name} = {target};\n\n"));
        }

        // 5. Tagged enums (skip those completely replaced by tag-set splitting UNLESS still
        //    referenced by any emitted operator signature, struct field, or non-split state var!).
        let split_enum_names: HashSet<&str> =
            self.split_vars.values().map(|sv| sv.enum_name.as_str()).collect();
        fn ty_uses_tagged(ty: &Ty, name: &str) -> bool {
            match ty {
                Ty::TaggedEnum(n) => n == name,
                Ty::Set(a) | Ty::Seq(a) | Ty::Option(a) => ty_uses_tagged(a, name),
                Ty::Map(k, v) => ty_uses_tagged(k, name) || ty_uses_tagged(v, name),
                Ty::Tuple(ts) => ts.iter().any(|t| ty_uses_tagged(t, name)),
                _ => false,
            }
        }
        for te in self.env.tagged_enums.values() {
            if split_enum_names.contains(te.name.as_str()) {
                let still_used = self.env.ops.iter().any(|(oname, sig)| {
                    self.op_names.contains_key(oname)
                        && (sig.params.iter().any(|(_, t)| ty_uses_tagged(t, &te.name))
                            || ty_uses_tagged(&sig.ret, &te.name))
                }) || self
                    .env
                    .structs
                    .values()
                    .any(|sd| sd.fields.iter().any(|(_, t)| ty_uses_tagged(t, &te.name)))
                    || self.env.vars.iter().any(|(vn, t)| {
                        !self.split_vars.contains_key(vn) && ty_uses_tagged(t, &te.name)
                    });
                if !still_used {
                    continue;
                }
            }
            let variants: Vec<String> = te
                .variants
                .iter()
                .map(|v| {
                    if v.fields.is_empty() {
                        format!("| {}", v.ctor_name)
                    } else {
                        let fs: Vec<String> = v
                            .fields
                            .iter()
                            .map(|(fnm, ft)| format!("{}: {}", to_snake(fnm), ft.render()))
                            .collect();
                        format!("| {} {{ {} }}", v.ctor_name, fs.join(", "))
                    }
                })
                .collect();
            out.push_str(&format!("type {} = {}\n\n", te.name, variants.join(" ")));
        }

        // 5b. Disjoint sum enums (`MReq \cup Val`, `Floor \cup Elevator`).
        // A variant's payload struct may have been absorbed into a tagged enum
        // by the clash pass (e.g. RaftBinding's `DataMsgVal`). Such a variant
        // has no payload type to name, so drop it; a sum with no live variant
        // has no members and is dropped too.
        for sd in self.env.sums.values() {
            let variants: Vec<String> = sd
                .variants
                .iter()
                .filter(|(_, ty)| match ty {
                    Ty::Struct(sn) => self.env.structs.contains_key(sn),
                    _ => true,
                })
                .map(|(ctor, ty)| format!("| {ctor} {{ val: {} }}", ty.render()))
                .collect();
            if variants.is_empty() {
                continue;
            }
            out.push_str(&format!("type {} = {}\n\n", sd.name, variants.join(" ")));
        }

        // 6. Structs from plain record sets AND split tag-set buckets.
        for sd in self.env.structs.values() {
            let fs: Vec<String> = sd
                .fields
                .iter()
                .map(|(fnm, ft)| format!("    {}: {},", to_snake(fnm), ft.render()))
                .collect();
            out.push_str(&format!("struct {} {{\n{}\n}}\n\n", sd.name, fs.join("\n")));
        }
        for sv in self.split_vars.values() {
            for b in sv.tags.values() {
                if let Some(sname) = &b.struct_name {
                    let fs: Vec<String> = b
                        .fields
                        .iter()
                        .map(|(fnm, ft)| format!("    {}: {},", to_snake(fnm), ft.render()))
                        .collect();
                    out.push_str(&format!("struct {sname} {{\n{}\n}}\n\n", fs.join("\n")));
                }
            }
        }

        // 7. Pure top-level helper functions & ASSUME predicates.
        let mut assumption_fns = Vec::new();
        let mut emitted_pure_fns: HashSet<String> = HashSet::new();
        for (idx, a) in self.module.assumes.iter().enumerate() {
            // Skip TLAPS theorem-reference assumptions like `ASSUME QuorumNonEmpty!:`.
            if matches!(a.expr.kind, ExprKind::ModuleRef { .. }) {
                continue;
            }
            if let Some(ref aname) = a.name {
                emitted_pure_fns.insert(aname.clone());
            }
            let fname = a
                .name
                .as_deref()
                .map(to_snake)
                .unwrap_or_else(|| format!("assumption_{}", idx + 1));
            let scope = Scope::new(false);
            let body = self.emit_expr(&a.expr, &scope, Some(&Ty::Bool));
            out.push_str(&format!("fn {fname}() -> Bool {{\n    {body}\n}}\n\n"));
            assumption_fns.push(fname);
        }

        // Pure helper operators (don't use state, not actions, not temporal, not types/MC wrappers/vars/Spec).
        let skip_ops = self.compute_skipped_ops();
        // Hoist expensive constant-level 0-arg pure ops (e.g. `CHOOSE r \in [Node -> Node] : ...`
        // or top-level recursive function builders like `nat2node`) to `const` so they evaluate
        // once at startup rather than on every state transition (skipped under `SYMMETRY` so we
        // never trip RFD0007's symmetry-constant check!).
        if self.cfg.symmetry.is_none() {
            let mut used_consts: HashSet<String> =
                self.env.consts.values().map(|c| c.spock_name.clone()).collect();
            fn is_expensive_const_expr(e: &Expr) -> bool {
                match &e.kind {
                    ExprKind::Choose { domain: Some(d), .. } => {
                        matches!(
                            d.kind,
                            ExprKind::FuncSet { .. } | ExprKind::Prefix(PrefixOp::Powerset, _)
                        )
                    }
                    ExprKind::FuncLit { body, .. } => matches!(
                        &body.kind,
                        ExprKind::Apply { callee, .. }
                            if matches!(&callee.kind, ExprKind::Ident(n) if n.ends_with("_rec"))
                    ),
                    _ => false,
                }
            }
            for def in &self.module.defs {
                if !def.params.is_empty()
                    || def.is_recursive
                    || skip_ops.contains(&def.name)
                    || self.env.polymorphic_ops.contains(&def.name)
                    || self.env.cfg_overrides.values().any(|v| v == &def.name)
                {
                    continue;
                }
                if let Some(sig) = self.env.ops.get(&def.name)
                    && !sig.uses_state
                    && !sig.is_action
                    && !sig.is_temporal
                    && !sig.is_step_prop
                    && !has_unknown(&sig.ret)
                    && is_expensive_const_expr(&def.body)
                {
                    let base = to_snake(&def.name).to_ascii_uppercase();
                    let mut cname = base.clone();
                    let mut idx = 2;
                    while !used_consts.insert(cname.clone()) {
                        cname = format!("{base}_{idx}");
                        idx += 1;
                    }
                    self.const_hoisted_ops.insert(def.name.clone(), cname);
                }
            }
        }
        for def in &self.module.defs {
            if skip_ops.contains(&def.name)
                || self.env.polymorphic_ops.contains(&def.name)
                || !emitted_pure_fns.insert(def.name.clone())
            {
                continue;
            }
            // Skip polymorphic `Print(_, res)` wrapper ops AND unbounded `RecordSet([(_, Seq(_))])`
            // set-type constructors like `ArrayOfAnyLength(T) == [elems : Seq(T)]` (inlined at `\in` sites).
            if !def.params.is_empty()
                && (matches!(&def.body.kind, ExprKind::Apply { callee, args }
                    if args.len() == 2 && matches!(&callee.kind, ExprKind::Ident(n) if n == "Print"))
                    || matches!(&def.body.kind, ExprKind::RecordSet(fs)
                        if fs.iter().any(|(_, v)| matches!(&v.kind, ExprKind::Apply { callee, .. }
                            if matches!(&callee.kind, ExprKind::Ident(n) if n == "Seq")
                                && self.is_builtin_call("Seq")))))
            {
                continue;
            }
            let Some(sig) = self.env.ops.get(&def.name) else {
                continue;
            };
            if !sig.uses_state && !sig.is_action && !sig.is_temporal {
                if let Some(cname) = self.const_hoisted_ops.get(&def.name).cloned() {
                    let scope = Scope::new(false);
                    let body = self.emit_expr(&def.body, &scope, Some(&sig.ret));
                    out.push_str(&format!(
                        "const {cname}: {} = {body};

",
                        sig.ret.render()
                    ));
                } else {
                    self.emit_fn(def, sig, false, None, &mut out);
                }
            }
        }

        // 8. `struct State { ... }`
        let stateless_dummy = self.module.variables.is_empty()
            && self.spec.init_op.is_none()
            && self.spec.next_op.is_none();
        out.push_str("struct State {\n");
        if stateless_dummy {
            out.push_str("    _dummy: Bool,\n");
        } else {
            for v in &self.module.variables {
                if let Some(sv) = self.split_vars.get(v) {
                    for b in sv.tags.values() {
                        if let Some(sname) = &b.struct_name {
                            out.push_str(&format!("    {}: Set<{sname}>,\n", b.field_name));
                        } else {
                            out.push_str(&format!("    {}: Bool,\n", b.field_name));
                        }
                    }
                } else {
                    let ty = self.env.vars.get(v).cloned().unwrap_or(Ty::Int);
                    out.push_str(&format!("    {}: {},\n", self.var_names[v], ty.render()));
                }
            }
        }
        out.push_str("}\n\n");

        // 9. `impl State { ... }`
        out.push_str("impl State {\n");

        // 9a. `action init() -> State`
        if stateless_dummy {
            // An assumptions-only module has no initial states. Keep the
            // structural placeholder unreachable. The model still checks ASSUME.
            out.push_str("    action init() -> State {\n        require false;\n        State { _dummy: true }\n    }\n\n");
            out.push_str("    action next(self) -> State {\n        self\n    }\n\n");
        } else if let Some(init_name) = self.spec.init_op.clone() {
            let eff_init = self.env.cfg_overrides.get(&init_name).cloned().unwrap_or(init_name);
            if let Some(&init_def) = self.defs.get(eff_init.as_str()) {
                self.emit_init_action(init_def, &mut out);
            }
        }

        // Compute actions reachable from `Next` and `spec.fairness` so abstract refinement
        // actions (e.g. `Abstract_Next`, `TD_Next`, `V_Next`) are never emitted as `State` actions
        // (they are inlined as step predicates inside temporal refinement properties instead).
        let mut next_reachable: HashSet<String> = HashSet::new();
        let mut nr_work: Vec<String> = Vec::new();
        if let Some(ne) = &self.spec.next_expr {
            let mut ids = HashSet::new();
            free_idents(ne, &mut ids);
            for id in ids {
                if self.defs.contains_key(id.as_str()) {
                    next_reachable.insert(id.clone());
                    nr_work.push(id);
                }
            }
        } else if let Some(nn) = &self.spec.next_op {
            nr_work.push(nn.clone());
        }
        for f in &self.spec.fairness {
            free_idents(&f.action, &mut next_reachable);
        }
        nr_work.extend(next_reachable.iter().cloned());
        while let Some(cur) = nr_work.pop() {
            if let Some(&d) = self.defs.get(cur.as_str()) {
                let mut refs = HashSet::new();
                free_idents(&d.body, &mut refs);
                for r in refs {
                    if next_reachable.insert(r.clone()) {
                        nr_work.push(r);
                    }
                }
            }
        }

        // 9b. Helper actions (excluding Init, Next, inline subactions, Spec, and abstract refinement actions).
        let next_name = self.spec.next_op.clone();
        for def in &self.module.defs {
            if skip_ops.contains(&def.name)
                || self.spec.init_op.as_deref() == Some(&def.name)
                || next_name.as_deref() == Some(&def.name)
                || self.inline_subactions.contains(&def.name)
                || (!next_reachable.is_empty() && !next_reachable.contains(&def.name))
            {
                continue;
            }
            let Some(sig) = self.env.ops.get(&def.name) else {
                continue;
            };
            if sig.is_action && !sig.is_temporal {
                self.emit_action(def, sig, &mut out);
            }
        }

        // 9c. `action next(self) -> State`
        if let Some(ne) = self.spec.next_expr.clone() {
            let sp_name = next_name
                .as_ref()
                .and_then(|n| self.op_names.get(n))
                .cloned()
                .unwrap_or_else(|| "next".into());
            // Emit the named `Next` helper as well when `next_expr` references it (e.g. `Next \/ Terminate`).
            let mut ne_ids = HashSet::new();
            free_idents(&ne, &mut ne_ids);
            if let Some(nn) = &next_name
                && ne_ids.contains(nn)
                && let Some(&next_def) = self.defs.get(nn.as_str())
            {
                let mut smap = HashMap::new();
                smap.insert(nn.clone(), next_def.body.clone());
                let rewritten_ne = subst_expr(&ne, &smap);
                let scope = Scope::new(true);
                let body = self.emit_action_expr(&rewritten_ne, &scope);
                out.push_str(&format!(
                    "    action {sp_name}(self) -> State {{
        {body}
    }}

"
                ));
            } else {
                let scope = Scope::new(true);
                let body = self.emit_action_expr(&ne, &scope);
                out.push_str(&format!(
                    "    action {sp_name}(self) -> State {{
        {body}
    }}

"
                ));
            }
        } else if let Some(nn) = &next_name
            && let Some(&next_def) = self.defs.get(nn.as_str())
            && let Some(sig) = self.env.ops.get(nn)
        {
            self.emit_action(next_def, sig, &mut out);
        }

        // 9d. State functions, invariants, constraints, step properties, temporal properties.
        for def in &self.module.defs {
            let is_elided_init = self.spec.init_op.as_deref() == Some(&def.name)
                && (!self.cfg.invariants.contains(&def.name)
                    || (!self.opts.keep_typeok
                        && is_type_invariant_name(&def.name)
                        && self.is_typeok_fully_covered(def)));
            if skip_ops.contains(&def.name)
                || self.env.polymorphic_ops.contains(&def.name)
                || is_elided_init
                || next_name.as_deref() == Some(&def.name)
            {
                continue;
            }
            let Some(sig) = self.env.ops.get(&def.name) else {
                continue;
            };
            if !sig.is_action && (sig.uses_state || sig.is_temporal || sig.is_step_prop) {
                if sig.is_step_prop {
                    self.emit_step_prop_fn(def, &mut out);
                } else if sig.is_temporal {
                    self.emit_temporal_fn(def, &mut out);
                } else {
                    self.emit_fn(def, sig, true, None, &mut out);
                }
            } else if sig.is_action
                && !sig.is_temporal
                && !sig.is_step_prop
                && self.cfg.invariants.iter().any(|name| name == &def.name)
            {
                // `B(d) == ENABLED d` classifies `B(Next)` as an action, so the
                // invariant is neither emitted as a function nor as a reachable
                // action, while the model still names it. Inline the wrapper
                // and emit the state predicate.
                let mut exposed = def.clone();
                exposed.body = self.inline_enabled_wrappers(&def.body, 0);
                self.emit_fn(&exposed, sig, sig.uses_state, None, &mut out);
            }
        }

        // Fairness predicates lowered while building the model may
        // request additional guard, fold and arithmetic helpers.
        let step_constraints = self.emit_action_constraints(&mut out);
        let mut model = String::new();
        self.emit_model(&assumption_fns, &step_constraints, &mut model);
        for method in self.guard_methods.values() {
            out.push_str(method);
        }
        for (_, code) in &self.state_extra_helpers {
            out.push_str(code);
            out.push_str("\n\n");
        }
        out.push_str("}\n\n");

        if self.uses_pow {
            out.push_str(
                "fn _tla_pow(base: Int, exp: Int) -> Int {
    if exp < 0 || (base == 0 && exp == 0) {
        choose _defined_power in {0} { false }
    } else if exp == 0 {
        1
    } else if exp == 1 {
        base
    } else {
        let half = _tla_pow(base, exp / 2);
        if exp % 2 == 0 { half * half } else { half * half * base }
    }
}\n\n",
            );
        }

        if self.uses_bitxor {
            out.push_str(
                "fn _bitxor(a: Int, b: Int) -> Int {\n    if a == 0 && b == 0 { 0 } else { (if (a % 2) != (b % 2) { 1 } else { 0 }) + 2 * _bitxor(a / 2, b / 2) }\n}\n\n",
            );
        }

        for (elem_ty, fn_name) in &self.select_seq_helpers {
            out.push_str(&format!(
                "fn {fn_name}(s: Seq<{elem_ty}>, f: fn({elem_ty}) -> Bool) -> Seq<{elem_ty}> {{\n    if s.is_empty() {{\n        []\n    }} else {{\n        let rest = {fn_name}(s.tail(), f);\n        if f(s.head()) {{ [s.head()] ++ rest }} else {{ rest }}\n    }}\n}}\n\n"
            ));
        }

        for (elem_ty, fn_name) in &self.seqs_exact_helpers {
            out.push_str(&format!(
                "fn {fn_name}(elems: Set<{elem_ty}>, k: Int) -> Set<Seq<{elem_ty}>> {{\n    if k <= 0 {{\n        {{[]}}\n    }} else {{\n        let prev = {fn_name}(elems, k - 1);\n        {{s.push(x) for s in prev, x in elems}}\n    }}\n}}\n\n"
            ));
        }

        for (elem_ty, fn_name) in &self.seqs_upto_helpers {
            out.push_str(&format!(
                "fn {fn_name}(elems: Set<{elem_ty}>, k: Int) -> Set<Seq<{elem_ty}>> {{\n    if k <= 0 {{\n        {{[]}}\n    }} else {{\n        let prev = {fn_name}(elems, k - 1);\n        prev | {{s.push(x) for s in prev, x in elems}}\n    }}\n}}\n\n"
            ));
        }

        for (elem_ty, fn_name) in &self.map_seq_helpers {
            out.push_str(&format!(
                "fn {fn_name}_upto(m: Map<Int, {elem_ty}>, hi: Int) -> Seq<{elem_ty}> {{\n    if hi < 1 {{\n        []\n    }} else if hi in m.keys() {{\n        {fn_name}_upto(m, hi - 1) ++ [m[hi]]\n    }} else {{\n        {fn_name}_upto(m, hi - 1)\n    }}\n}}\nfn {fn_name}(m: Map<Int, {elem_ty}>) -> Seq<{elem_ty}> {{\n    if m.keys().is_empty() {{ [] }} else {{ {fn_name}_upto(m, m.keys().max()) }}\n}}\n\n"
            ));
        }

        for (elem_ty, fn_name) in &self.seq_from_helpers {
            out.push_str(&format!(
                "fn {fn_name}(n: Int, f: fn(Int) -> {elem_ty}) -> Seq<{elem_ty}> {{\n    if n <= 0 {{\n        []\n    }} else {{\n        {fn_name}(n - 1, f).push(f(n))\n    }}\n}}\n\n"
            ));
        }

        for (node_ty, fn_name) in &self.graph_conn_helpers {
            out.push_str(&format!(
                "fn {fn_name}_step(reached: Set<{node_ty}>, edges: Set<Set<{node_ty}>>, steps: Int) -> Set<{node_ty}> {{\n    if steps <= 0 {{\n        reached\n    }} else {{\n        let next_r = reached | {{v for e in edges, u in reached, v in e if e.len() == 2 && u in e}};\n        if next_r == reached {{ reached }} else {{ {fn_name}_step(next_r, edges, steps - 1) }}\n    }}\n}}\n\nfn {fn_name}(nodes: Set<{node_ty}>, edges: Set<Set<{node_ty}>>) -> Bool {{\n    !nodes.is_empty() && {fn_name}_step({{choose _r in nodes {{ true }}}}, {{e for e in edges if e <= nodes}}, nodes.len()) == nodes\n}}\n\n"
            ));
        }

        for (elem_ty, fn_name) in &self.tc_helpers {
            out.push_str(&format!(
                "fn {fn_name}_step(r: Map<({elem_ty}, {elem_ty}), Bool>, s: Set<{elem_ty}>, steps: Int) -> Map<({elem_ty}, {elem_ty}), Bool> {{\n    if steps <= 1 {{\n        r\n    }} else {{\n        let next_r = {{ (x, y) -> r[(x, y)] || exists z in s {{ r[(x, z)] && r[(z, y)] }} for x in s, y in s }};\n        if next_r == r {{ r }} else {{ {fn_name}_step(next_r, s, steps - 1) }}\n    }}\n}}\n\nfn {fn_name}(r: Map<({elem_ty}, {elem_ty}), Bool>, s: Set<{elem_ty}>) -> Map<({elem_ty}, {elem_ty}), Bool> {{\n    {fn_name}_step(r, s, s.len())\n}}\n\n"
            ));
        }

        for (elem_ty, fn_name) in &self.lcp_helpers {
            out.push_str(&format!(
                "fn {fn_name}(ss: Set<Seq<{elem_ty}>>) -> Seq<{elem_ty}> {{\n    if ss.is_empty() {{\n        []\n    }} else {{\n        let s0 = choose _s in ss {{ true }};\n        let k = choose _i in 0..=s0.len() {{\n            all _s in ss {{ _i <= _s.len() && _s.slice(0, _i) == s0.slice(0, _i) }}\n            && all _j in (_i + 1)..=s0.len() {{ !all _s in ss {{ _j <= _s.len() && _s.slice(0, _j) == s0.slice(0, _j) }} }}\n        }};\n        s0.slice(0, k)\n    }}\n}}\n\n"
            ));
        }

        for (node_ty, fn_name) in &self.tree_root_helpers {
            out.push_str(&format!(
                "fn {fn_name}_reach(reached: Set<{node_ty}>, edges: Set<({node_ty}, {node_ty})>, steps: Int) -> Set<{node_ty}> {{\n    if steps <= 0 {{\n        reached\n    }} else {{\n        let next_r = reached | {{e.0 for e in edges if e.1 in reached}};\n        if next_r == reached {{ reached }} else {{ {fn_name}_reach(next_r, edges, steps - 1) }}\n    }}\n}}\n\nfn {fn_name}(nodes: Set<{node_ty}>, edges: Set<({node_ty}, {node_ty})>, root: {node_ty}) -> Bool {{\n    root in nodes\n    && {{e for e in edges if e.0 == root}}.is_empty()\n    && all n in nodes - {{root}} {{ {{e for e in edges if e.0 == n}}.len() == 1 }}\n    && {fn_name}_reach({{root}}, edges, nodes.len()) == nodes\n}}\n\n"
            ));
        }

        for (_, code) in &self.extra_helpers {
            out.push_str(code);
            out.push_str("\n\n");
        }

        // 10. `model <name> { ... }`
        out.push_str(&model);

        out
    }

    fn compute_skipped_ops(&self) -> HashSet<String> {
        let mut skip = HashSet::new();
        // Skip type definitions, sentinels, `vars == <<...>>`, `Spec`, ALIAS, SYMMETRY,
        // and fully-covered TypeOK (when optimizing).
        for k in self.env.set_def_types.keys() {
            skip.insert(k.clone());
        }
        for k in self.env.sentinels.keys() {
            skip.insert(k.clone());
        }
        if let Some(s) = &self.cfg.specification {
            skip.insert(s.clone());
        }
        if let Some(sym) = &self.cfg.symmetry {
            skip.insert(sym.clone());
        }
        if let Some(al) = &self.cfg.alias {
            skip.insert(al.clone());
        }
        // UNCHANGED can expand a view in place. Another tuple or an
        // alias like all_v == vars still calls its helper to build a value.
        let tuple_dependency = |name: &str| {
            self.module.defs.iter().any(|op| match &op.body.kind {
                ExprKind::Ident(n) => n == name,
                ExprKind::TupleLit(xs) => {
                    xs.iter().any(|e| matches!(&e.kind, ExprKind::Ident(n) if n == name))
                }
                _ => false,
            })
        };
        for d in &self.module.defs {
            // A model value supplied by the configuration replaces a
            // nullary CHOOSE. emit_ident already reads the bound constant.
            if matches!(d.body.kind, ExprKind::Choose { domain: None, .. })
                && d.params.is_empty()
                && self.env.consts.contains_key(&d.name)
                && self.cfg.constants.iter().any(|c| {
                    c.name == d.name
                        && c.module.is_none()
                        && matches!(
                            c.kind,
                            crate::cfg::AssignKind::Value(crate::cfg::CfgVal::ModelValue(_))
                        )
                })
            {
                skip.insert(d.name.clone());
            }
            if (d.name == "vars" || d.name == "Spec" || d.name.ends_with("Spec"))
                && ((matches!(d.body.kind, ExprKind::TupleLit(_)) && !tuple_dependency(&d.name))
                    || (self.env.ops.get(&d.name).is_some_and(|s| s.is_temporal)
                        && !self.cfg.properties.contains(&d.name)))
            {
                skip.insert(d.name.clone());
            }
            // Configuration-only Alias and Symmetry operators are handled
            // above. Ordinary predicates can use either spelling, including
            // after all initial fields have been bound.
            // Domains containing unbounded naturals are predicates, not
            // enumerable operator bodies. Membership checks inline them.
            if d.params.is_empty() && self.env.nat_override.is_none()
                && let ExprKind::RecordSet(fields) = &d.body.kind
                && fields.iter().any(|(_,dom)| matches!(&dom.kind, ExprKind::Ident(n) if n == "Nat" || matches!(self.env.aliases.get(n),Some(Ty::Nat))))
            {
                skip.insert(d.name.clone());
            }
            if d.params.is_empty() && self.shifted_nat_bound(&d.body, None).is_some() {
                skip.insert(d.name.clone());
            }
            // MC is only a convention. MCNext and its wrappers can be real
            // dependencies. Leave them to the reachability walk below.
            // Skip helper ops that prime one of their own parameters (e.g. `Lose(q)` with `q' = ...`),
            // since all call sites are inlined via `inline_primed_arg_calls`.
            if !d.params.is_empty() {
                let mut prefs = HashSet::new();
                primed_refs(&d.body, &mut prefs);
                if d.params.iter().any(|p| prefs.contains(&p.name)) {
                    skip.insert(d.name.clone());
                }
            }
            // Skip `TypeOK` if statically covered by State types (unless `--keep-typeok`).
            if !self.opts.keep_typeok
                && is_type_invariant_name(&d.name)
                && self.is_typeok_fully_covered(d)
            {
                skip.insert(d.name.clone());
            }
        }

        // Dead-operator elimination when a `.cfg` root exists: keep only ops reachable from
        // Init, Next, Fairness, ASSUMEs, invariants, constraints, action_constraints, properties, view.
        let has_cfg_roots = self.cfg.specification.is_some()
            || self.cfg.init.is_some()
            || self.cfg.next.is_some()
            || !self.module.assumes.is_empty();
        if has_cfg_roots {
            let reachable = self.compute_reachable_ops(&skip);
            for d in &self.module.defs {
                if !reachable.contains(&d.name) {
                    skip.insert(d.name.clone());
                }
            }
        }

        skip
    }

    // The configured calls already dispatch to their targets in emit_apply.
    // Use the same signatures and definitions in the inference pass, without
    // letting an unused implementation alter a shared helper's key type.
    fn selected_helpers(&self) -> Option<TlaModule> {
        let cfg = self.cfg;
        if cfg.constants.is_empty()
            || cfg.init.is_none()
            || cfg.next.is_none()
            || cfg.specification.is_some()
            || cfg.symmetry.is_some()
            || cfg.alias.is_some()
            || cfg.postcondition.is_some()
            || cfg.view.is_some()
            || !self.module.instances.is_empty()
        {
            return None;
        }
        let live = self.compute_reachable_ops(&HashSet::new());
        let mut replaced = HashSet::new();
        for assign in &cfg.constants {
            let crate::cfg::AssignKind::Override(name) = &assign.kind else { return None };
            let old = *self.defs.get(assign.name.as_str())?;
            let new = *self.defs.get(name.as_str())?;
            if assign.module.is_some()
                || old.params.is_empty()
                || old.params.len() != new.params.len()
                || self.env.cfg_overrides.contains_key(name)
                // Reachability follows configured calls to the target. The
                // replaced definition itself need not be in the live set.
                || !live.contains(name)
                || !replaced.insert(&assign.name)
            {
                return None;
            }
            for d in [old, new] {
                let sig = self.env.ops.get(&d.name)?;
                if d.is_recursive
                    || d.params.iter().any(|p| p.arity != 0)
                    || sig.is_action
                    || sig.is_temporal
                    || sig.uses_state
                {
                    return None;
                }
            }
        }
        let mut used = self.module.clone();
        used.defs.retain(|d| live.contains(&d.name) && !replaced.contains(&d.name));
        Some(used)
    }

    fn compute_reachable_ops(&self, pre_skipped: &HashSet<String>) -> HashSet<String> {
        let mut reachable = HashSet::new();
        let mut queue: Vec<String> = Vec::new();
        let enqueue = |name: &str, q: &mut Vec<String>, r: &mut HashSet<String>| {
            let allow_walk = !pre_skipped.contains(name)
                || self.record_domain(name).is_some()
                || self.spec.init_op.as_deref() == Some(name)
                || name.contains('_')
                || self.cfg.properties.iter().any(|p| p == name);
            if allow_walk && r.insert(name.to_string()) {
                q.push(name.to_string());
            }
        };

        if let Some(i) = &self.spec.init_op {
            enqueue(i, &mut queue, &mut reachable);
        }
        if let Some(n) = &self.spec.next_op {
            enqueue(n, &mut queue, &mut reachable);
        }
        if let Some(ne) = &self.spec.next_expr {
            let mut ids = HashSet::new();
            free_idents(ne, &mut ids);
            for id in ids {
                if self.defs.contains_key(id.as_str()) {
                    enqueue(&id, &mut queue, &mut reachable);
                }
            }
        }
        for inv in &self.cfg.invariants {
            enqueue(inv, &mut queue, &mut reachable);
        }
        for c in &self.cfg.constraints {
            enqueue(c, &mut queue, &mut reachable);
        }
        for ac in &self.cfg.action_constraints {
            enqueue(ac, &mut queue, &mut reachable);
        }
        for p in &self.cfg.properties {
            if let Some(def) = self.defs.get(p.as_str())
                && matches!(def.body.kind, ExprKind::ModuleRef { .. })
                && crate::infer::resolve_subexpr_ref(
                    match &def.body.kind {
                        ExprKind::ModuleRef { prefix, .. } => prefix,
                        _ => &[],
                    },
                    match &def.body.kind {
                        ExprKind::ModuleRef { op, .. } => op,
                        _ => unreachable!(),
                    },
                    &self.defs_owned(),
                )
                .is_none()
            {
                continue;
            }
            enqueue(p, &mut queue, &mut reachable);
        }
        if let Some(v) = &self.cfg.view {
            enqueue(v, &mut queue, &mut reachable);
        }
        for a in &self.module.assumes {
            let mut ids = HashSet::new();
            free_idents(&a.expr, &mut ids);
            for id in ids {
                if self.defs.contains_key(id.as_str()) {
                    enqueue(&id, &mut queue, &mut reachable);
                }
            }
        }
        for f in &self.spec.fairness {
            for id in f.free_idents() {
                if self.defs.contains_key(id.as_str()) {
                    enqueue(&id, &mut queue, &mut reachable);
                }
            }
        }
        // Also keep pure helper ops referenced by `.cfg` constant overrides / derived consts
        // (e.g. `SuccSet <- RandomSuccSet` -> `succ_set2(RANDOM_SUCC_COUNT)` in MCReachabilityTestRandomGraphs)!
        for ci in self.env.consts.values() {
            if let Some(de) = &ci.derived_expr {
                let mut ids = HashSet::new();
                free_idents(de, &mut ids);
                for id in ids {
                    if self.defs.contains_key(id.as_str()) {
                        enqueue(&id, &mut queue, &mut reachable);
                    }
                }
            }
        }
        for a in &self.cfg.constants {
            if let crate::cfg::AssignKind::Override(target) = &a.kind
                && let Some(tdef) = self.defs.get(target.as_str())
                && self.env.consts.contains_key(&a.name)
            {
                let mut ids = HashSet::new();
                free_idents(&tdef.body, &mut ids);
                for id in ids {
                    if self.defs.contains_key(id.as_str()) {
                        enqueue(&id, &mut queue, &mut reachable);
                    }
                }
            }
        }

        let defs_owned = self.defs_owned();
        // TypeOK can disappear as a predicate but still supply the domains
        // enumerated by Init. Keep helpers used by those expanded bindings.
        if pre_skipped.iter().any(|name| is_type_invariant_name(name))
            && let Some(init) = self.spec.init_op.as_deref().and_then(|n| self.defs.get(n))
        {
            let mut conjuncts = Vec::new();
            self.expand_init_conjuncts_owned(&init.body, &mut conjuncts);
            let mut ids = HashSet::new();
            for c in conjuncts {
                collect_referenced_ops(&c, &defs_owned, &mut ids);
            }
            for id in ids {
                if self.defs.contains_key(id.as_str()) {
                    enqueue(&id, &mut queue, &mut reachable);
                }
            }
        }
        while let Some(cur) = queue.pop() {
            let Some(&def) = self.defs.get(cur.as_str()) else {
                continue;
            };
            let mut ids = HashSet::new();
            collect_referenced_ops(&def.body, &defs_owned, &mut ids);
            for id in ids {
                // Match emit_apply: a parameterized replacement owns the
                // call and its dependencies. The old body is not executed.
                if let Some(ov) = self.env.cfg_overrides.get(&id)
                    && self.defs.get(ov.as_str()).is_some_and(|d| !d.params.is_empty())
                {
                    enqueue(ov, &mut queue, &mut reachable);
                } else if self.defs.contains_key(id.as_str()) {
                    enqueue(&id, &mut queue, &mut reachable);
                }
            }
        }
        reachable
    }

    fn defs_owned(&self) -> HashMap<String, &'a OpDef> {
        self.defs.iter().map(|(&k, &v)| (k.to_string(), v)).collect()
    }

    fn is_typeok_fully_covered(&self, def: &OpDef) -> bool {
        let mut seen = HashSet::new();
        self.is_typeok_fully_covered_inner(def, &mut seen)
    }

    fn is_typeok_fully_covered_inner(&self, def: &OpDef, seen: &mut HashSet<String>) -> bool {
        if !seen.insert(def.name.clone()) {
            return false;
        }
        let conjs = split_conjuncts(&def.body);
        !conjs.is_empty() && conjs.iter().all(|c| self.is_typeok_conjunct_covered(c, seen))
    }

    fn is_typeok_conjunct_covered(&self, c: &Expr, seen: &mut HashSet<String>) -> bool {
        match &c.kind {
            ExprKind::Infix(InfixOp::In, lhs, rhs) => {
                let ExprKind::Ident(v) = &lhs.kind else {
                    return false;
                };
                if !self.var_set.contains(v.as_str()) {
                    return false;
                }
                if let Some(sv) = self.split_vars.get(v) {
                    return matches!(
                        &rhs.kind,
                        ExprKind::Prefix(PrefixOp::Powerset, inner)
                            if self.set_expr_exact_match_ty(
                                inner,
                                &Ty::TaggedEnum(sv.enum_name.clone()),
                                None,
                                0,
                            )
                    );
                }
                self.env
                    .vars
                    .get(v)
                    .is_some_and(|vty| self.set_expr_exact_match_ty(rhs, vty, Some(v.as_str()), 0))
            }
            ExprKind::Infix(InfixOp::SubsetEq, lhs, rhs) => {
                let ExprKind::Ident(v) = &lhs.kind else {
                    return false;
                };
                if !self.var_set.contains(v.as_str()) {
                    return false;
                }
                if let Some(sv) = self.split_vars.get(v) {
                    return self.set_expr_exact_match_ty(
                        rhs,
                        &Ty::TaggedEnum(sv.enum_name.clone()),
                        None,
                        0,
                    );
                }
                matches!(
                    self.env.vars.get(v),
                    Some(Ty::Set(et)) if self.set_expr_exact_match_ty(rhs, et, None, 0)
                )
            }
            ExprKind::Ident(name) if is_type_invariant_name(name) => self
                .defs
                .get(name.as_str())
                .is_some_and(|d| self.is_typeok_fully_covered_inner(d, seen)),
            _ => false,
        }
    }

    fn is_sentinel_expr(&self, expr: &Expr) -> bool {
        let ExprKind::Ident(sname) = &expr.kind else {
            return false;
        };
        if self.env.sentinels.contains_key(sname) {
            return true;
        }
        self.defs.get(sname.as_str()).is_some_and(|d| {
            d.params.is_empty()
                && matches!(&d.body.kind, ExprKind::Ident(inner) if self.env.sentinels.contains_key(inner))
        })
    }

    /// Returns `true` ONLY when `State`'s declared Spock type `ty` provably and strictly enforces
    /// membership in the TLA+ set expression `expr` (exact match: never widened to `Int`/`Set`/etc.,
    /// never missing extra enum variants, and never assuming partial `Map`s are total).
    fn set_expr_exact_match_ty(
        &self,
        expr: &Expr,
        ty: &Ty,
        top_var: Option<&str>,
        depth: usize,
    ) -> bool {
        if depth > 16 {
            return false;
        }
        let eff_ty: &Ty = match ty {
            Ty::Alias(a) => self.env.aliases.get(a).unwrap_or(ty),
            _ => ty,
        };
        if matches!(eff_ty, Ty::Var(_) | Ty::Unknown(_)) {
            return false;
        }
        let defs_owned = self.defs_owned();

        match &expr.kind {
            ExprKind::BoolSet => matches!(eff_ty, Ty::Bool),
            ExprKind::IntSet => matches!(eff_ty, Ty::Int),
            ExprKind::StrSet => matches!(eff_ty, Ty::Str),
            ExprKind::NatSet => match &self.env.nat_override {
                Some(ov) => {
                    let ov_peeled = match ov {
                        Ty::Alias(a) => self.env.aliases.get(a).unwrap_or(ov),
                        other => other,
                    };
                    eff_ty == ov_peeled
                }
                None => !self.configured_nat() && matches!(eff_ty, Ty::Nat),
            },
            ExprKind::Infix(InfixOp::Range, _, _) => {
                try_range_type(expr, &defs_owned, self.env).as_ref() == Some(eff_ty)
            }
            ExprKind::SetLit(items) => {
                if items.is_empty() {
                    return false;
                }
                // `{"get", "insert", "update", NIL}` -> `Option<MappingOps>`
                if let Ty::Option(inner) = eff_ty {
                    let mut has_sentinel = false;
                    let mut rest = Vec::new();
                    for it in items {
                        if self.is_sentinel_expr(it) {
                            has_sentinel = true;
                        } else {
                            rest.push(it.clone());
                        }
                    }
                    if has_sentinel && !rest.is_empty() {
                        let rest_expr = Expr::new(ExprKind::SetLit(rest), expr.span);
                        return self.set_expr_exact_match_ty(&rest_expr, inner, None, depth + 1);
                    }
                    return false;
                }
                if items.iter().all(|e| matches!(e.kind, ExprKind::Bool(_))) {
                    let has_t = items.iter().any(|e| matches!(e.kind, ExprKind::Bool(true)));
                    let has_f = items.iter().any(|e| matches!(e.kind, ExprKind::Bool(false)));
                    return matches!(eff_ty, Ty::Bool) && has_t && has_f;
                }
                if let Some(strs) = extract_string_set(expr, &defs_owned) {
                    if let Ty::Enum(en) = eff_ty
                        && let Some(edef) = self.env.enums.get(en)
                    {
                        let want: BTreeSet<&str> = strs.iter().map(String::as_str).collect();
                        let got: BTreeSet<&str> =
                            edef.variants.iter().map(|(s, _)| s.as_str()).collect();
                        return want == got;
                    }
                    return false;
                }
                if items.iter().all(|e| matches!(e.kind, ExprKind::Int(_))) {
                    let ints: BTreeSet<i64> = items
                        .iter()
                        .filter_map(|e| match e.kind {
                            ExprKind::Int(n) => Some(n),
                            _ => None,
                        })
                        .collect();
                    let min = *ints.iter().next().unwrap();
                    let max = *ints.iter().next_back().unwrap();
                    // As wide as `i64` itself, a set's span doesn't fit in one.
                    if i128::from(max) - i128::from(min) + 1 != ints.len() as i128 {
                        return false;
                    }
                    if let Ty::Range { lo, hi, inclusive } = eff_ty
                        && let (Some(lo_n), Some(hi_n)) =
                            (eval_const_int_str(lo, self.env), eval_const_int_str(hi, self.env))
                    {
                        let eff_hi = if *inclusive { Some(hi_n) } else { hi_n.checked_sub(1) };
                        return lo_n == min && eff_hi == Some(max);
                    }
                    return false;
                }
                false
            }
            ExprKind::Ident(name) => {
                if let Some(at) = self.env.atom_types.get(name) {
                    return matches!(eff_ty, Ty::Atom(an) if an == &at.spock_name);
                }
                if let Some(d) = self.defs.get(name.as_str())
                    && d.params.is_empty()
                {
                    return self.set_expr_exact_match_ty(&d.body, eff_ty, top_var, depth + 1);
                }
                // A `.cfg` constant set (e.g. `CONSTANT Ballot = {0, 1}`) is a runtime `Set<Int>`,
                // NOT enforced by `Int`!
                false
            }
            ExprKind::Infix(InfixOp::Cup, lhs, rhs) => {
                // 1. `Option<T>`: `Base \cup {Sentinel}` or `Base \cup {..., Sentinel}`.
                if let Ty::Option(inner) = eff_ty {
                    let arms = flatten_cup(expr);
                    let mut has_sentinel = false;
                    let mut rest_arms: Vec<Expr> = Vec::new();
                    for arm in arms {
                        if let ExprKind::SetLit(items) = &arm.kind {
                            let mut non_s = Vec::new();
                            for it in items {
                                if self.is_sentinel_expr(it) {
                                    has_sentinel = true;
                                } else {
                                    non_s.push(it.clone());
                                }
                            }
                            if !non_s.is_empty() {
                                rest_arms.push(Expr::new(ExprKind::SetLit(non_s), arm.span));
                            }
                        } else {
                            rest_arms.push(arm.clone());
                        }
                    }
                    if has_sentinel && !rest_arms.is_empty() {
                        let mut combined = rest_arms.remove(0);
                        for a in rest_arms {
                            let sp = combined.span;
                            combined = Expr::new(
                                ExprKind::Infix(InfixOp::Cup, Box::new(combined), Box::new(a)),
                                sp,
                            );
                        }
                        return self.set_expr_exact_match_ty(&combined, inner, None, depth + 1);
                    }
                    return false;
                }
                // 2. Exact contiguous range extension (`Ballot \cup {-1}`, `Seats \cup {Count}`).
                if let Ty::Range { .. } = eff_ty {
                    if let Some(r) = try_range_extend_cup(lhs, rhs, &defs_owned, self.env)
                        && &r == eff_ty
                    {
                        return true;
                    }
                    if let Some(r) = try_range_extend_cup(rhs, lhs, &defs_owned, self.env)
                        && &r == eff_ty
                    {
                        return true;
                    }
                    return false;
                }
                // 3. Exact pure string-set enum union.
                if let Ty::Enum(en) = eff_ty
                    && let Some(strs) = extract_string_set(expr, &defs_owned)
                    && let Some(edef) = self.env.enums.get(en)
                {
                    let want: BTreeSet<&str> = strs.iter().map(String::as_str).collect();
                    let got: BTreeSet<&str> =
                        edef.variants.iter().map(|(s, _)| s.as_str()).collect();
                    return want == got;
                }
                // 4. Exact TaggedEnum union of RecordSets (verifying every payload field!).
                if let Ty::TaggedEnum(tn) = eff_ty
                    && let Some(te) = self.env.tagged_enums.get(tn)
                {
                    let raw_arms = flatten_cup(expr);
                    let mut resolved_arms: Vec<&Vec<(String, Expr)>> = Vec::new();
                    for arm in raw_arms {
                        let target = match &arm.kind {
                            ExprKind::Ident(n) => self
                                .defs
                                .get(n.as_str())
                                .filter(|d| d.params.is_empty())
                                .map(|d| &d.body)
                                .unwrap_or(arm),
                            _ => arm,
                        };
                        if let ExprKind::RecordSet(fs) = &target.kind {
                            resolved_arms.push(fs);
                        } else {
                            return false;
                        }
                    }
                    let mut matched_variants: HashSet<usize> = HashSet::new();
                    for fs in &resolved_arms {
                        let Some((_, tag_dom)) = fs.iter().find(|(k, _)| k == &te.tag_field) else {
                            return false;
                        };
                        let Some(tags) = extract_string_set(tag_dom, &defs_owned) else {
                            return false;
                        };
                        let payload_keys: BTreeSet<&str> = fs
                            .iter()
                            .filter(|(k, _)| k != &te.tag_field)
                            .map(|(k, _)| k.as_str())
                            .collect();
                        for tag in tags {
                            let Some((vi, variant)) =
                                te.variants.iter().enumerate().find(|(_, v)| {
                                    v.tla_tag == tag
                                        && v.fields.len() == payload_keys.len()
                                        && v.fields
                                            .iter()
                                            .all(|(fk, _)| payload_keys.contains(fk.as_str()))
                                })
                            else {
                                return false;
                            };
                            for (fk, fty) in &variant.fields {
                                let Some((_, fset)) = fs.iter().find(|(k, _)| k == fk) else {
                                    return false;
                                };
                                if !self.set_expr_exact_match_ty(fset, fty, None, depth + 1) {
                                    return false;
                                }
                            }
                            matched_variants.insert(vi);
                        }
                    }
                    return matched_variants.len() == te.variants.len();
                }
                // 5. Exact Sum union.
                if let Ty::Sum(sn) = eff_ty
                    && let Some(sd) = self.env.sums.get(sn)
                {
                    let arms = flatten_cup(expr);
                    if arms.len() != sd.variants.len() {
                        return false;
                    }
                    let mut matched: HashSet<usize> = HashSet::new();
                    for arm in arms {
                        let Some(vi) = sd.variants.iter().enumerate().find_map(|(i, (_, vty))| {
                            (!matched.contains(&i)
                                && self.set_expr_exact_match_ty(arm, vty, None, depth + 1))
                            .then_some(i)
                        }) else {
                            return false;
                        };
                        matched.insert(vi);
                    }
                    return matched.len() == sd.variants.len();
                }
                false
            }
            ExprKind::RecordSet(fields) => {
                if let Ty::Struct(sn) = eff_ty
                    && let Some(sd) = self.env.structs.get(sn)
                {
                    if fields.len() != sd.fields.len() {
                        return false;
                    }
                    return sd.fields.iter().all(|(fk, fty)| {
                        fields.iter().find(|(k, _)| k == fk).is_some_and(|(_, fset)| {
                            self.set_expr_exact_match_ty(fset, fty, None, depth + 1)
                        })
                    });
                }
                false
            }
            ExprKind::Prefix(PrefixOp::Powerset, inner) => {
                matches!(eff_ty, Ty::Set(et) if self.set_expr_exact_match_ty(inner, et, None, depth + 1))
            }
            ExprKind::Apply { callee, args } => {
                if let ExprKind::Ident(f) = &callee.kind
                    && f == "Seq"
                    && args.len() == 1
                    && self.is_builtin_call("Seq")
                    && let Ty::Seq(et) = eff_ty
                {
                    return self.set_expr_exact_match_ty(&args[0], et, None, depth + 1);
                }
                false
            }
            ExprKind::Infix(InfixOp::CartProd | InfixOp::GroupedCartProd, a, b) => {
                let Ty::Tuple(ts) = eff_ty else {
                    return false;
                };
                let mut parts = Vec::new();
                flatten_cart_prod(a, &mut parts);
                flatten_cart_prod(b, &mut parts);
                parts.len() == ts.len()
                    && parts
                        .iter()
                        .zip(ts)
                        .all(|(p, t)| self.set_expr_exact_match_ty(p, t, None, depth + 1))
            }
            ExprKind::FuncSet { domain, codomain } => {
                let Ty::Map(kt, vt) = eff_ty else {
                    return false;
                };
                // `Map<K, V>` in Spock allows partial maps; only claim coverage if `top_var`
                // was statically verified total over `K` across Init and all actions!
                top_var.is_some_and(|v| self.env.total_maps.contains(v))
                    && self.set_expr_exact_match_ty(domain, kt, None, depth + 1)
                    && self.set_expr_exact_match_ty(codomain, vt, None, depth + 1)
            }
            _ => false,
        }
    }

    /// `[type : {"a", "b"}, ..]` as one record set for each tag, when each tag names a variant of a
    /// tagged enum: only a set with a single tag can be written as that variant's set.
    fn split_record_set_by_tag(&self, set: &Expr, fields: &[(String, Expr)]) -> Option<Vec<Expr>> {
        let defs: HashMap<String, &OpDef> =
            self.defs.iter().map(|(name, def)| (name.to_string(), *def)).collect();
        let (at, tags) = fields.iter().enumerate().find_map(|(at, (field, dom))| {
            let tags: Vec<String> = match &dom.kind {
                ExprKind::SetLit(items) if items.len() == 1 => return None,
                ExprKind::SetLit(items) => items
                    .iter()
                    .map(|item| match &item.kind {
                        ExprKind::Str(tag) => Some(tag.clone()),
                        ExprKind::Ident(n) => self.env.str_const_ops.get(n).cloned(),
                        _ => None,
                    })
                    .collect::<Option<_>>()?,
                _ => extract_string_set(dom, &defs)?,
            };
            let names_variants = self.env.tagged_enums.values().any(|te| {
                te.tag_field == *field
                    && tags.iter().all(|tag| {
                        te.variants.iter().any(|v| {
                            v.tla_tag == *tag
                                && v.fields.len() + 1 == fields.len()
                                && v.fields.iter().all(|(k, _)| fields.iter().any(|(f, _)| f == k))
                        })
                    })
            });
            (!tags.is_empty() && names_variants).then_some((at, tags))
        })?;
        let span = fields[at].1.span;
        Some(
            tags.into_iter()
                .map(|tag| {
                    let tag = Expr::new(ExprKind::Str(tag), span);
                    let mut fields = fields.to_vec();
                    fields[at].1 = Expr::new(ExprKind::SetLit(vec![tag]), span);
                    Expr::new(ExprKind::RecordSet(fields), set.span)
                })
                .collect(),
        )
    }

    fn resolve_record_set_arms(&self, expr: &Expr) -> Option<Vec<Vec<(String, Expr)>>> {
        let mut out = Vec::new();
        for arm in flatten_cup(expr) {
            let target = match &arm.kind {
                ExprKind::Ident(n) => self
                    .defs
                    .get(n.as_str())
                    .filter(|d| d.params.is_empty())
                    .map(|d| &d.body)
                    .unwrap_or(arm),
                _ => arm,
            };
            match &target.kind {
                ExprKind::RecordSet(fs) => out.push(fs.clone()),
                ExprKind::Infix(InfixOp::Cup, _, _) => {
                    let sub = self.resolve_record_set_arms(target)?;
                    out.extend(sub);
                }
                _ => return None,
            }
        }
        (!out.is_empty()).then_some(out)
    }

    // Membership in a filtered infinite domain only inspects the
    // candidate. A configured finite replacement must still use its
    // original bound, including holes in that set.
    fn integer_filter(&self, bound: &QuantBound) -> bool {
        let name = match bound.domain.kind {
            ExprKind::NatSet => "Nat",
            ExprKind::IntSet => "Int",
            _ => return false,
        };
        matches!(bound.pats.as_slice(), [BoundPat::Ident(_)])
            && self.builtin_domain(name)
            && !self.cfg.constants.iter().any(|c| c.name == name)
    }

    // Removing a literal prefix or adding the consecutive negatives
    // immediately below zero gives another integer interval. Restrict this
    // to literals so a demanded set expression can never disappear.
    fn shifted_nat_bound(&self, set: &Expr, scope: Option<&Scope>) -> Option<i64> {
        let ExprKind::Infix(op @ (InfixOp::SetMinus | InfixOp::Cup), base, change) = &set.kind
        else {
            return None;
        };
        if self.configured_nat() || !self.builtin_domain("Nat") {
            return None;
        }
        let ExprKind::SetLit(items) = &change.kind else { return None };
        // A named interval can re-admit excluded timestamps via a
        // singleton (often a named sentinel). Resolve only literal,
        // unshadowed nullary definitions, never an arbitrary operation.
        let alias = |name: &str| {
            let d = self.defs.get(name)?;
            (d.params.is_empty()
                && !d.is_recursive
                && !self.env.cfg_overrides.contains_key(name)
                && !self.env.consts.contains_key(name)
                && !scope
                    .is_some_and(|s| s.locals.contains_key(name) || s.local_tys.contains_key(name)))
            .then_some(&d.body)
        };
        let lower = match &base.kind {
            ExprKind::NatSet => 0,
            ExprKind::Ident(n) if matches!(op, InfixOp::Cup) => {
                let expr = alias(n)?;
                // Limit unfolding to one interval over the actual Nat set.
                if !matches!(&expr.kind, ExprKind::Infix(_, x, _) if matches!(x.kind, ExprKind::NatSet))
                {
                    return None;
                }
                self.shifted_nat_bound(expr, scope)?
            }
            _ => return None,
        };
        let ns = items
            .iter()
            .map(|item| {
                let value = if let ExprKind::Ident(n) = &item.kind { alias(n)? } else { item };
                match &value.kind {
                    ExprKind::Int(n) => Some(*n),
                    ExprKind::Prefix(PrefixOp::Neg, arg) => match arg.kind {
                        ExprKind::Int(n) => n.checked_neg(),
                        _ => None,
                    },
                    _ => None,
                }
            })
            .collect::<Option<BTreeSet<_>>>()?;
        if matches!(op, InfixOp::SetMinus) {
            let n = ns.len() as i64;
            return ns.into_iter().eq(0..n).then_some(n);
        }
        let n = ns.range(..lower).count() as i64;
        let start = lower.checked_sub(n)?;
        ns.range(..lower).copied().eq(start..lower).then_some(start)
    }

    fn is_structural_set_rhs(&self, expr: &Expr, lhs_ty: Option<&Ty>, depth: usize) -> bool {
        if depth > 12 {
            return false;
        }
        let eff_ty = lhs_ty.map(|t| match t {
            Ty::Alias(a) => self.env.aliases.get(a).unwrap_or(t),
            other => other,
        });
        match &expr.kind {
            ExprKind::IntSet | ExprKind::NatSet | ExprKind::StrSet | ExprKind::BoolSet => true,
            ExprKind::SetFilter { bound, .. } if self.integer_filter(bound) => true,
            _ if self.shifted_nat_bound(expr, None).is_some() => true,
            ExprKind::Prefix(PrefixOp::Powerset, _) | ExprKind::RecordSet(_) => true,
            ExprKind::Prefix(PrefixOp::Union, inner) => {
                matches!(&inner.kind, ExprKind::SetLit(items) if !items.is_empty())
                    || matches!(&inner.kind, ExprKind::SetMap { .. })
            }
            ExprKind::FuncSet { .. } => true,
            ExprKind::Apply { callee, args } => {
                if let ExprKind::Ident(f) = &callee.kind {
                    if f == "Seq" && args.len() == 1 && self.is_builtin_call("Seq") {
                        return true;
                    }
                    let eff_f = self.env.cfg_overrides.get(f).map(String::as_str).unwrap_or(f);
                    if let Some(&d) = self.defs.get(eff_f)
                        && !d.is_recursive
                        && d.params.len() == args.len()
                        && matches!(
                            &d.body.kind,
                            ExprKind::Prefix(PrefixOp::Union, inner)
                                if matches!(&inner.kind, ExprKind::SetMap { .. })
                        )
                    {
                        return true;
                    }
                }
                false
            }
            ExprKind::Ident(n) => {
                if let Some(Ty::Sum(sn)) = eff_ty
                    && let Some(set_el) = self.env.set_def_types.get(n)
                    && !matches!(set_el, Ty::Sum(s) if s == sn)
                {
                    return true;
                }
                // Unfold only zero-argument definitions with structural membership tests.
                self.defs.get(n.as_str()).is_some_and(|d| {
                    d.params.is_empty() && self.is_structural_set_rhs(&d.body, lhs_ty, depth + 1)
                })
            }
            ExprKind::Infix(InfixOp::Cup, _, _) => {
                if matches!(eff_ty, Some(Ty::Option(_) | Ty::Sum(_))) {
                    return true;
                }
                if matches!(eff_ty, Some(Ty::Struct(_)))
                    && crate::infer::uniform_record_union(&flatten_cup(expr)).is_some()
                {
                    return true;
                }
                if matches!(eff_ty, Some(Ty::TaggedEnum(_)))
                    && self.resolve_record_set_arms(expr).is_some()
                {
                    return true;
                }
                false
            }
            ExprKind::SetLit(items) => {
                if matches!(eff_ty, Some(Ty::Option(_)))
                    && items.iter().any(|it| self.is_sentinel_expr(it))
                {
                    return true;
                }
                matches!(eff_ty, Some(Ty::Sum(_))) && !items.is_empty()
            }
            _ => false,
        }
    }

    fn try_emit_structural_subset(
        &mut self,
        lhs: &Expr,
        elem_set: &Expr,
        scope: &Scope,
        depth: usize,
    ) -> Option<String> {
        if depth > 12 {
            return None;
        }
        // 1. Tag-split state variable: `msgs \subseteq Message` or `msgs \in SUBSET Message`.
        if let ExprKind::Ident(v) = &lhs.kind
            && let Some(sv) = self.split_vars.get(v).cloned()
        {
            let defs_owned = self.defs_owned();
            let arms = self.resolve_record_set_arms(elem_set)?;
            let mut clauses: Vec<String> = Vec::new();
            for (tag, bucket) in &sv.tags {
                let matching_arm = arms.iter().find(|fs| {
                    let tag_ok =
                        fs.iter().find(|(k, _)| k == &sv.tag_field).is_some_and(|(_, td)| {
                            extract_string_set(td, &defs_owned)
                                .is_some_and(|ts| ts.iter().any(|t| t == tag))
                        });
                    if !tag_ok {
                        return false;
                    }
                    let pkeys: BTreeSet<&str> = fs
                        .iter()
                        .filter(|(k, _)| k != &sv.tag_field)
                        .map(|(k, _)| k.as_str())
                        .collect();
                    bucket.fields.len() == pkeys.len()
                        && bucket.fields.iter().all(|(bf, _)| pkeys.contains(bf.as_str()))
                });
                if bucket.struct_name.is_none() {
                    if matching_arm.is_none() {
                        clauses.push(format!("!self.{}", bucket.field_name));
                    }
                } else if let Some(fs) = matching_arm {
                    let mv = fresh_local_name("_m", scope);
                    let mut inner_scope = scope.clone();
                    inner_scope.locals.insert(mv.clone(), mv.clone());
                    let mut fchecks = Vec::new();
                    for (bf, bty) in &bucket.fields {
                        if let Some((_, fset)) = fs.iter().find(|(k, _)| k == bf) {
                            let fstr = format!("{mv}.{}", to_snake(bf));
                            let chk = self.emit_typed_membership_with_recv(
                                &fstr,
                                &fstr,
                                Some(bty),
                                fset,
                                &inner_scope,
                                depth + 1,
                            );
                            if chk != "true" {
                                fchecks.push(chk);
                            }
                        }
                    }
                    if !fchecks.is_empty() {
                        clauses.push(format!(
                            "(all {mv} in self.{} {{ {} }})",
                            bucket.field_name,
                            fchecks.join(" && ")
                        ));
                    }
                } else {
                    clauses.push(format!("self.{}.is_empty()", bucket.field_name));
                }
            }
            return if clauses.is_empty() {
                Some("true".into())
            } else {
                Some(format!("({})", clauses.join(" && ")))
            };
        }

        // 2. Non-split set with structural element set (e.g. `messages \subseteq Message`,
        //    `received[_k] \subseteq SignedBlock`).
        let lty = self.guess_expr_ty(lhs, scope);
        let elem_ty = match &lty {
            Some(Ty::Set(et)) => Some(et.as_ref()),
            _ => None,
        };
        if !self.is_structural_set_rhs(elem_set, elem_ty, depth) {
            return None;
        }
        let l_str = self.emit_expr(lhs, scope, None);
        let ev = fresh_local_name("_e", scope);
        let mut inner_scope = scope.clone();
        inner_scope.locals.insert(ev.clone(), ev.clone());
        if let Some(et) = elem_ty {
            inner_scope.local_tys.insert(ev.clone(), et.clone());
        }
        let check = self.emit_typed_membership_with_recv(
            &ev,
            &ev,
            elem_ty,
            elem_set,
            &inner_scope,
            depth + 1,
        );
        if check == "true" {
            Some("true".into())
        } else {
            Some(format!("(all {ev} in {l_str} {{ {check} }})"))
        }
    }

    // Record literal types are inferred by field names, so a matching
    // struct name alone cannot establish membership. Check scalar fields
    // against the domains by name in TLC's canonical order. This also
    // avoids constructing a struct with the wrong field types.
    fn literal_record_membership(
        &mut self,
        values: &[(String, Expr)],
        rhs: &Expr,
        scope: &Scope,
    ) -> Option<String> {
        let target = if let ExprKind::Ident(name) = &rhs.kind
            && !scope.locals.contains_key(name)
            && !self.env.cfg_overrides.contains_key(name)
            && let Some(&def) = self.defs.get(name.as_str())
            && def.params.is_empty()
        {
            &def.body
        } else {
            rhs
        };
        let ExprKind::RecordSet(fields) = &target.kind else { return None };
        let scalar = |e: &Expr| match scalar_syntax(e).or_else(|| self.guess_expr_ty(e, scope))? {
            Ty::Bool => Some(Ty::Bool),
            Ty::Str => Some(Ty::Str),
            Ty::Int | Ty::Nat | Ty::Range { .. } => Some(Ty::Int),
            _ => None,
        };
        let types = values.iter().map(|(_, v)| scalar(v)).collect::<Option<Vec<_>>>()?;
        let domains = fields
            .iter()
            .map(|(key, set)| {
                let ty = match &set.kind {
                    ExprKind::NatSet => Ty::Int,
                    ExprKind::IntSet | ExprKind::Infix(InfixOp::Range, _, _) => Ty::Int,
                    ExprKind::BoolSet => Ty::Bool,
                    ExprKind::StrSet => Ty::Str,
                    ExprKind::SetLit(items) => {
                        let first = scalar(items.first()?)?;
                        if !items.iter().all(|v| scalar(v).as_ref() == Some(&first)) {
                            return None;
                        }
                        first
                    }
                    _ => return None,
                };
                Some((key, (set, ty)))
            })
            .collect::<Option<BTreeMap<_, _>>>()?;
        let mut body = String::from("{ ");
        let mut bindings = BTreeMap::new();
        for (i, ((key, value), ty)) in values.iter().zip(&types).enumerate() {
            let local = fresh_local_name(&format!("_field_{i}"), scope);
            let val = self.emit_expr(value, scope, Some(ty));
            body.push_str(&format!("let {local} = {val}; "));
            bindings.insert(key, (local, ty));
        }
        let same_keys = bindings.keys().eq(domains.keys());
        let mut checks = Vec::new();
        for (i, (key, (set, ty))) in domains.into_iter().enumerate() {
            let domain = fresh_local_name(&format!("_domain_{i}"), scope);
            if matches!(set.kind, ExprKind::SetLit(_) | ExprKind::Infix(InfixOp::Range, _, _)) {
                let src = self.emit_expr(set, scope, Some(&Ty::Set(Box::new(ty.clone()))));
                body.push_str(&format!("let {domain} = {src}; "));
            }
            if !same_keys {
                continue;
            }
            let (local, actual) = &bindings[key];
            let check = if **actual != ty {
                "(choose _compatible_field in {false} { false })".to_string()
            } else {
                match set.kind {
                    ExprKind::NatSet => self.nat_membership(local),
                    ExprKind::IntSet | ExprKind::BoolSet | ExprKind::StrSet => continue,
                    _ => format!("{local} in {domain}"),
                }
            };
            checks.push(check);
        }
        if !same_keys {
            checks.push("false".into());
        }
        body.push_str(&if checks.is_empty() { "true".to_string() } else { checks.join(" && ") });
        body.push_str(" }");
        Some(body)
    }

    fn try_emit_structural_membership(
        &mut self,
        lhs: &Expr,
        rhs: &Expr,
        scope: &Scope,
        depth: usize,
    ) -> Option<String> {
        if depth > 12 {
            return None;
        }
        if let ExprKind::Prefix(PrefixOp::Powerset, inner) = &rhs.kind {
            // A sentinel is not a set. Unwrap a present set only after both
            // operands are evaluated; membership does not enumerate subsets.
            if let Some(Ty::Option(item)) = self.guess_expr_ty(lhs, scope)
                && matches!(item.as_ref(), Ty::Set(_))
                && !self.is_structural_set_rhs(inner, None, depth + 1)
            {
                let candidate = self.emit_expr(lhs, scope, None);
                let domain = self.emit_set_value(inner, scope);
                let value = fresh_local_name("_candidate", scope);
                let base = fresh_local_name("_base", scope);
                return Some(format!(
                    "({{ let {value} = {candidate}; let {base} = {domain}; match {value} {{ Some(_set) => _set <= {base}, None => false }} }})"
                ));
            }
            return self.try_emit_structural_subset(lhs, inner, scope, depth);
        }
        let lty = self.guess_expr_ty(lhs, scope).or_else(|| match &lhs.kind {
            ExprKind::TupleLit(items) if items.len() > 1 => self.domain_operand_ty(lhs, scope),
            _ => None,
        });
        if !self.is_structural_set_rhs(rhs, lty.as_ref(), depth) {
            return None;
        }
        let l_str = self.emit_expr(lhs, scope, None);
        let l_recv = wrap_recv(&l_str, lhs);
        Some(self.emit_typed_membership_with_recv(&l_str, &l_recv, lty.as_ref(), rhs, scope, depth))
    }

    fn set_item_matches_ty(&self, item: &Expr, ty: &Ty, scope: &Scope) -> bool {
        let eff_ty = match ty {
            Ty::Alias(a) => self.env.aliases.get(a).unwrap_or(ty),
            other => other,
        };
        match &item.kind {
            ExprKind::Str(s) => match eff_ty {
                Ty::Str => true,
                Ty::Enum(en) => self
                    .env
                    .enums
                    .get(en)
                    .is_some_and(|ed| ed.variants.iter().any(|(raw, _)| raw == s)),
                Ty::Atom(an) => self.env.str_atom_members.get(s).is_some_and(|(at, _)| at == an),
                _ => false,
            },
            ExprKind::Int(_) => eff_ty.is_int_like(),
            ExprKind::Bool(_) => matches!(eff_ty, Ty::Bool),
            ExprKind::Ident(n) => {
                if let Some(at) = self.env.atom_members.get(n) {
                    return matches!(eff_ty, Ty::Atom(an) if an == at);
                }
                if let Some(ci) = self.env.consts.get(n) {
                    return self.same_value_family(&ci.ty, eff_ty);
                }
                if let Some(it_ty) = self.guess_expr_ty(item, scope) {
                    return self.same_value_family(&it_ty, eff_ty);
                }
                false
            }
            _ => self
                .guess_expr_ty(item, scope)
                .is_some_and(|it_ty| self.same_value_family(&it_ty, eff_ty)),
        }
    }

    fn emit_typed_membership_with_recv(
        &mut self,
        lhs_str: &str,
        lhs_recv: &str,
        lhs_ty: Option<&Ty>,
        rhs: &Expr,
        scope: &Scope,
        depth: usize,
    ) -> String {
        if depth > 16 {
            let r = self.emit_set_value(rhs, scope);
            return format!("({lhs_str} in {r})");
        }
        let eff_ty = lhs_ty.map(|t| match t {
            Ty::Alias(a) => self.env.aliases.get(a).unwrap_or(t),
            other => other,
        });

        if let ExprKind::SetFilter { bound, filter } = &rhs.kind
            && self.integer_filter(bound)
            && let [BoundPat::Ident(name)] = bound.pats.as_slice()
            && eff_ty.is_none_or(Ty::is_int_like)
        {
            // Bind the candidate once. A negative integer cannot reach
            // the predicate in a filter over Nat.
            let local = fresh_local_name("_candidate", scope);
            let mut inner = scope.clone();
            inner.locals.insert(name.clone(), local.clone());
            inner.local_tys.insert(name.clone(), Ty::Int);
            let predicate = self.emit_expr(filter, &inner, Some(&Ty::Bool));
            let guard = if matches!(bound.domain.kind, ExprKind::NatSet) {
                format!("{local} >= 0 && ")
            } else {
                String::new()
            };
            return format!("({{ let {local}: Int = {lhs_str}; {guard}({predicate}) }})");
        }

        if let Some(lower) = self.shifted_nat_bound(rhs, Some(scope)) {
            return format!("(({lhs_str}) >= {lower})");
        }

        // A sum with an integer variant tested against `Nat`/`Int`
        // (SwarmKit's `replicas \in Nat`, where `replicas: ReplicasVal`
        // is `VInt` or a model value): only the integer variant can be a
        // member, and the other variants are a false result, not an error.
        if let Some(Ty::Sum(sn)) = eff_ty
            && matches!(&rhs.kind, ExprKind::IntSet | ExprKind::NatSet)
            && let Some(sd) = self.env.sums.get(sn).cloned()
        {
            let int_variants: Vec<_> = sd
                .variants
                .iter()
                .filter(|(_, vt)| vt.is_int_like())
                .collect();
            if int_variants.len() == 1 && int_variants.len() < sd.variants.len() {
                let (ctor, _) = int_variants[0];
                let fq = self.env.format_ctor(sn, ctor);
                let check = if matches!(rhs.kind, ExprKind::NatSet) {
                    self.nat_membership("_sv")
                } else {
                    "true".to_string()
                };
                return format!(
                    "(match {lhs_str} {{ {fq} {{ val: _sv }} => {check}, _ => false }})"
                );
            }
        }

        // 1. Primitive infinite / built-in TLA+ sets.
        // A sentinel-collapsed `Option<Int>` is not an integer: the absent
        // value is outside `Nat`/`Int`, not a member to compare.
        if let Some(Ty::Option(inner)) = eff_ty
            && inner.is_int_like()
            && matches!(&rhs.kind, ExprKind::IntSet | ExprKind::NatSet)
        {
            let local = fresh_local_name("_opt", scope);
            let present = if matches!(rhs.kind, ExprKind::NatSet) {
                self.nat_membership("_opt_v")
            } else {
                "true".to_string()
            };
            return format!(
                "({{ let {local} = {lhs_str}; match {local} {{ Some(_opt_v) => ({present}), None => false }} }})"
            );
        }
        match &rhs.kind {
            ExprKind::IntSet if eff_ty.is_none_or(Ty::is_int_like) => return "true".into(),
            ExprKind::NatSet => {
                if matches!(eff_ty, Some(Ty::Nat)) && !self.configured_nat() {
                    return "true".into();
                }
                return self.nat_membership(lhs_str);
            }
            ExprKind::StrSet if matches!(eff_ty, Some(Ty::Str | Ty::Enum(_))) => {
                return "true".into();
            }
            ExprKind::BoolSet if matches!(eff_ty, Some(Ty::Bool)) => return "true".into(),
            _ => {}
        }

        // 2. Unfold 0-arg named set defs ONLY when their body is structural.
        if let ExprKind::Ident(name) = &rhs.kind
            && let Some(&d) = self.defs.get(name.as_str())
            && d.params.is_empty()
            && self.is_structural_set_rhs(&d.body, lhs_ty, depth + 1)
        {
            return self.emit_typed_membership_with_recv(
                lhs_str,
                lhs_recv,
                lhs_ty,
                &d.body,
                scope,
                depth + 1,
            );
        }

        // Keep the correlation between fields. A union of record sets
        // is a disjunction of whole records, not independent field unions.
        if matches!(eff_ty, Some(Ty::Struct(_)))
            && matches!(rhs.kind, ExprKind::Infix(InfixOp::Cup, _, _))
            && let arms = flatten_cup(rhs)
            && crate::infer::uniform_record_union(&arms).is_some()
        {
            let clauses: Vec<_> = arms
                .iter()
                .map(|arm| {
                    self.emit_typed_membership_with_recv(
                        lhs_str,
                        lhs_recv,
                        lhs_ty,
                        arm,
                        scope,
                        depth + 1,
                    )
                })
                .collect();
            return format!("({})", clauses.join(" || "));
        }
        // 2b. `UNION { S1, S2, ... }`: `x \in UNION { S1, S2 }` <-> `x \in S1 || x \in S2`.
        if let ExprKind::Prefix(PrefixOp::Union, inner) = &rhs.kind
            && let ExprKind::SetLit(items) = &inner.kind
            && !items.is_empty()
        {
            let mut disj = Vec::new();
            for it in items {
                let chk = self.emit_typed_membership_with_recv(
                    lhs_str,
                    lhs_recv,
                    lhs_ty,
                    it,
                    scope,
                    depth + 1,
                );
                if chk == "true" {
                    return "true".into();
                }
                disj.push(chk);
            }
            return if disj.len() == 1 {
                disj.pop().unwrap()
            } else {
                format!("({})", disj.join(" || "))
            };
        }

        // 2c. `UNION { E(y) : y \in D }`: `x \in UNION { E(y) : y \in D }` <-> `exists y in D { x \in E(y) }`!
        if let ExprKind::Prefix(PrefixOp::Union, inner) = &rhs.kind
            && let ExprKind::SetMap { expr: body_set, bounds } = &inner.kind
        {
            let mut inner_scope = scope.clone();
            // The already rendered left operand is outside the set builder's
            // scope. Keep its bindings even when the source names are identical.
            inner_scope.reserved_locals.extend(scope.locals.values().cloned());
            let bs = self.emit_binders_into(bounds, scope, &mut inner_scope);
            let chk = self.emit_typed_membership_with_recv(
                lhs_str,
                lhs_recv,
                lhs_ty,
                body_set,
                &inner_scope,
                depth + 1,
            );
            return format!("(exists {bs} {{ {chk} }})");
        }

        // 2d. Parameterized `UNION { ... : ... }` operator call (including `.cfg` overrides such
        //     as `Seq <- LimitedSeq` where `LimitedSeq(S) == UNION {[1..n -> S] : n \in 1..MaxSeqLen}`).
        if let ExprKind::Apply { callee, args } = &rhs.kind
            && let ExprKind::Ident(f) = &callee.kind
        {
            let eff_f = self.env.cfg_overrides.get(f).map(String::as_str).unwrap_or(f);
            if let Some(&d) = self.defs.get(eff_f)
                && !d.is_recursive
                && d.params.len() == args.len()
                && matches!(
                    &d.body.kind,
                    ExprKind::Prefix(PrefixOp::Union, inner)
                        if matches!(&inner.kind, ExprKind::SetMap { .. })
                )
            {
                let mut smap = HashMap::new();
                for (p, a) in d.params.iter().zip(args) {
                    smap.insert(p.name.clone(), a.clone());
                }
                let inst_body = crate::action::subst_expr(&d.body, &smap);
                return self.emit_typed_membership_with_recv(
                    lhs_str,
                    lhs_recv,
                    lhs_ty,
                    &inst_body,
                    scope,
                    depth + 1,
                );
            }
        }

        // 3. `SUBSET S`: recursive element check when `S` is structural, else `lhs <= S`.
        if let ExprKind::Prefix(PrefixOp::Powerset, inner) = &rhs.kind {
            let el_ty = match eff_ty {
                Some(Ty::Set(et)) => Some(et.as_ref()),
                _ => None,
            };
            if self.is_structural_set_rhs(inner, el_ty, depth + 1) {
                let ev = fresh_local_name("_e", scope);
                let mut inner_scope = scope.clone();
                inner_scope.locals.insert(ev.clone(), ev.clone());
                if let Some(et) = el_ty {
                    inner_scope.local_tys.insert(ev.clone(), et.clone());
                }
                let check = self.emit_typed_membership_with_recv(
                    &ev,
                    &ev,
                    el_ty,
                    inner,
                    &inner_scope,
                    depth + 1,
                );
                return if check == "true" {
                    "true".into()
                } else {
                    format!("(all {ev} in {lhs_str} {{ {check} }})")
                };
            }
            let s_dom = self.emit_set_value(inner, scope);
            let s_dom = self.wrap_subset(inner, scope, el_ty, s_dom);
            return format!("({lhs_str} <= {s_dom})");
        }

        // 4. `FuncSet` `[Dom -> Cod]`: recursively decompose nested maps/records/seqs!
        // TLA+ tuples are functions on 1..Len. Native products have no
        // keys() method. Demand the tuple and both finite sets once before
        // testing their domains, including for an empty tuple.
        if let ExprKind::FuncSet { domain, codomain } = &rhs.kind
            && let Some(len) = match eff_ty {
                Some(Ty::Tuple(items)) => Some(items.len()),
                Some(Ty::Seq(_)) if lhs_str == "[]" => Some(0),
                _ => None,
            }
            && (matches!(codomain.kind, ExprKind::NatSet | ExprKind::IntSet)
                && self.known_empty_set(codomain) == Some(false)
                || !self.is_structural_set_rhs(codomain, None, depth + 1))
        {
            let tuple = fresh_local_name("_tuple", scope);
            let keys = fresh_local_name("_keys", scope);
            let values = fresh_local_name("_values", scope);
            let dom = self.emit_set_value(domain, scope);
            let mut check = String::from("({ ");
            if len > 0 {
                check.push_str(&format!("let {tuple} = {lhs_str}; "));
            }
            check.push_str(&format!("let {keys} = {dom}; "));
            if !matches!(codomain.kind, ExprKind::NatSet | ExprKind::IntSet) {
                let cod = self.emit_set_value(codomain, scope);
                check.push_str(&format!("let {values} = {cod}; "));
            }
            check.push_str(&format!("{keys} == (1..={len})"));
            for i in 0..len {
                let test = match codomain.kind {
                    ExprKind::NatSet => format!("{tuple}.{i} >= 0"),
                    ExprKind::IntSet => format!("{tuple}.{i} >= 0 || {tuple}.{i} < 0"),
                    _ => format!("{tuple}.{i} in {values}"),
                };
                check.push_str(&format!(" && ({test})"));
            }
            check.push_str(" })");
            return check;
        }
        if let ExprKind::FuncSet { domain, codomain } = &rhs.kind
            && let Some(Ty::Seq(et)) = eff_ty
        {
            let keys_match = if let ExprKind::Infix(InfixOp::Range, lo, hi) = &domain.kind
                && matches!(lo.kind, ExprKind::Int(1))
            {
                let hi_s = self.emit_expr(hi, scope, Some(&Ty::Int));
                format!("{lhs_recv}.len() == (if {hi_s} >= 0 {{ {hi_s} }} else {{ 0 }})")
            } else if let ExprKind::Prefix(PrefixOp::Domain, other) = &domain.kind
                && matches!(self.guess_expr_ty(other, scope), Some(Ty::Seq(_)))
            {
                // Both domains start at one. Compare lengths without building sets.
                let other_s = self.emit_expr(other, scope, None);
                let other_recv = wrap_recv(&other_s, other);
                format!("{lhs_recv}.len() == {other_recv}.len()")
            } else {
                let keys = self.emit_set_value(domain, scope);
                format!("(1..={lhs_recv}.len()) == ({keys})")
            };
            let ev = fresh_local_name("_e", scope);
            let mut inner_scope = scope.clone();
            inner_scope.locals.insert(ev.clone(), ev.clone());
            inner_scope.local_tys.insert(ev.clone(), (**et).clone());
            let elem_check = self.emit_typed_membership_with_recv(
                &ev,
                &ev,
                Some(et.as_ref()),
                codomain,
                &inner_scope,
                depth + 1,
            );
            return if elem_check == "true" {
                format!("({keys_match})")
            } else {
                format!("({keys_match} && all {ev} in {lhs_recv}.elements() {{ {elem_check} }})")
            };
        }
        if let ExprKind::FuncSet { domain, codomain } = &rhs.kind
            && !matches!(eff_ty, Some(Ty::Seq(_)))
        {
            let kv = fresh_local_name("_k", scope);
            let k_dom = self.emit_set_value(domain, scope);
            let (kt, vt) = match eff_ty {
                Some(Ty::Map(k, v)) => (Some(k.as_ref()), Some(v.as_ref())),
                _ => (None, None),
            };
            let mut inner_scope = scope.clone();
            inner_scope.locals.insert(kv.clone(), kv.clone());
            if let Some(k) = kt {
                inner_scope.local_tys.insert(kv.clone(), k.clone());
            }
            let val_str = format!("{lhs_recv}[{kv}]");
            let val_check = self.emit_typed_membership_with_recv(
                &val_str,
                &val_str,
                vt,
                codomain,
                &inner_scope,
                depth + 1,
            );
            return if val_check == "true" {
                format!("({lhs_recv}.keys() == {k_dom})")
            } else {
                format!("({lhs_recv}.keys() == {k_dom} && all {kv} in {k_dom} {{ {val_check} }})")
            };
        }

        // 5. `Seq(S)` (when `Seq` is not overridden).
        if let ExprKind::Apply { callee, args } = &rhs.kind
            && matches!(&callee.kind, ExprKind::Ident(n) if n == "Seq")
            && args.len() == 1
            && self.is_builtin_call("Seq")
        {
            if let Some(Ty::Map(kt, vt)) = eff_ty {
                let kv = fresh_local_name("_k", scope);
                let mut inner_scope = scope.clone();
                inner_scope.locals.insert(kv.clone(), kv.clone());
                inner_scope.local_tys.insert(kv.clone(), (**kt).clone());
                let val_str = format!("{lhs_recv}[{kv}]");
                let check = self.emit_typed_membership_with_recv(
                    &val_str,
                    &val_str,
                    Some(vt.as_ref()),
                    &args[0],
                    &inner_scope,
                    depth + 1,
                );
                return if check == "true" {
                    "true".into()
                } else {
                    format!("(all {kv} in {lhs_recv}.keys() {{ {check} }})")
                };
            }
            let ev = fresh_local_name("_e", scope);
            let et = match eff_ty {
                Some(Ty::Seq(e)) => Some(e.as_ref()),
                _ => None,
            };
            let mut inner_scope = scope.clone();
            inner_scope.locals.insert(ev.clone(), ev.clone());
            if let Some(e) = et {
                inner_scope.local_tys.insert(ev.clone(), e.clone());
            }
            let check = self.emit_typed_membership_with_recv(
                &ev,
                &ev,
                et,
                &args[0],
                &inner_scope,
                depth + 1,
            );
            // Even when the element type guarantees membership, evaluating
            // the sequence itself can fail (for example, an invalid index).
            return if check == "true" {
                format!("({lhs_recv}.len() >= 0)")
            } else {
                format!("(all {ev} in {lhs_recv}.elements() {{ {check} }})")
            };
        }

        // 6. `Option<T>`: peel sentinels from `Cup` / `SetLit` and emit `match lhs { None => ..., Some(_ov) => ... }`.
        if let Some(Ty::Option(inner_ty)) = eff_ty {
            let mut has_sentinel = false;
            let mut rest_arms: Vec<Expr> = Vec::new();
            for arm in flatten_cup(rhs) {
                if let ExprKind::SetLit(items) = &arm.kind {
                    let mut non_s = Vec::new();
                    for it in items {
                        if self.is_sentinel_expr(it) {
                            has_sentinel = true;
                        } else {
                            non_s.push(it.clone());
                        }
                    }
                    if !non_s.is_empty() {
                        rest_arms.push(Expr::new(ExprKind::SetLit(non_s), arm.span));
                    }
                } else if self.is_sentinel_expr(arm) {
                    has_sentinel = true;
                } else {
                    rest_arms.push(arm.clone());
                }
            }
            let rhs_is_non_opt = matches!(
                self.guess_expr_ty(rhs, scope),
                Some(Ty::Set(rt)) if !matches!(rt.as_ref(), Ty::Option(_))
            );
            if has_sentinel || rhs_is_non_opt {
                if rest_arms.is_empty() {
                    return format!(
                        "(match {lhs_str} {{ None => {has_sentinel}, Some(_) => false }})"
                    );
                }
                let mut combined = rest_arms.remove(0);
                for a in rest_arms {
                    let sp = combined.span;
                    combined = Expr::new(
                        ExprKind::Infix(InfixOp::Cup, Box::new(combined), Box::new(a)),
                        sp,
                    );
                }
                let ov = fresh_local_name("_ov", scope);
                if has_sentinel
                    && matches!(self.guess_expr_ty(&combined, scope), Some(Ty::Set(t)) if matches!(t.as_ref(), Ty::Option(_)))
                {
                    let rest = self.emit_set_value(&combined, scope);
                    return format!(
                        "(match {lhs_str} {{ None => true, Some({ov}) => (Some({ov}) in {rest}) }})"
                    );
                }
                let mut inner_scope = scope.clone();
                inner_scope.locals.insert(ov.clone(), ov.clone());
                inner_scope.local_tys.insert(ov.clone(), (**inner_ty).clone());
                let inner_check = self.emit_typed_membership_with_recv(
                    &ov,
                    &ov,
                    Some(inner_ty.as_ref()),
                    &combined,
                    &inner_scope,
                    depth + 1,
                );
                return if has_sentinel && inner_check == "true" {
                    "true".into()
                } else {
                    format!(
                        "(match {lhs_str} {{ None => {has_sentinel}, Some({ov}) => {inner_check} }})"
                    )
                };
            }
        }

        // 7. `Sum(sn)`: decompose heterogeneous `Cup` / `SetLit` / single-variant sets per sum variant.
        if let Some(Ty::Sum(sn)) = eff_ty
            && !matches!(
                self.guess_expr_ty(rhs, scope),
                Some(Ty::Set(et)) if matches!(et.as_ref(), Ty::Sum(s) if s == sn)
            )
            && let Some(sd) = self.env.sums.get(sn).cloned()
        {
            // TLC checks these unions from left to right. A record
            // compared with the first integer errors immediately. An
            // integer reaches the record test only if the set missed it.
            let mixed = !self.env.mixed_payloads.is_empty()
                && crate::infer::mixed_payload(rhs).is_some_and(|parts| {
                    self.env.mixed_payloads.contains(&parts)
                        && parts.iter().all(|n| !scope.locals.contains_key(n))
                });
            let mut set_arms: Vec<&Expr> = Vec::new();
            let mut lit_items: Vec<&Expr> = Vec::new();
            for arm in flatten_cup(rhs) {
                if let ExprKind::SetLit(items) = &arm.kind {
                    lit_items.extend(items.iter());
                } else {
                    set_arms.push(arm);
                }
            }
            let mut match_arms = Vec::new();
            for (ctor, vty) in &sd.variants {
                let fq = self.env.format_ctor(sn, ctor);
                if mixed && matches!(vty, Ty::Struct(_)) {
                    match_arms.push(format!("{fq} {{ .. }} => {}", missing_field_value(&Ty::Bool)));
                    continue;
                }
                let sv = fresh_local_name("_sv", scope);
                let mut inner_scope = scope.clone();
                inner_scope.locals.insert(sv.clone(), sv.clone());
                inner_scope.local_tys.insert(sv.clone(), vty.clone());
                let mut disj = Vec::new();
                for &sa in &set_arms {
                    // TLA+ record sets are structural. A literal can be assigned a
                    // different nominal struct with the same fields (e.g. VSR's
                    // GetState and PrepareOK), but every field still has to satisfy
                    // the domain of this arm. A RecordSet has no unique guessed type.
                    let target = match &sa.kind {
                        ExprKind::Ident(name) if !scope.locals.contains_key(name) => self
                            .defs
                            .get(name.as_str())
                            .filter(|d| d.params.is_empty())
                            .map_or(sa, |d| &d.body),
                        _ => sa,
                    };
                    let arm_matches = match (&target.kind, vty) {
                        (ExprKind::RecordSet(_), Ty::Struct(_)) => true,
                        _ => matches!(self.guess_expr_ty(sa, scope),
                            Some(Ty::Set(et)) if self.same_value_family(&et, vty)),
                    };
                    if arm_matches {
                        let chk = self.emit_typed_membership_with_recv(
                            &sv,
                            &sv,
                            Some(vty),
                            sa,
                            &inner_scope,
                            depth + 1,
                        );
                        disj.push(chk);
                    }
                }
                let matched_lits: Vec<&Expr> = lit_items
                    .iter()
                    .copied()
                    .filter(|it| self.set_item_matches_ty(it, vty, scope))
                    .collect();
                if !matched_lits.is_empty() {
                    let rendered: Vec<String> = matched_lits
                        .iter()
                        .map(|it| self.emit_expr(it, &inner_scope, Some(vty)))
                        .collect();
                    if rendered.len() == 1 {
                        disj.push(format!("{sv} == {}", rendered[0]));
                    } else {
                        disj.push(format!("{sv} in {{{}}}", rendered.join(", ")));
                    }
                }
                if mixed && matches!(vty, Ty::Int) {
                    disj.push(format!("({})", missing_field_value(&Ty::Bool)));
                }
                if disj.is_empty() {
                    match_arms.push(format!("{fq} {{ .. }} => false"));
                } else if disj.iter().any(|d| d == "true") {
                    match_arms.push(format!("{fq} {{ .. }} => true"));
                } else {
                    match_arms.push(format!("{fq} {{ val: {sv} }} => {}", disj.join(" || ")));
                }
            }
            return format!("(match {lhs_str} {{ {} }})", match_arms.join(", "));
        }

        // 8. `RecordSet` for `Struct(sn)`: check each field directly instead of materializing all records.
        if let ExprKind::RecordSet(fields) = &rhs.kind
            && let Some(Ty::Struct(sn)) = eff_ty
            && let Some(sd) = self.env.structs.get(sn).cloned()
        {
            // A record must have exactly the specified keys. Even when the keys
            // differ the left operand must still be evaluated.
            if fields.len() != sd.fields.len() {
                return format!("({{ let _record = {lhs_str}; false }})");
            }
            let mut fchecks = Vec::new();
            for (fk, fty) in &sd.fields {
                let Some((_, fset)) = fields.iter().find(|(k, _)| k == fk) else {
                    return format!("({{ let _record = {lhs_str}; false }})");
                };
                let fstr = format!("{lhs_recv}.{}", to_snake(fk));
                let chk = self.emit_typed_membership_with_recv(
                    &fstr,
                    &fstr,
                    Some(fty),
                    fset,
                    scope,
                    depth + 1,
                );
                if chk != "true" {
                    fchecks.push(chk);
                }
            }
            return if fchecks.is_empty() {
                "true".into()
            } else {
                format!("({})", fchecks.join(" && "))
            };
        }

        // 9. `TaggedEnum(tn)`: match each variant against matching `RecordSet` arm(s).
        if let Some(Ty::TaggedEnum(tn)) = eff_ty
            && let Some(te) = self.env.tagged_enums.get(tn).cloned()
            && let Some(arms) = self.resolve_record_set_arms(rhs)
        {
            let defs_owned = self.defs_owned();
            let mut match_arms = Vec::new();
            for variant in &te.variants {
                let fq = self.env.format_ctor(tn, &variant.ctor_name);
                let matching_arm = arms.iter().find(|fs| {
                    let tag_ok =
                        fs.iter().find(|(k, _)| k == &te.tag_field).is_some_and(|(_, td)| {
                            extract_string_set(td, &defs_owned)
                                .is_some_and(|ts| ts.iter().any(|t| t == &variant.tla_tag))
                        });
                    if !tag_ok {
                        return false;
                    }
                    let pkeys: BTreeSet<&str> = fs
                        .iter()
                        .filter(|(k, _)| k != &te.tag_field)
                        .map(|(k, _)| k.as_str())
                        .collect();
                    variant.fields.len() == pkeys.len()
                        && variant.fields.iter().all(|(fk, _)| pkeys.contains(fk.as_str()))
                });
                let Some(fs) = matching_arm else {
                    if variant.fields.is_empty() {
                        match_arms.push(format!("{fq} => false"));
                    } else {
                        match_arms.push(format!("{fq} {{ .. }} => false"));
                    }
                    continue;
                };
                if variant.fields.is_empty() {
                    match_arms.push(format!("{fq} => true"));
                    continue;
                }
                let mut inner_scope = scope.clone();
                let mut pat_fields = Vec::new();
                let mut fchecks = Vec::new();
                for (fk, fty) in &variant.fields {
                    let sp_f = to_snake(fk);
                    let bound_f = fresh_local_name(&sp_f, &inner_scope);
                    inner_scope.locals.insert(bound_f.clone(), bound_f.clone());
                    inner_scope.local_tys.insert(bound_f.clone(), fty.clone());
                    if bound_f == sp_f {
                        pat_fields.push(sp_f);
                    } else {
                        pat_fields.push(format!("{sp_f}: {bound_f}"));
                    }
                    if let Some((_, fset)) = fs.iter().find(|(k, _)| k == fk) {
                        let chk = self.emit_typed_membership_with_recv(
                            &bound_f,
                            &bound_f,
                            Some(fty),
                            fset,
                            &inner_scope,
                            depth + 1,
                        );
                        if chk != "true" {
                            fchecks.push(chk);
                        }
                    }
                }
                if fchecks.is_empty() {
                    match_arms.push(format!("{fq} {{ .. }} => true"));
                } else {
                    match_arms.push(format!(
                        "{fq} {{ {} }} => {}",
                        pat_fields.join(", "),
                        fchecks.join(" && ")
                    ));
                }
            }
            return format!("(match {lhs_str} {{ {} }})", match_arms.join(", "));
        }

        // 10. Fallback: standard set membership `lhs in rhs`.
        let r = if let Some(lt) = lhs_ty
            && (matches!(
                rhs.kind,
                ExprKind::SetLit(_) | ExprKind::If { .. } | ExprKind::Case { .. }
            ) || (matches!(lt, Ty::Sum(_))
                && matches!(rhs.kind, ExprKind::Infix(InfixOp::Cup, _, _))))
        {
            self.emit_expr(rhs, scope, Some(&Ty::Set(Box::new(lt.clone()))))
        } else {
            self.emit_set_value(rhs, scope)
        };
        format!("({lhs_str} in {r})")
    }

    fn emit_fn(
        &mut self,
        def: &OpDef,
        sig: &crate::infer::OpSig,
        is_method: bool,
        guard_name: Option<&str>,
        out: &mut String,
    ) {
        // `[n \in Nat |-> e]` is a recursive function, not a map. TLC applies
        // it at concrete indices and never enumerates Nat. Do that only when
        // every use is an application, and only when no finite override exists.
        if guard_name.is_none() && self.emit_applied_nat_function(def, sig, is_method, out) {
            return;
        }
        let fname = guard_name.unwrap_or(&self.op_names[&def.name]).to_owned();
        let mut scope = Scope::new(is_method);
        let mut param_strs = Vec::new();
        if is_method {
            param_strs.push("self".to_string());
        }
        for (pname, pty) in &sig.params {
            let sp = fresh_local_name(pname, &scope);
            scope.locals.insert(pname.clone(), sp.clone());
            scope.local_tys.insert(pname.clone(), pty.clone());
            param_strs.push(format!("{sp}: {}", pty.render()));
        }
        let body = if guard_name.is_some() {
            self.emit_guard_value(&def.body, &scope)
        } else {
            self.emit_expr(&def.body, &scope, Some(&sig.ret))
        };
        let indent = if is_method { "    " } else { "" };
        out.push_str(&format!(
            "{indent}fn {fname}({}) -> {} {{\n{indent}    {body}\n{indent}}}\n\n",
            param_strs.join(", "),
            sig.ret.render()
        ));
    }

    fn emit_step_prop_fn(&mut self, def: &OpDef, out: &mut String) {
        let fname = self.op_names[&def.name].clone();
        let unwrapped = match &def.body.kind {
            ExprKind::ConjList(xs) if xs.len() == 1 => &xs[0],
            ExprKind::DisjList(xs) if xs.len() == 1 => &xs[0],
            _ => &def.body,
        };
        let (mut inner, stutter_vars, no_stutter) = match &unwrapped.kind {
            ExprKind::Prefix(PrefixOp::Always, boxed) => match &boxed.kind {
                ExprKind::Stutter { action, vars, no_stutter } => {
                    (action.as_ref(), Some(vars.as_ref()), *no_stutter)
                }
                _ => (unwrapped, None, false),
            },
            _ => (unwrapped, None, false),
        };
        // If `[][ConstantCount]_vars` calls a zero-arg step predicate (classified as `is_action`),
        // inline its body directly into `fn(self, next: State) -> Bool`!
        if let ExprKind::Ident(n) = &inner.kind
            && let Some(sub) = self.defs.get(n.as_str())
            && sub.params.is_empty()
        {
            inner = &sub.body;
        }
        let inlined = self.inline_step_action(inner, 12);
        let mut scope = Scope::new(true);
        scope.in_step_prop = true;
        let mut body = self.emit_expr(&inlined, &scope, Some(&Ty::Bool));
        // `[A]_v` means `A \/ (v' = v)` (crucial when `v` is a subset of state vars like
        // `[][decision = none]_<<decision>>` in SimplifiedFastPaxos!); `<A>_v` means `A /\ (v' # v)`!
        if let Some(vars_e) = stutter_vars {
            let view = self.view_expr(vars_e, &scope);
            if !self.full_state_view(view, &scope) {
                let current = self.emit_view(view, &Scope::new(true));
                let next = current.replace("self.", "next.");
                let (join, cmp) = if no_stutter { ("&&", "!=") } else { ("||", "==") };
                let next = group_compound(view, next);
                let current = group_compound(view, current);
                body = format!("({body}) {join} ({next} {cmp} {current})");
            }
        }
        out.push_str(&format!(
            "    fn {fname}(self, next: State) -> Bool {{\n        {body}\n    }}\n\n"
        ));
    }

    fn emit_temporal_fn(&mut self, def: &OpDef, out: &mut String) {
        let fname = self.op_names[&def.name].clone();
        // The configured behavior already satisfies the specification.
        // Its premise need not (and for fairness cannot) be reconstructed
        // as an independent subformula of the theorem.
        let body = match &def.body.kind {
            ExprKind::Infix(InfixOp::Implies, _, conclusion)
                if def.is_theorem && self.cfg.properties.contains(&def.name) =>
            {
                conclusion.as_ref()
            }
            _ => &def.body,
        };
        let mut body = self.emit_temporal_expr(body);
        if self.cfg.properties.contains(&def.name) {
            // A state predicate G leaves all primed values free. Emitting G
            // as a State update would copy every field, making <<G>>_v
            // disabled forever. Check the actual temporal assumption F => P
            // instead, alongside any ordinary model fairness constraints.
            for f in self.spec.fairness.clone().into_iter().rev() {
                if !self.needs_fairness_formula(&f) {
                    continue;
                }
                let assumption = self.emit_guard_assumption(f);
                body = format!("({assumption}) ==> ({body})");
            }
        }
        out.push_str(&format!("    fn {fname}() -> Temporal {{\n        {body}\n    }}\n\n"));
    }

    fn emit_temporal_expr(&mut self, expr: &Expr) -> String {
        self.emit_temporal_expr_in(expr, &Scope::new(false))
    }

    /// A subformula can use a temporal operator indirectly, e.g. ~Waiting
    /// where Waiting names a box. Treating it as a state predicate would
    /// call an ordinary State method instead of expanding the formula.
    fn temporal_operand(&self, expr: &Expr) -> bool {
        if expr_has_temporal(expr) {
            return true;
        }
        let mut refs = HashSet::new();
        free_idents(expr, &mut refs);
        refs.iter().any(|n| self.env.ops.get(n).is_some_and(|op| op.is_temporal || op.is_step_prop))
    }

    /// Recognize a conservative safety fragment, following named temporal
    /// definitions. On uncertainty keep the implication, including for
    /// negated boxes and for temporal names hidden inside other operators.
    fn box_safety(&self, expr: &Expr, depth: usize) -> bool {
        if depth > 32 {
            return false;
        }
        let safe = |e: &Expr| self.box_safety(e, depth + 1);
        match &expr.kind {
            ExprKind::Ident(n) if self.env.ops.get(n).is_some_and(|op| op.is_step_prop) => true,
            ExprKind::Ident(n) if self.env.ops.get(n).is_some_and(|op| op.is_temporal) => {
                self.defs.get(n.as_str()).is_some_and(|d| d.params.is_empty() && safe(&d.body))
            }
            ExprKind::Prefix(PrefixOp::Always, p) => safe(p),
            ExprKind::ConjList(ps) => ps.iter().all(safe),
            ExprKind::Infix(InfixOp::And, p, q) => safe(p) && safe(q),
            ExprKind::Stutter { .. } => true,
            _ => !self.temporal_operand(expr),
        }
    }

    /// Specifying Systems §16.2.4 requires the prefix test and implication
    /// on the actual behavior. A safety consequent makes the latter redundant
    /// (tlaWhilePlus_of_safety). Each conjunct can be universally quantified
    /// separately, keeping guarantees at the root of the quantified body.
    fn emit_while_plus(
        &mut self,
        a: &Expr,
        b: &Expr,
        tscope: &Scope,
        universal: Option<&str>,
    ) -> String {
        let bind = |body: String| match universal {
            Some(vars) => format!("forall_var {vars} {{ {body} }}"),
            None => body,
        };
        let lhs = self.emit_temporal_arg_in(a, tscope);
        let rhs = self.emit_temporal_arg_in(b, tscope);
        let prefix = bind(format!("guarantees({lhs}, {rhs})"));
        if expr_has_temporal_ext(a, &self.defs, 0) || expr_has_temporal_ext(b, &self.defs, 0) {
            // The checker rejects nested extended operators. Avoid
            // duplicating both operands recursively during emission.
            self.unsupported_errors.push(
                "nested guarantees or temporal quantifiers inside -+-> are unsupported".into(),
            );
            return prefix;
        }
        if self.box_safety(b, 0) {
            return prefix;
        }
        let implication = bind(format!("(({lhs}) ==> ({rhs}))"));
        format!("({prefix} && {implication})")
    }

    // Prove a constant result without executing user code. In particular,
    // an empty existential never demands its body. A quantified FALSE
    // still demands its domain, which may itself be partial.
    fn temporal_constant(&self, expr: &Expr, scope: &Scope) -> Option<bool> {
        match &expr.kind {
            ExprKind::Bool(value) => Some(*value),
            ExprKind::Infix(op @ (InfixOp::And | InfixOp::Or | InfixOp::Implies), left, right) => {
                let value = self.temporal_constant(left, scope)?;
                match (op, value) {
                    (InfixOp::And, false) => Some(false),
                    (InfixOp::Or, true) | (InfixOp::Implies, false) => Some(true),
                    _ => self.temporal_constant(right, scope),
                }
            }
            ExprKind::Infix(op @ (InfixOp::Eq | InfixOp::Neq), a, b) => {
                let equal = match (&a.kind, &b.kind) {
                    (ExprKind::Int(x), ExprKind::Int(y)) => x == y,
                    (ExprKind::Bool(x), ExprKind::Bool(y)) => x == y,
                    _ => return None,
                };
                Some(equal == matches!(op, InfixOp::Eq))
            }
            ExprKind::If { cond, then_br, else_br } => {
                let branch = if self.temporal_constant(cond, scope)? { then_br } else { else_br };
                self.temporal_constant(branch, scope)
            }
            ExprKind::Quant { kind, bounds, body } if bounds.len() == 1 => {
                let domain = &bounds[0].domain;
                let all = *kind == QuantKind::Forall;
                if self.empty_temporal_domain(domain, scope) {
                    return Some(all);
                }
                if matches!(domain.kind, ExprKind::SetLit(_) | ExprKind::BoolSet)
                    && bounds[0].pats.iter().all(|p| matches!(p, BoundPat::Ident(_)))
                    && self.known_empty_set(domain) == Some(false)
                    && let ExprKind::Bool(value) = body.kind
                {
                    return Some(value);
                }
                None
            }
            _ => None,
        }
    }

    fn empty_temporal_domain(&self, domain: &Expr, scope: &Scope) -> bool {
        let domain = match &domain.kind {
            ExprKind::Ident(n)
                if !scope.locals.contains_key(n)
                    && !scope.temporal_vars.contains_key(n)
                    && !self.env.cfg_overrides.contains_key(n)
                    && !self.cfg.constants.iter().any(|c| c.name == *n)
                    && let Some(def) = self.defs.get(n.as_str())
                    && def.params.is_empty() =>
            {
                &def.body
            }
            _ => domain,
        };
        if let ExprKind::Infix(InfixOp::SetMinus, left, right) = &domain.kind
            && let (ExprKind::SetLit(xs), ExprKind::SetLit(ys)) = (&left.kind, &right.kind)
        {
            // Structural equality alone would drop errors in expressions
            // such as {1 \div x} \ {1 \div x}.
            let Some(ys) = ys
                .iter()
                .map(|y| match y.kind {
                    ExprKind::Int(n) => Some(n),
                    _ => None,
                })
                .collect::<Option<HashSet<_>>>()
            else {
                return false;
            };
            return xs.iter().all(|x| matches!(x.kind, ExprKind::Int(n) if ys.contains(&n)));
        }
        self.known_empty_set(domain) == Some(true)
    }

    // TLC can postpone an eventuality while checking whether its
    // response already holds. In contrast, it still evaluates P in
    // P ~> Q and []P ~> Q even if Q holds everywhere.
    fn deferred_trigger(&self, expr: &Expr, depth: usize) -> bool {
        if depth > 16 {
            return false;
        }
        match &expr.kind {
            ExprKind::Prefix(PrefixOp::Eventually, _) | ExprKind::Infix(InfixOp::LeadsTo, _, _) => {
                true
            }
            ExprKind::Prefix(PrefixOp::Always, body)
            | ExprKind::Quant { body, .. }
            | ExprKind::Infix(InfixOp::Implies, _, body) => self.deferred_trigger(body, depth + 1),
            ExprKind::Ident(n) if self.env.ops.get(n).is_some_and(|op| op.is_temporal) => self
                .defs
                .get(n.as_str())
                .is_some_and(|d| d.params.is_empty() && self.deferred_trigger(&d.body, depth + 1)),
            _ => false,
        }
    }

    // A witness against A ~> Q has A true at some time and Q false
    // from then on. For state-only Q, every future state atom of A
    // can be guarded by !Q without changing any such witness.
    fn emit_trigger(&mut self, trigger: &Expr, response: &Expr, scope: &Scope) -> String {
        if !matches!(response.kind, ExprKind::Bool(false))
            && self.deferred_trigger(trigger, 0)
            && !self.temporal_operand(response)
            && !self.is_step_pred_expr(response)
            && !expr_has_temporal_ext(trigger, &self.defs, 0)
        {
            let q = self.state_pred_body(response, scope);
            return self.emit_temporal_arg_in(trigger, &scope.on_suffix(format!("!({q})")));
        }
        self.emit_temporal_arg_in(trigger, scope)
    }

    // A counterexample to []G => B or []G ~> B requires G throughout
    // the suffix starting at the trigger. Every future state predicate
    // of B therefore keeps its value on that suffix. Outside it, avoid
    // evaluating partial predicates. A plain G ~> B has no such guard.
    fn emit_response(&mut self, trigger: &Expr, response: &Expr, scope: &Scope) -> String {
        if let ExprKind::Prefix(PrefixOp::Always, g) = &trigger.kind
            && !self.temporal_operand(g)
            && !self.is_step_pred_expr(g)
            && !expr_has_temporal_ext(response, &self.defs, 0)
        {
            let guard = self.state_pred_body(g, scope);
            return self.emit_temporal_arg_in(response, &scope.on_suffix(guard));
        }
        self.emit_temporal_arg_in(response, scope)
    }

    // TLC translates both arms of a state-dependent IF when building
    // a liveness obligation. Closed Boolean arms are evaluated at that
    // point. A state-dependent arm must remain lazy (FuzzTLA tlc-025).
    fn eventual_state_if(&mut self, expr: &Expr, scope: &Scope) -> Option<String> {
        let ExprKind::If { cond, then_br, else_br } = &expr.kind else {
            return None;
        };
        // A bound variable may already have a constant value in TLC.
        // Leave that case to the normal short-circuiting translation.
        if !scope.locals.is_empty()
            || !scope.temporal_vars.is_empty()
            || self.temporal_operand(expr)
            || self.is_step_pred_expr(expr)
        {
            return None;
        }
        let depends_on_state = |e: &Expr| {
            let mut names = HashSet::new();
            free_idents(e, &mut names);
            names.iter().any(|n| {
                self.var_set.contains(n.as_str())
                    || self.env.ops.get(n).is_some_and(|op| op.uses_state)
            })
        };
        if !depends_on_state(cond) || self.temporal_constant(cond, scope).is_some() {
            return None;
        }
        let lift = |arm: &Expr| !matches!(arm.kind, ExprKind::Bool(_)) && !depends_on_state(arm);
        let (lift_then, lift_else) = (lift(then_br), lift(else_br));
        if !lift_then && !lift_else {
            return None;
        }
        let mut bindings = String::new();
        let mut arm = |value: &Expr, name: &str, lift: bool| {
            let body = self.state_pred_body(value, scope);
            if !lift {
                return body;
            }
            let local = fresh_local_name(name, scope);
            bindings.push_str(&format!("let {local} = {body}; "));
            local
        };
        let t = arm(then_br, "_then_value", lift_then);
        let e = arm(else_br, "_else_value", lift_else);
        let c = self.state_pred_body(cond, scope);
        let body =
            scope.guard_predicate(format!("{{ {bindings}if ({c}) {{ {t} }} else {{ {e} }} }}"));
        Some(format!("fn(st: State) {{ {body} }}"))
    }

    fn emit_temporal_expr_in(&mut self, expr: &Expr, tscope: &Scope) -> String {
        match &expr.kind {
            // A value LET can wrap a temporal body under negation or a
            // temporal operator. Expand it before deciding what belongs in
            // the per-state predicate, preserving lexical capture and demand.
            ExprKind::Let { defs, body }
                if defs.iter().all(|d| d.params.is_empty()) && expr_has_temporal(body) =>
            {
                let mut bindings = HashMap::new();
                for def in defs {
                    let value = subst_expr(&def.body, &bindings);
                    bindings.insert(def.name.clone(), value);
                }
                self.emit_temporal_expr_in(&subst_expr(body, &bindings), tscope)
            }
            ExprKind::Infix(InfixOp::LeadsTo, a, b) => {
                // There is no pending obligation if the trigger is impossible.
                if self.temporal_constant(a, tscope) == Some(false) {
                    return "always(fn(st: State) { true })".into();
                }
                let lhs = self.emit_trigger(a, b, tscope);
                // P ~> FALSE is !<>P. This keeps the temporal verdict and
                // avoids a new tableau branch for <>FALSE at every nesting.
                if self.opts.optimize && matches!(b.kind, ExprKind::Bool(false)) {
                    return format!("(!eventually({lhs}))");
                }
                let rhs = self.emit_response(a, b, tscope);
                format!("leads_to({lhs}, {rhs})")
            }
            ExprKind::Infix(InfixOp::Guarantees, a, b) => self.emit_while_plus(a, b, tscope, None),
            ExprKind::TemporalQuant { kind, vars, body } => {
                self.emit_temporal_quant(*kind, vars, body, expr.span, tscope)
            }
            ExprKind::Prefix(PrefixOp::Always, inner) => {
                let arg = if let ExprKind::Stutter { no_stutter, action, vars } = &inner.kind {
                    self.emit_step_temporal_arg_in(action, vars, *no_stutter, tscope)
                } else if !expr_has_temporal(inner) && self.is_step_pred_expr(inner) {
                    self.emit_step_pred_arg_in(inner, tscope)
                } else {
                    self.emit_temporal_arg_in(inner, tscope)
                };
                format!("always({arg})")
            }
            ExprKind::Prefix(PrefixOp::Eventually, inner) => {
                let arg = if let Some(arg) = self.eventual_state_if(inner, tscope) {
                    arg
                } else if let ExprKind::Stutter { no_stutter, action, vars } = &inner.kind {
                    self.emit_step_temporal_arg_in(action, vars, *no_stutter, tscope)
                } else if !expr_has_temporal(inner) && self.is_step_pred_expr(inner) {
                    self.emit_step_pred_arg_in(inner, tscope)
                } else {
                    self.emit_temporal_arg_in(inner, tscope)
                };
                format!("eventually({arg})")
            }
            ExprKind::Prefix(PrefixOp::Not, inner) => {
                format!("!({})", self.emit_temporal_arg_in(inner, tscope))
            }
            ExprKind::Quant { kind, bounds, body } => {
                if let Some(value) = self.temporal_constant(expr, tscope) {
                    return format!("fn(st: State) {{ {value} }}");
                }
                let kw = match kind {
                    QuantKind::Forall => "all",
                    QuantKind::Exists => "exists",
                };
                let mut inner_scope = tscope.clone();
                let bs = self.emit_binders_into(bounds, tscope, &mut inner_scope);
                let inner = self.emit_temporal_arg_in(body, &inner_scope);
                format!("{kw} {bs} {{ {inner} }}")
            }
            ExprKind::If { cond, then_br, else_br } => {
                if let Some(value) = self.temporal_constant(cond, tscope) {
                    return self
                        .emit_temporal_arg_in(if value { then_br } else { else_br }, tscope);
                }
                let c_pos = self.emit_state_pred_arg_in(cond, tscope);
                let c_neg = if c_pos.starts_with("fn(st: State) {") {
                    let body = tscope.guard_predicate(self.state_pred_body(cond, tscope));
                    format!("fn(st: State) {{ !({body}) }}")
                } else {
                    format!("!{c_pos}")
                };
                let t = self.emit_temporal_expr_in(then_br, tscope);
                let e = self.emit_temporal_expr_in(else_br, tscope);
                format!("({c_pos} ==> {t}) && ({c_neg} ==> {e})")
            }
            ExprKind::ConjList(cs)
                if cs.first().and_then(|e| self.temporal_constant(e, tscope)) == Some(false) =>
            {
                "fn(st: State) { false }".into()
            }
            ExprKind::DisjList(ds)
                if ds.first().and_then(|e| self.temporal_constant(e, tscope)) == Some(true) =>
            {
                "fn(st: State) { true }".into()
            }
            ExprKind::ConjList(cs) => cs
                .iter()
                .map(|c| {
                    let s = self.emit_temporal_arg_in(c, tscope);
                    if matches!(
                        c.kind,
                        ExprKind::DisjList(_)
                            | ExprKind::Infix(InfixOp::Or | InfixOp::Implies | InfixOp::Iff, _, _)
                    ) {
                        format!("({s})")
                    } else {
                        s
                    }
                })
                .collect::<Vec<_>>()
                .join(" && "),
            ExprKind::DisjList(ds) => ds
                .iter()
                .map(|d| {
                    let s = self.emit_temporal_arg_in(d, tscope);
                    if matches!(d.kind, ExprKind::Infix(InfixOp::Implies | InfixOp::Iff, _, _)) {
                        format!("({s})")
                    } else {
                        s
                    }
                })
                .collect::<Vec<_>>()
                .join(" || "),
            ExprKind::Infix(InfixOp::And, a, b) => {
                if self.temporal_constant(a, tscope) == Some(false) {
                    return "fn(st: State) { false }".into();
                }
                let la = self.emit_temporal_arg_in(a, tscope);
                let lb = self.emit_temporal_arg_in(b, tscope);
                let la = if matches!(
                    a.kind,
                    ExprKind::DisjList(_)
                        | ExprKind::Infix(InfixOp::Or | InfixOp::Implies | InfixOp::Iff, _, _)
                ) {
                    format!("({la})")
                } else {
                    la
                };
                let lb = if matches!(
                    b.kind,
                    ExprKind::DisjList(_)
                        | ExprKind::Infix(InfixOp::Or | InfixOp::Implies | InfixOp::Iff, _, _)
                ) {
                    format!("({lb})")
                } else {
                    lb
                };
                format!("{la} && {lb}")
            }
            ExprKind::Infix(InfixOp::Or, a, b) => {
                if self.temporal_constant(a, tscope) == Some(true) {
                    return "fn(st: State) { true }".into();
                }
                let la = self.emit_temporal_arg_in(a, tscope);
                let lb = self.emit_temporal_arg_in(b, tscope);
                let la = if matches!(a.kind, ExprKind::Infix(InfixOp::Implies | InfixOp::Iff, _, _))
                {
                    format!("({la})")
                } else {
                    la
                };
                let lb = if matches!(b.kind, ExprKind::Infix(InfixOp::Implies | InfixOp::Iff, _, _))
                {
                    format!("({lb})")
                } else {
                    lb
                };
                format!("{la} || {lb}")
            }
            ExprKind::Infix(InfixOp::Implies, a, b) => {
                if self.temporal_constant(a, tscope) == Some(false) {
                    return "fn(st: State) { true }".into();
                }
                let la = self.emit_temporal_arg_in(a, tscope);
                let lb = self.emit_response(a, b, tscope);
                let la = if matches!(a.kind, ExprKind::Infix(InfixOp::Implies, _, _)) {
                    format!("({la})")
                } else {
                    la
                };
                format!("{la} ==> {lb}")
            }
            ExprKind::Infix(InfixOp::Iff, a, b) => {
                let la = self.emit_temporal_arg_in(a, tscope);
                let lb = self.emit_temporal_arg_in(b, tscope);
                format!("(({la}) ==> ({lb})) && (({lb}) ==> ({la}))")
            }
            ExprKind::Stutter { no_stutter, action, vars } => {
                self.emit_step_temporal_arg_in(action, vars, *no_stutter, tscope)
            }
            ExprKind::Fairness { strong, vars, action, shadowed, instance_guard } => {
                let direct = shadowed.is_empty() && instance_guard.is_none();
                let captured = Self::view_captures_binder(vars, tscope);
                let kw = if *strong { "strongly_fair" } else { "weakly_fair" };
                if direct
                    && !captured
                    && let ExprKind::Ident(n) = &action.kind
                    && let Some(sp) = self.op_names.get(n)
                    && self.env.ops.get(n).is_some_and(|s| s.is_action)
                    && self.spec.next_op.as_deref() == Some(n.as_str())
                {
                    let action = format!("State::{sp}");
                    let changes = self.fairness_changes(vars, tscope);
                    format!("{kw}({action}{changes})")
                } else {
                    let expanded = self.inline_step_action(action, 8);
                    let mut scope = tscope.clone();
                    scope.in_state_method = true;
                    scope.in_step_prop = false;
                    // ENABLED <<A>>_v needs a successor of A that changes v.
                    // Use the same action and projection for both enabledness
                    // and taken edges, including for actions other than Next.
                    if direct
                        && !captured
                        && tscope.temporal_vars.is_empty()
                        && self.complete_fair_action(&expanded)
                    {
                        return self.inline_fairness(kw, &expanded, vars, &scope);
                    }
                    // Abstract actions can leave state fields unconstrained.
                    // A State update would silently copy them from the source.
                    let view = self.view_expr(vars, tscope);
                    let mut guard_body = if let Some(guard) = instance_guard {
                        replace_standalone_self(&self.explicit_enabled(guard, &scope))
                    } else if !shadowed.is_empty()
                        || (captured
                            && tscope.temporal_vars.is_empty()
                            && self.complete_fair_action(&expanded))
                        || self.projected_action(&expanded, view, tscope)
                    {
                        let changing = Expr::new(
                            ExprKind::Stutter {
                                no_stutter: true,
                                action: Box::new(expanded.clone()),
                                vars: vars.clone(),
                            },
                            action.span,
                        );
                        replace_standalone_self(
                            &self.enabled_in_instance(&changing, &scope, shadowed),
                        )
                    } else if direct
                        && tscope.temporal_vars.is_empty()
                        && self.is_step_pred_expr(&expanded)
                        && self.bare_fair_view(view, tscope)
                    {
                        replace_standalone_self(&self.enabled_search(
                            &expanded,
                            &scope,
                            &[],
                            Some(view),
                        ))
                    } else {
                        self.emit_enabled_body(&expanded, &scope, true)
                    };
                    if direct && self.constant_fair_view(view, tscope) {
                        // A fixed view can never change. Keep the left guard
                        // and evaluate the view only when it is demanded.
                        let value = replace_standalone_self(&self.emit_view(view, &scope));
                        guard_body = format!("({guard_body}) && (({value}) != ({value}))");
                    }
                    let guard_str = format!("fn(st: State) {{ {guard_body} }}");
                    if *strong {
                        // Strong fairness has an independent recurring-action
                        // obligation. TLC checks its projection on the edge
                        // before evaluating the action (Liveness, LNAction).
                        let (step, changed) = self.temporal_step_parts(action, vars, true, tscope);
                        let step_str =
                            format!("fn(_s: State, _t: State) {{ ({changed}) && {step} }}");
                        format!(
                            "(always(eventually({guard_str})) ==> always(eventually({step_str})))"
                        )
                    } else {
                        // Weak fairness can discharge a disabled edge without
                        // evaluating its (possibly partial) projection.
                        let step_str = self.emit_step_temporal_arg_in(action, vars, true, tscope);
                        format!(
                            "(eventually(always({guard_str})) ==> always(eventually({step_str})))"
                        )
                    }
                }
            }
            ExprKind::Ident(n) => {
                // Inline referenced temporal formulas (e.g. `Refinement == Abstract_Spec`).
                if let Some(&sub) = self.defs.get(n.as_str())
                    && sub.params.is_empty()
                    && self.env.ops.get(n).is_some_and(|s| s.is_temporal)
                {
                    return self.emit_temporal_expr_in(&sub.body, tscope);
                }
                self.emit_state_pred_arg_in(expr, tscope)
            }
            // PROPERTY starts at the initial instant. Only an explicit
            // box extends the predicate to every later state.
            _ => self.emit_state_pred_arg_in(expr, tscope),
        }
    }

    fn emit_temporal_quant(
        &mut self,
        kind: QuantKind,
        vars: &[String],
        body: &Expr,
        span: Span,
        tscope: &Scope,
    ) -> String {
        let kw = match kind {
            QuantKind::Exists => "exists_var",
            QuantKind::Forall => "forall_var",
        };
        let mut inner_scope = tscope.clone();
        let mut binders: Vec<String> = Vec::with_capacity(vars.len());
        // Track exact bound domains per variable so redundant `v \in D` / `[](v' \in D)` guards
        // emitted by untyped TLA+ (and by our TLA+ exporter) can be stripped cleanly.
        let mut bound_domains: HashMap<String, (Option<Ty>, Option<Expr>)> = HashMap::new();

        for v in vars {
            let sp_v = fresh_local_name(v, &inner_scope);
            let inferred_ty = self.env.temporal_var_tys.get(&(span.start, v.clone())).cloned();
            let explicit_set = self.find_temporal_var_const_set(body, v, &inner_scope);

            let (binder_str, effective_ty, matched_set) = if let Some(ty) =
                inferred_ty.as_ref().filter(|t| t.is_finite_type(self.env))
            {
                (format!("{sp_v}: {}", ty.render()), ty.clone(), explicit_set)
            } else if let Some(dom_expr) = explicit_set {
                let dom_s = self.emit_set_value(&dom_expr, &inner_scope);
                let elem_ty = inferred_ty
                    .clone()
                    .filter(|t| !matches!(t, Ty::Var(_) | Ty::Unknown(_)))
                    .or_else(|| match self.guess_expr_ty(&dom_expr, &inner_scope) {
                        Some(Ty::Set(e)) => Some(*e),
                        _ => None,
                    })
                    .unwrap_or(Ty::Int);
                (format!("{sp_v} in {dom_s}"), elem_ty, Some(dom_expr))
            } else if matches!(inferred_ty, Some(Ty::Int | Ty::Nat))
                && let Some(ov) =
                    self.env.nat_override.as_ref().filter(|t| t.is_finite_type(self.env))
            {
                (format!("{sp_v}: {}", ov.render()), ov.clone(), None)
            } else {
                self.diagnostics.push(Diagnostic {
                        message: format!(
                            "could not infer a finite domain for temporal variable `{v}`; replace the placeholder type with a finite type or set domain"
                        ),
                        span: Some(span),
                    });
                if matches!(inferred_ty, Some(Ty::Int | Ty::Nat)) {
                    (
                        format!(
                            "{sp_v}: Int /* TODO(migrate): specify finite domain for temporal var `{v}` */"
                        ),
                        Ty::Int,
                        None,
                    )
                } else {
                    (
                        format!(
                            "{sp_v}: Bool /* TODO(migrate): specify finite domain for temporal var `{v}` */"
                        ),
                        Ty::Bool,
                        None,
                    )
                }
            };

            bound_domains.insert(
                v.clone(),
                (inferred_ty.filter(|t| t.is_finite_type(self.env)), matched_set),
            );
            inner_scope.locals.insert(v.clone(), sp_v.clone());
            inner_scope.temporal_vars.insert(v.clone(), sp_v);
            inner_scope.local_tys.insert(v.clone(), effective_ty);
            binders.push(binder_str);
        }

        let stripped = self.strip_redundant_temporal_guards(kind, body, &bound_domains);
        let vars = binders.join(", ");
        if kind == QuantKind::Forall
            && let ExprKind::Infix(InfixOp::Guarantees, a, b) = &stripped.kind
        {
            return self.emit_while_plus(a, b, &inner_scope, Some(&vars));
        }
        let inner = self.emit_temporal_arg_in(&stripped, &inner_scope);
        format!("{kw} {vars} {{ {inner} }}")
    }

    /// Find an explicit constant finite set domain `v \in S` (or `v' \in S`) for temporal var `v`
    /// inside `body`, suitable for emitting `v in S` when `S` isn't a named Spock type.
    fn find_temporal_var_const_set(&self, expr: &Expr, var: &str, scope: &Scope) -> Option<Expr> {
        fn is_const_finite_set(
            e: &Expr,
            var_set: &HashSet<&str>,
            scope: &Scope,
            bound_var: &str,
        ) -> bool {
            let mut ids = HashSet::new();
            free_idents(e, &mut ids);
            if ids.contains(bound_var)
                || ids
                    .iter()
                    .any(|id| var_set.contains(id.as_str()) || scope.temporal_vars.contains_key(id))
            {
                return false;
            }
            matches!(
                e.kind,
                ExprKind::SetLit(_)
                    | ExprKind::BoolSet
                    | ExprKind::Infix(InfixOp::Range, _, _)
                    | ExprKind::Ident(_)
            )
        }
        match &expr.kind {
            ExprKind::Infix(InfixOp::In, lhs, rhs) => {
                let matches_var = match &lhs.kind {
                    ExprKind::Ident(n) => n == var,
                    ExprKind::Postfix(PostfixOp::Prime, inner) => {
                        matches!(&inner.kind, ExprKind::Ident(n) if n == var)
                    }
                    _ => false,
                };
                if matches_var && is_const_finite_set(rhs, &self.var_set, scope, var) {
                    return Some((**rhs).clone());
                }
                None
            }
            ExprKind::Infix(InfixOp::And | InfixOp::Implies, a, b) => self
                .find_temporal_var_const_set(a, var, scope)
                .or_else(|| self.find_temporal_var_const_set(b, var, scope)),
            ExprKind::ConjList(xs) => {
                xs.iter().find_map(|x| self.find_temporal_var_const_set(x, var, scope))
            }
            ExprKind::Prefix(PrefixOp::Always, inner) => {
                self.find_temporal_var_const_set(inner, var, scope)
            }
            _ => None,
        }
    }

    /// Strip redundant domain-membership guards (`v \in D` and `[](v' \in D)`) from the top level
    /// of a temporal quantifier body when `v` is already statically bound to the exact domain `D`.
    fn strip_redundant_temporal_guards(
        &self,
        kind: QuantKind,
        body: &Expr,
        bound_domains: &HashMap<String, (Option<Ty>, Option<Expr>)>,
    ) -> Expr {
        let is_redundant_domain = |v: &str, rhs: &Expr| -> bool {
            let Some((ty_opt, set_opt)) = bound_domains.get(v) else {
                return false;
            };
            if let Some(ty) = ty_opt {
                match (&rhs.kind, ty) {
                    (ExprKind::BoolSet, Ty::Bool) => return true,
                    (ExprKind::Ident(tn), _) if self.env.set_def_types.get(tn) == Some(ty) => {
                        return true;
                    }
                    (
                        ExprKind::Infix(InfixOp::Range, lo, hi),
                        Ty::Range { lo: rlo, hi: rhi, inclusive: true },
                    ) => {
                        let lo_s = match &lo.kind {
                            ExprKind::Int(n) => Some(n.to_string()),
                            ExprKind::Ident(c) => Some(c.clone()),
                            _ => None,
                        };
                        let hi_s = match &hi.kind {
                            ExprKind::Int(n) => Some(n.to_string()),
                            ExprKind::Ident(c) => Some(c.clone()),
                            _ => None,
                        };
                        if lo_s.as_deref() == Some(rlo.as_str())
                            && hi_s.as_deref() == Some(rhi.as_str())
                        {
                            return true;
                        }
                    }
                    _ => {}
                }
            }
            if let Some(dom_e) = set_opt
                && format!("{:?}", rhs.kind) == format!("{:?}", dom_e.kind)
            {
                return true;
            }
            false
        };

        let is_redundant_guard = |e: &Expr| -> bool {
            let inner = match &e.kind {
                ExprKind::Prefix(PrefixOp::Always, x) => x.as_ref(),
                _ => e,
            };
            if let ExprKind::Infix(InfixOp::In, lhs, rhs) = &inner.kind {
                let v = match &lhs.kind {
                    ExprKind::Ident(n) => Some(n.as_str()),
                    ExprKind::Postfix(PostfixOp::Prime, p) => match &p.kind {
                        ExprKind::Ident(n) => Some(n.as_str()),
                        _ => None,
                    },
                    _ => None,
                };
                if let Some(vname) = v {
                    return is_redundant_domain(vname, rhs);
                }
            }
            false
        };

        fn flatten_and<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) {
            match &e.kind {
                ExprKind::ConjList(xs) => {
                    for x in xs {
                        flatten_and(x, out);
                    }
                }
                ExprKind::Infix(InfixOp::And, a, b) => {
                    flatten_and(a, out);
                    flatten_and(b, out);
                }
                _ => out.push(e),
            }
        }

        match kind {
            QuantKind::Exists => {
                let mut parts = Vec::new();
                flatten_and(body, &mut parts);
                let kept: Vec<Expr> =
                    parts.into_iter().filter(|p| !is_redundant_guard(p)).cloned().collect();
                if kept.is_empty() {
                    body.clone()
                } else if kept.len() == 1 {
                    kept.into_iter().next().unwrap()
                } else {
                    Expr::new(ExprKind::ConjList(kept), body.span)
                }
            }
            QuantKind::Forall => {
                if let ExprKind::Infix(InfixOp::Implies, ant, cons) = &body.kind {
                    let mut ant_parts = Vec::new();
                    flatten_and(ant, &mut ant_parts);
                    let kept_ant: Vec<Expr> =
                        ant_parts.into_iter().filter(|p| !is_redundant_guard(p)).cloned().collect();
                    if kept_ant.is_empty() {
                        return (**cons).clone();
                    }
                    let new_ant = if kept_ant.len() == 1 {
                        kept_ant.into_iter().next().unwrap()
                    } else {
                        Expr::new(ExprKind::ConjList(kept_ant), ant.span)
                    };
                    return Expr::new(
                        ExprKind::Infix(InfixOp::Implies, Box::new(new_ant), cons.clone()),
                        body.span,
                    );
                }
                body.clone()
            }
        }
    }

    fn is_step_pred_expr(&self, expr: &Expr) -> bool {
        if expr_has_prime(expr) {
            return true;
        }
        match &expr.kind {
            ExprKind::Ident(n) => {
                self.env.ops.get(n).is_some_and(|s| s.is_action || s.is_step_prop)
            }
            ExprKind::Apply { callee, .. } => {
                if let ExprKind::Ident(n) = &callee.kind {
                    self.env.ops.get(n).is_some_and(|s| s.is_action || s.is_step_prop)
                } else {
                    false
                }
            }
            ExprKind::Prefix(PrefixOp::Not, e) => self.is_step_pred_expr(e),
            ExprKind::Infix(_, a, b) => self.is_step_pred_expr(a) || self.is_step_pred_expr(b),
            ExprKind::ConjList(xs) | ExprKind::DisjList(xs) => {
                xs.iter().any(|x| self.is_step_pred_expr(x))
            }
            ExprKind::Quant { body, .. } => self.is_step_pred_expr(body),
            ExprKind::If { cond, then_br, else_br } => {
                self.is_step_pred_expr(cond)
                    || self.is_step_pred_expr(then_br)
                    || self.is_step_pred_expr(else_br)
            }
            _ => false,
        }
    }

    fn inline_step_action(&self, expr: &Expr, depth: usize) -> Expr {
        if depth == 0 {
            return expr.clone();
        }
        match &expr.kind {
            ExprKind::Ident(n) => {
                if let Some(&d) = self.defs.get(n.as_str())
                    && d.params.is_empty()
                    && (self.env.ops.get(n).is_some_and(|s| s.is_action)
                        || matches!(d.body.kind, ExprKind::TupleLit(_))
                        || n.ends_with("_vars"))
                {
                    return self.inline_step_action(&d.body, depth - 1);
                }
                expr.clone()
            }
            ExprKind::Prefix(op, inner) => Expr::new(
                ExprKind::Prefix(*op, Box::new(self.inline_step_action(inner, depth))),
                expr.span,
            ),
            ExprKind::Apply { callee, args } => {
                if let ExprKind::Ident(n) = &callee.kind
                    && let Some(&d) = self.defs.get(n.as_str())
                    && d.params.len() == args.len()
                    && self.env.ops.get(n).is_some_and(|s| s.is_action)
                {
                    let bindings: HashMap<String, Expr> = d
                        .params
                        .iter()
                        .zip(args.iter())
                        .map(|(p, a)| (p.name.clone(), a.clone()))
                        .collect();
                    let sub = subst_expr(&d.body, &bindings);
                    return self.inline_step_action(&sub, depth - 1);
                }
                expr.clone()
            }
            ExprKind::ConjList(xs) => Expr::new(
                ExprKind::ConjList(xs.iter().map(|x| self.inline_step_action(x, depth)).collect()),
                expr.span,
            ),
            ExprKind::DisjList(xs) => Expr::new(
                ExprKind::DisjList(xs.iter().map(|x| self.inline_step_action(x, depth)).collect()),
                expr.span,
            ),
            ExprKind::Infix(op, a, b) => Expr::new(
                ExprKind::Infix(
                    op.clone(),
                    Box::new(self.inline_step_action(a, depth)),
                    Box::new(self.inline_step_action(b, depth)),
                ),
                expr.span,
            ),
            // Preserve this binder and its bounds until emit_quant can
            // specialize the entire countdown instead of unfolding a prefix.
            ExprKind::Quant { body, .. } if self.recursive_step_call(body) => expr.clone(),
            ExprKind::Quant { kind, bounds, body } => Expr::new(
                ExprKind::Quant {
                    kind: *kind,
                    bounds: bounds.clone(),
                    body: Box::new(self.inline_step_action(body, depth)),
                },
                expr.span,
            ),
            ExprKind::If { cond, then_br, else_br } => Expr::new(
                ExprKind::If {
                    cond: cond.clone(),
                    then_br: Box::new(self.inline_step_action(then_br, depth)),
                    else_br: Box::new(self.inline_step_action(else_br, depth)),
                },
                expr.span,
            ),
            // A CASE guarded by actions (SwarmKit's `CASE Orchestrator ->
            // Transitions.orchestrator`) names an action in its guards. A
            // value CASE (guards are plain conditions) is left alone so its
            // arms stay intact for the fairness completeness check.
            ExprKind::Case { arms, other }
                if arms.iter().any(|(g, _)| is_action_expr(g, self.env)) =>
            {
                Expr::new(
                    ExprKind::Case {
                        arms: arms
                            .iter()
                            .map(|(g, v)| {
                                (
                                    self.inline_step_action(g, depth),
                                    self.inline_step_action(v, depth),
                                )
                            })
                            .collect(),
                        other: other
                            .as_ref()
                            .map(|o| Box::new(self.inline_step_action(o, depth))),
                    },
                    expr.span,
                )
            }
            ExprKind::Let { defs, body } => Expr::new(
                ExprKind::Let {
                    // A local definition can name an action (SwarmKit's
                    // `LET permitted == ... CASE Orchestrator -> ...`); it must be
                    // inlined too or the step predicate calls the action.
                    defs: defs
                        .iter()
                        .map(|d| {
                            let mut inlined = d.clone();
                            if d.params.is_empty() && !d.is_recursive {
                                inlined.body = self.inline_step_action(&d.body, depth);
                            }
                            inlined
                        })
                        .collect(),
                    body: Box::new(self.inline_step_action(body, depth)),
                },
                expr.span,
            ),
            _ => expr.clone(),
        }
    }

    /// Recursively compute the exact unprimed enabledness guard `Enabled(<<A>>_v)` over `st: State`,
    /// preserving existential quantifiers (`\E S \in ... : Allocate(c, S)`), disjunctions, and
    /// non-stuttering change guards (`e != rhs` for deterministic primed assignments `e' = rhs`).
    fn emit_enabled_body(&mut self, expr: &Expr, scope: &Scope, require_change: bool) -> String {
        if let ExprKind::Stutter { action, no_stutter, .. } = &expr.kind {
            return self.emit_enabled_body(action, scope, *no_stutter);
        }
        // Expand calls to action operators (`ENABLED EnterElevator(e)`) even though the `Apply`
        // node itself contains no syntactic prime token!
        if let ExprKind::Apply { callee, args } = &expr.kind
            && let ExprKind::Ident(op_n) = &callee.kind
            && self.env.ops.get(op_n).is_some_and(|s| s.is_action)
            && let Some(&def) = self.defs.get(op_n.as_str())
            && def.params.len() == args.len()
        {
            let bindings: HashMap<String, Expr> = def
                .params
                .iter()
                .zip(args.iter())
                .map(|(p, a)| (p.name.clone(), a.clone()))
                .collect();
            let inlined = subst_expr(&def.body, &bindings);
            return self.emit_enabled_body(&inlined, scope, require_change);
        }
        if let ExprKind::Ident(op_n) = &expr.kind
            && self.env.ops.get(op_n).is_some_and(|s| s.is_action)
            && let Some(&def) = self.defs.get(op_n.as_str())
            && def.params.is_empty()
        {
            return self.emit_enabled_body(&def.body, scope, require_change);
        }
        if !expr_has_prime(expr) {
            return self.emit_expr(expr, scope, Some(&Ty::Bool)).replace("self.", "st.");
        }
        // For a one-variable action x' in S, a non-stuttering successor
        // exists exactly when S contains some value different from x.
        if require_change
            && self.var_set.len() == 1
            && let ExprKind::Infix(InfixOp::In, lhs, dom) = &expr.kind
            && let ExprKind::Postfix(PostfixOp::Prime, x) = &lhs.kind
            && let ExprKind::Ident(v) = &x.kind
            && self.var_set.contains(v.as_str())
            && !self.is_step_pred_expr(dom)
        {
            if matches!(&dom.kind, ExprKind::SetLit(xs) if xs.is_empty()) {
                return "false".into();
            }
            let next = fresh_local_name("_candidate", scope);
            let set = replace_standalone_self(&self.emit_set_value(dom, scope));
            let value = replace_standalone_self(&self.emit_expr(x, scope, None));
            return format!("(exists {next} in {set} {{ {next} != {value} }})");
        }
        match &expr.kind {
            ExprKind::Quant { kind: QuantKind::Exists, bounds, body } => {
                let mut inner = scope.clone();
                let bs = self.emit_binders_into(bounds, scope, &mut inner).replace("self.", "st.");
                let b = self.emit_enabled_body(body, &inner, require_change);
                format!("exists {bs} {{ {b} }}")
            }
            ExprKind::DisjList(xs) => {
                let ps: Vec<String> =
                    xs.iter().map(|x| self.emit_enabled_body(x, scope, require_change)).collect();
                format!("({})", ps.join(" || "))
            }
            ExprKind::Infix(InfixOp::Or, a, b) => {
                format!(
                    "({} || {})",
                    self.emit_enabled_body(a, scope, require_change),
                    self.emit_enabled_body(b, scope, require_change)
                )
            }
            ExprKind::Let { defs, body } => {
                // Preserve TLA+ lazy `LET` evaluation in `ENABLED`: emit pure pre-guards from
                // `body` via short-circuiting `&&` BEFORE any `let` binding that isn't referenced
                // by those guards (e.g. `eState.direction != Stationary` before `getting_on`!).
                let zero_defs: Vec<&OpDef> = defs
                    .iter()
                    .filter(|ld| ld.params.is_empty() && !expr_has_prime(&ld.body))
                    .collect();
                let mut pending_guards: Vec<(Expr, HashSet<String>)> = Vec::new();
                let mut kept_body: Vec<Expr> = Vec::new();
                for bc in split_conjuncts(body) {
                    if !expr_has_prime(bc) && !is_action_expr(bc, self.env) {
                        let mut refs = HashSet::new();
                        free_idents(bc, &mut refs);
                        pending_guards.push((bc.clone(), refs));
                    } else {
                        kept_body.push(bc.clone());
                    }
                }
                let rem_body = if kept_body.is_empty() {
                    Expr::new(ExprKind::Bool(true), body.span)
                } else if kept_body.len() == 1 {
                    kept_body.into_iter().next().unwrap()
                } else {
                    Expr::new(ExprKind::ConjList(kept_body), body.span)
                };
                fn build_lazy_let(
                    em: &mut Emitter<'_>,
                    zdefs: &[&OpDef],
                    mut pending: Vec<(Expr, HashSet<String>)>,
                    rem_body: &Expr,
                    scope: &Scope,
                    require_change: bool,
                ) -> String {
                    let remaining: HashSet<&str> = zdefs.iter().map(|d| d.name.as_str()).collect();
                    let mut ready_gs = Vec::new();
                    let mut still = Vec::new();
                    for (g, refs) in pending.drain(..) {
                        if !refs.iter().any(|r| remaining.contains(r.as_str())) {
                            ready_gs.push(
                                em.emit_expr(&g, scope, Some(&Ty::Bool)).replace("self.", "st."),
                            );
                        } else {
                            still.push((g, refs));
                        }
                    }
                    let tail = if let Some((ld, rest)) = zdefs.split_first() {
                        let mut inner = scope.clone();
                        let sp = fresh_local_name(&ld.name, &inner);
                        let val = em.emit_expr(&ld.body, &inner, None).replace("self.", "st.");
                        if let Some(lt) = em.guess_let_ty(&ld.body, &inner) {
                            inner.local_tys.insert(ld.name.clone(), lt);
                        }
                        inner.bind_let(ld, sp.clone());
                        let next =
                            build_lazy_let(em, rest, still, rem_body, &inner, require_change);
                        format!("{{ let {sp} = {val}; {next} }}")
                    } else {
                        em.emit_enabled_body(rem_body, scope, require_change)
                    };
                    if ready_gs.is_empty() {
                        tail
                    } else {
                        format!("({} && {tail})", ready_gs.join(" && "))
                    }
                }
                build_lazy_let(self, &zero_defs, pending_guards, &rem_body, scope, require_change)
            }
            ExprKind::If { cond, then_br, else_br } if !expr_has_prime(cond) => {
                let c = self.emit_expr(cond, scope, Some(&Ty::Bool)).replace("self.", "st.");
                let t = self.emit_enabled_body(then_br, scope, require_change);
                let e = self.emit_enabled_body(else_br, scope, require_change);
                format!("(if {c} {{ {t} }} else {{ {e} }})")
            }
            _ => {
                let conjs = split_conjuncts(expr);
                let mut gs = Vec::new();
                let mut change_disj = Vec::new();
                let mut has_nondet_prime = false;
                let mut has_any_prime_action = false;
                let mut has_unchanged = false;
                for c in conjs {
                    if matches!(c.kind, ExprKind::Prefix(PrefixOp::Unchanged, _)) {
                        has_unchanged = true;
                        continue;
                    }
                    let is_action_call = match &c.kind {
                        ExprKind::Ident(n) => self.env.ops.get(n).is_some_and(|s| s.is_action),
                        ExprKind::Apply { callee, .. } => {
                            matches!(&callee.kind, ExprKind::Ident(n) if self.env.ops.get(n).is_some_and(|s| s.is_action))
                        }
                        _ => false,
                    };
                    if is_action_call {
                        has_any_prime_action = true;
                        let sub = self.emit_enabled_body(c, scope, require_change);
                        if sub != "true" {
                            gs.push(sub);
                        }
                        continue;
                    }
                    if !expr_has_prime(c) {
                        gs.push(self.emit_expr(c, scope, Some(&Ty::Bool)).replace("self.", "st."));
                    } else if matches!(
                        c.kind,
                        ExprKind::Quant { kind: QuantKind::Exists, .. }
                            | ExprKind::DisjList(_)
                            | ExprKind::Infix(InfixOp::Or, _, _)
                            | ExprKind::Let { .. }
                            | ExprKind::If { .. }
                    ) {
                        has_any_prime_action = true;
                        let sub = self.emit_enabled_body(c, scope, require_change);
                        if sub != "true" {
                            gs.push(sub);
                        }
                    } else if let ExprKind::Infix(InfixOp::Eq, lhs, rhs) = &c.kind
                        && let ExprKind::Postfix(PostfixOp::Prime, inner) = &lhs.kind
                        && !expr_has_prime(rhs)
                    {
                        has_any_prime_action = true;
                        if require_change {
                            let neq = Expr::new(
                                ExprKind::Infix(InfixOp::Neq, inner.clone(), rhs.clone()),
                                c.span,
                            );
                            let s = self
                                .emit_expr(&neq, scope, Some(&Ty::Bool))
                                .replace("self.", "st.");
                            change_disj.push(format!("({s})"));
                        }
                    } else if matches!(c.kind, ExprKind::Infix(InfixOp::In, _, _)) {
                        has_any_prime_action = true;
                        has_nondet_prime = true;
                    } else {
                        has_any_prime_action = true;
                    }
                }
                if require_change && has_unchanged && !has_any_prime_action {
                    return "false".to_string();
                }
                if require_change && !change_disj.is_empty() && !has_nondet_prime {
                    gs.push(format!("({})", change_disj.join(" || ")));
                }
                if gs.is_empty() { "true".to_string() } else { gs.join(" && ") }
            }
        }
    }

    fn emit_step_temporal_arg_in(
        &mut self,
        action: &Expr,
        vars: &Expr,
        non_stutter: bool,
        tscope: &Scope,
    ) -> String {
        let (step_call, stutter_eq) = self.temporal_step_parts(action, vars, non_stutter, tscope);
        // [A]_v and <A>_v evaluate A first. The view can be partial.
        let join = if non_stutter { "&&" } else { "||" };
        format!("fn(_s: State, _t: State) {{ {step_call} {join} ({stutter_eq}) }}")
    }

    fn emit_step_pred_arg_in(&mut self, expr: &Expr, tscope: &Scope) -> String {
        let expanded = self.inline_step_action(expr, 8);
        let mut scope = tscope.clone();
        scope.in_state_method = true;
        scope.in_step_prop = true;
        let body = self
            .emit_expr(&expanded, &scope, Some(&Ty::Bool))
            .replace("self.", "_s.")
            .replace("next.", "_t.");
        format!("fn(_s: State, _t: State) {{ {body} }}")
    }

    fn temporal_step_parts(
        &mut self,
        action: &Expr,
        vars: &Expr,
        non_stutter: bool,
        tscope: &Scope,
    ) -> (String, String) {
        let vars_expr = self.view_expr(vars, tscope);
        let stutter_eq = if self.full_state_view(vars_expr, tscope) {
            if non_stutter { "_t != _s".to_string() } else { "_t == _s".to_string() }
        } else {
            let mut cur_scope = tscope.clone();
            cur_scope.in_state_method = true;
            cur_scope.in_step_prop = false;
            let s_v = self.emit_view(vars_expr, &cur_scope).replace("self.", "_s.");
            let mut prime_scope = cur_scope.clone();
            for (tla_v, sp_v) in &tscope.temporal_vars {
                prime_scope.locals.insert(tla_v.clone(), format!("after({sp_v})"));
            }
            let t_v = self.emit_view(vars_expr, &prime_scope).replace("self.", "_t.");
            let cmp = if non_stutter { "!=" } else { "==" };
            // Tuple projections are already grouped. Another pair of parentheses
            // can acquire a trailing comma when formatted across lines, turning
            // one operand into a singleton containing the projected tuple.
            if matches!(&vars_expr.kind, ExprKind::TupleLit(items) if items.len() > 1) {
                format!("{t_v} {cmp} {s_v}")
            } else {
                format!("({t_v}) {cmp} ({s_v})")
            }
        };

        let is_main_action = if let ExprKind::Ident(n) = &action.kind {
            self.spec.next_op.as_deref() == Some(n.as_str())
        } else {
            false
        };

        let step_call = if is_main_action
            && let ExprKind::Ident(n) = &action.kind
            && let Some(sp) = self.op_names.get(n)
        {
            format!("steps_to(_s.{sp}(), _t)")
        } else {
            // Inline instanced/abstract refinement action as a boolean step predicate over `(_s, _t)`!
            let expanded = self.inline_step_action(action, 8);
            let mut scope = tscope.clone();
            scope.in_state_method = true;
            scope.in_step_prop = true;
            let body = self
                .emit_expr(&expanded, &scope, Some(&Ty::Bool))
                .replace("self.", "_s.")
                .replace("next.", "_t.");
            format!("({body})")
        };
        (step_call, stutter_eq)
    }

    fn emit_temporal_arg_in(&mut self, expr: &Expr, tscope: &Scope) -> String {
        match &expr.kind {
            ExprKind::Prefix(PrefixOp::Always | PrefixOp::Eventually, _)
            | ExprKind::Infix(InfixOp::LeadsTo | InfixOp::Guarantees, _, _)
            | ExprKind::TemporalQuant { .. }
            | ExprKind::Stutter { .. }
            | ExprKind::Fairness { .. } => self.emit_temporal_expr_in(expr, tscope),
            ExprKind::Ident(n) if self.env.ops.get(n).is_some_and(|s| s.is_step_prop) => {
                let sp = &self.op_names[n];
                format!("always(State::{sp})")
            }
            ExprKind::Ident(n) if self.env.ops.get(n).is_some_and(|s| s.is_temporal) => {
                self.emit_temporal_expr_in(expr, tscope)
            }
            _ if self.temporal_operand(expr) => self.emit_temporal_expr_in(expr, tscope),
            _ => self.emit_state_pred_arg_in(expr, tscope),
        }
    }

    fn emit_state_pred_arg_in(&mut self, expr: &Expr, tscope: &Scope) -> String {
        if tscope.suffix_guard.is_none()
            && tscope.locals.is_empty()
            && let ExprKind::Ident(n) = &expr.kind
            && self.spec.init_op.as_deref() != Some(n.as_str())
            && !n.ends_with("_Init")
            && let Some(sig) = self.env.ops.get(n)
            && sig.uses_state
            && sig.params.is_empty()
            && !sig.is_temporal
            && !sig.is_action
            && let Some(sp) = self.op_names.get(n)
        {
            return format!("State::{sp}");
        }
        let body = tscope.guard_predicate(self.state_pred_body(expr, tscope));
        format!("fn(st: State) {{ {body} }}")
    }

    fn state_pred_body(&mut self, expr: &Expr, tscope: &Scope) -> String {
        let target = if let ExprKind::Ident(n) = &expr.kind
            && (self.spec.init_op.as_deref() == Some(n.as_str()) || n.ends_with("_Init"))
            && let Some(&d) = self.defs.get(n.as_str())
        {
            &d.body
        } else {
            expr
        };
        let mut scope = tscope.clone();
        scope.in_state_method = true;
        scope.in_step_prop = false;
        let body = self.emit_expr(target, &scope, Some(&Ty::Bool));
        body.replace("self.", "st.")
    }

    fn emit_init_action(&mut self, def: &OpDef, out: &mut String) {
        out.push_str("    action init() -> State {\n");
        let mut scope = Scope::new(false);
        scope.in_init = true;
        let body_str = self.emit_init_owned(&def.body, &scope);
        for line in body_str.lines() {
            out.push_str("        ");
            out.push_str(line);
            out.push('\n');
        }
        out.push_str("    }\n\n");
    }

    fn unbound_read(name: &str, span: Span) -> Expr {
        Expr::new(
            ExprKind::Choose {
                pat: BoundPat::Ident(format!("_unbound_{name}")),
                domain: Some(Box::new(Expr::new(ExprKind::BoolSet, span))),
                body: Box::new(Expr::new(ExprKind::Bool(false), span)),
            },
            span,
        )
    }

    fn emit_init_owned(&mut self, expr: &Expr, outer_scope: &Scope) -> String {
        let mut scope = outer_scope.clone();
        let mut any_wrappers: Vec<String> = Vec::new();
        // Unwrap top-level existentials in `Init` (e.g. `Init == \E h \in NODE : ...`).
        let mut init_body: &Expr = expr;
        while let ExprKind::Quant { kind: QuantKind::Exists, bounds, body } = &init_body.kind {
            let bs = self.emit_binders_into(bounds, &scope.clone(), &mut scope);
            any_wrappers.push(bs);
            init_body = body;
        }
        // Recursively expand calls to `TypeOK`/`TypeInvariant` and helper `*Init` ops inside `Init`.
        let mut conjs: Vec<Expr> = Vec::new();
        self.expand_init_conjuncts_owned(init_body, &mut conjs);

        let mut assigns: BTreeMap<String, Expr> = BTreeMap::new();
        let mut choices = BTreeMap::new();
        enum Step {
            Bind(String),
            Guard(Expr),
        }
        let mut steps = Vec::new();

        // Unwrap any existential conjuncts (`\E Nbrs \in SUBSET Edges : ...` in `YoYoAllGraphs`)
        // into `any` wrappers and flatten their bodies into `conjs`!
        let mut flat_conjs = Vec::new();
        let mut bound_fields = HashSet::new();
        let mut stack: Vec<Expr> = conjs.into_iter().rev().collect();
        while let Some(c) = stack.pop() {
            if let ExprKind::Infix(InfixOp::Eq | InfixOp::In, lhs, _) = &c.kind
                && let ExprKind::Ident(name) = &lhs.kind
                && self.var_set.contains(name.as_str())
            {
                bound_fields.insert(name.clone());
            }
            // A disjunction can generate several initial states while
            // variables remain unbound. Once the state is complete, TLC
            // tests the disjunction as a short-circuiting predicate.
            if bound_fields.len() < self.var_set.len()
                && matches!(c.kind, ExprKind::DisjList(_) | ExprKind::Infix(InfixOp::Or, _, _))
                && split_disjuncts(&c).into_iter().any(|arm| self.init_conjunction_binds_var(arm))
            {
                let arms: Vec<String> = split_disjuncts(&c)
                    .into_iter()
                    .map(|arm| {
                        // Keep this arm before later guards that read its bindings.
                        let mut clauses = flat_conjs.clone();
                        clauses.push(arm.clone());
                        clauses.extend(stack.iter().rev().cloned());
                        let combined = Expr::new(ExprKind::ConjList(clauses), arm.span);
                        let body = self.emit_init_owned(&combined, &scope);
                        format!("{{\n{body}\n}}")
                    })
                    .collect();
                let inner = format!("any {{\n{}\n}}", arms.join(",\n"));
                return if any_wrappers.is_empty() {
                    inner
                } else {
                    format!("any {} {{\n{inner}\n}}", any_wrappers.join(", "))
                };
            }
            // Once the initial state is complete TLC evaluates a remaining
            // existential as a predicate. Its domain can read the bindings
            // and a successful witness short-circuits later witnesses.
            if bound_fields.len() < self.var_set.len()
                && let ExprKind::Quant { kind: QuantKind::Exists, bounds, body } = c.kind
            {
                let b_str = self.emit_binders_into(&bounds, &scope.clone(), &mut scope);
                any_wrappers.push(b_str);
                let mut sub = Vec::new();
                self.expand_init_conjuncts_owned(&body, &mut sub);
                for sc in sub.into_iter().rev() {
                    stack.push(sc);
                }
            } else if let Some(clauses) = self.conditional_init_clauses(&c) {
                flat_conjs.extend(clauses);
            } else {
                flat_conjs.push(c);
            }
        }

        // TLC binds variables as conjuncts are encountered. A direct read of an
        // unbound variable is an evaluation error, even if a later conjunct
        // would supply it. Keep the failure behind preceding guards.
        // Once every field has been assigned TLC evaluates remaining
        // conjuncts as expressions, including universal quantifiers.
        for c in flat_conjs {
            match &c.kind {
                ExprKind::Infix(InfixOp::Eq, lhs, rhs) => {
                    if let ExprKind::Ident(v) = &lhs.kind
                        && self.var_set.contains(v.as_str())
                    {
                        if assigns.contains_key(v) || choices.contains_key(v) {
                            steps.push(Step::Guard(c));
                            continue;
                        }
                        steps.push(Step::Bind(v.clone()));
                        assigns.insert(v.clone(), (**rhs).clone());
                        continue;
                    }
                    steps.push(Step::Guard(c));
                }
                ExprKind::Infix(InfixOp::In, lhs, rhs) => {
                    if let ExprKind::Ident(v) = &lhs.kind
                        && self.var_set.contains(v.as_str())
                    {
                        if assigns.contains_key(v) || choices.contains_key(v) {
                            steps.push(Step::Guard(c));
                            continue;
                        }
                        steps.push(Step::Bind(v.clone()));
                        if let ExprKind::SetLit(items) = &rhs.kind
                            && items.len() == 1
                        {
                            assigns.insert(v.clone(), items[0].clone());
                        } else if let ExprKind::FuncSet { domain, codomain } = &rhs.kind
                            && let ExprKind::SetLit(items) = &codomain.kind
                            && items.len() == 1
                        {
                            // `[Dom -> {single}]` is a 1-element function set: deterministic
                            // `[_k \in Dom |-> single]` (also lets empty seq/set `[]`/`{}` infer its type!).
                            let fl = Expr::new(
                                ExprKind::FuncLit {
                                    bounds: vec![QuantBound {
                                        pats: vec![BoundPat::Ident("_k".to_string())],
                                        domain: (**domain).clone(),
                                    }],
                                    body: Box::new(items[0].clone()),
                                },
                                rhs.span,
                            );
                            assigns.insert(v.clone(), fl);
                        } else {
                            choices.insert(v.clone(), (**rhs).clone());
                        }
                        continue;
                    }
                    steps.push(Step::Guard(c));
                }
                ExprKind::If { cond, then_br, else_br } => {
                    // Both arms bind the same new variable. Choose from the
                    // selected domain only. A later IF about an already bound
                    // variable is a predicate on that value, never a rebinding.
                    let binding = |arm: &Expr| {
                        let ExprKind::Infix(op, lhs, rhs) = &arm.kind else { return None };
                        let ExprKind::Ident(name) = &lhs.kind else { return None };
                        let domain = match op {
                            InfixOp::Eq => {
                                Expr::new(ExprKind::SetLit(vec![(**rhs).clone()]), rhs.span)
                            }
                            InfixOp::In => (**rhs).clone(),
                            _ => return None,
                        };
                        Some((name.clone(), domain))
                    };
                    if let Some((name, yes)) = binding(then_br)
                        && let Some((other, no)) = binding(else_br)
                        && name == other
                        && self.var_set.contains(name.as_str())
                        && !assigns.contains_key(&name)
                        && !choices.contains_key(&name)
                    {
                        let domain = Expr::new(
                            ExprKind::If {
                                cond: cond.clone(),
                                then_br: Box::new(yes),
                                else_br: Box::new(no),
                            },
                            c.span,
                        );
                        steps.push(Step::Bind(name.clone()));
                        choices.insert(name, domain);
                    } else {
                        steps.push(Step::Guard(c));
                    }
                }
                ExprKind::Bool(true) if self.opts.optimize => {}
                _ => steps.push(Step::Guard(c)),
            }
        }

        // TLC evaluates a conjunction from left to right. Hoisting a later
        // binding above a failed guard can demand an undefined expression.
        // Satisfy helper dependencies through the current lexical scope.
        let mut body_lines = Vec::new();
        let mut guards = Vec::new();
        let mut bound = 0;
        for step in &steps {
            let v = match step {
                Step::Guard(g) => {
                    if bound == self.var_set.len() {
                        guards.push(g);
                    } else {
                        body_lines.push(self.emit_init_guard(g, &scope, true));
                    }
                    continue;
                }
                Step::Bind(v) => v,
            };
            bound += 1;
            let sname = fresh_local_name(&self.var_names[v], &scope);
            let vty = self.env.vars.get(v).cloned();
            if let Some(rhs) = assigns.get(v) {
                if self.split_vars.contains_key(v)
                    && matches!(&rhs.kind, ExprKind::SetLit(xs) if xs.is_empty())
                {
                    continue;
                }
                let val = self.emit_expr(rhs, &scope, vty.as_ref());
                let ty_ann = vty
                    .as_ref()
                    .filter(|t| !matches!(t, Ty::Unknown(_)))
                    .map(|t| format!(": {}", t.render()))
                    .unwrap_or_default();
                body_lines.push(format!("let {sname}{ty_ann} = {val};"));
            } else {
                let dom = &choices[v];
                if let Some(set_expr) =
                    self.try_set_expr_for_one_of_typed(dom, vty.as_ref(), &scope)
                {
                    let ty_ann = vty
                        .as_ref()
                        .filter(|t| !matches!(t, Ty::Unknown(_)))
                        .map(|t| format!(": {}", t.render()))
                        .unwrap_or_default();
                    body_lines.push(format!("let {sname}{ty_ann} = one_of({set_expr});"));
                } else if let ExprKind::Ident(tn) = &dom.kind
                    && let Some(ty) = self.env.set_def_types.get(tn)
                    && self.can_enumerate_named_type(tn, ty)
                {
                    any_wrappers.push(format!("{sname}: {}", ty.render()));
                } else if matches!(dom.kind, ExprKind::RecordSet(_))
                    && let Some(Ty::Struct(sn)) = &vty
                {
                    let exp_set = Ty::Set(Box::new(Ty::Struct(sn.clone())));
                    let set_expr = self.emit_expr(dom, &scope, Some(&exp_set));
                    body_lines.push(format!("let {sname}: {sn} = one_of({set_expr});"));
                } else {
                    let d_str = self.emit_set_value(dom, &scope);
                    let ty_ann = vty
                        .as_ref()
                        .filter(|t| !matches!(t, Ty::Unknown(_)))
                        .map(|t| format!(": {}", t.render()))
                        // When the field falls back to Int, an empty choice still
                        // needs that type to express an init with no successors.
                        .or_else(|| {
                            matches!(&dom.kind, ExprKind::SetLit(xs) if xs.is_empty())
                                .then(|| ": Int".to_owned())
                        })
                        .unwrap_or_default();
                    body_lines.push(format!("let {sname}{ty_ann} = one_of({d_str});"));
                }
            }
            scope.locals.insert(v.clone(), sname);
            if let Some(t) = vty {
                scope.local_tys.insert(v.clone(), t);
            }
        }

        let mut post_state_guards = Vec::new();
        for g in guards {
            let mut ids = HashSet::new();
            free_idents(g, &mut ids);
            // A leaf predicate that only reads local field bindings can
            // run here, before constructing the state that it might discard.
            if self.opts.optimize
                && post_state_guards.is_empty()
                && let ExprKind::Ident(name) = &g.kind
                && let Some(def) = self.defs.get(name.as_str())
                && def.params.is_empty()
                && !def.is_recursive
                && self
                    .env
                    .ops
                    .get(name)
                    .is_some_and(|sig| sig.uses_state && !sig.is_action && !sig.is_temporal)
            {
                let mut fields = HashSet::new();
                free_idents(&def.body, &mut fields);
                if fields.iter().all(|field| scope.locals.contains_key(field)) {
                    body_lines.push(self.emit_init_guard(g, &scope, false));
                    continue;
                }
            }
            let calls_state_method = ids.iter().any(|id| {
                self.env.ops.get(id).is_some_and(|s| s.uses_state && !s.is_action && !s.is_temporal)
            });
            // A state method may guard a later partial expression. Keep the
            // whole suffix in source order, including guards on local bindings.
            if calls_state_method || !post_state_guards.is_empty() {
                post_state_guards.push((g, calls_state_method));
            } else {
                body_lines.push(self.emit_init_guard(g, &scope, false));
            }
        }

        let mut fields = Vec::new();
        for v in &self.module.variables {
            if let Some(sv) = self.split_vars.get(v) {
                // Decide from the actual initial assignment after expanding
                // helper calls and LET bindings. Split buckets start empty.
                if !matches!(assigns.get(v).map(|e| &e.kind), Some(ExprKind::SetLit(xs)) if xs.is_empty())
                {
                    self.needs_unsplit_layout = true;
                }
                for b in sv.tags.values() {
                    if b.struct_name.is_some() {
                        fields.push(format!("{}: {{}}", b.field_name));
                    } else {
                        fields.push(format!("{}: false", b.field_name));
                    }
                }
            } else {
                let sname = self.var_names[v].clone();
                if let Some(local) = scope.locals.get(v) {
                    if local == &sname {
                        fields.push(sname);
                    } else {
                        fields.push(format!("{sname}: {local}"));
                    }
                } else {
                    let ty = self.env.vars.get(v).cloned().unwrap_or(Ty::Int);
                    fields.push(format!("{sname}: /* TODO: init {} */", ty.render()));
                }
            }
        }
        if post_state_guards.is_empty() {
            body_lines.push(format!("State {{ {} }}", fields.join(", ")));
        } else if let Some(field_scope) =
            self.try_prepare_init_state_helpers(&post_state_guards, &scope)
        {
            // Keep guard and assignment order. In particular, a failed
            // guard must still suppress any later partial expressions.
            for (guard, _) in post_state_guards {
                body_lines.push(self.emit_init_guard(guard, &field_scope, false));
            }
            body_lines.push(format!("State {{ {} }}", fields.join(", ")));
        } else {
            let state = fresh_local_name("init_state", &scope);
            body_lines.push(format!("let {state} = State {{ {} }};", fields.join(", ")));
            let mut post_scope = scope.clone();
            post_scope.in_state_method = true;
            for (g, calls_state_method) in post_state_guards {
                if calls_state_method {
                    let guard = self.emit_init_guard(g, &post_scope, false);
                    body_lines.push(guard.replace("self.", &format!("{state}.")));
                } else {
                    body_lines.push(self.emit_init_guard(g, &scope, false));
                }
            }
            body_lines.push(state);
        }

        let joined = body_lines.join("\n");
        if any_wrappers.is_empty() {
            joined
        } else {
            format!("any {} {{\n{joined}\n}}", any_wrappers.join(", "))
        }
    }

    fn expand_init_conjuncts_owned(&self, expr: &Expr, out: &mut Vec<Expr>) {
        self.expand_init_conjuncts_depth(expr, out, 0);
    }

    fn expand_init_conjuncts_depth(&self, expr: &Expr, out: &mut Vec<Expr>, depth: usize) {
        if depth > 8 {
            out.push(expr.clone());
            return;
        }
        for c in split_conjuncts(expr) {
            if let ExprKind::Let { defs, body } = &c.kind
                && defs.iter().all(|d| d.params.is_empty() && !d.is_recursive)
                && self.init_expr_binds_var(body)
            {
                // A LET can scope just a subset of the initial field bindings.
                // Substitute inside that body only. Keeping definitions lazy
                // avoids demanding partial expressions in unused bindings.
                let mut expanded = body.as_ref().clone();
                for d in defs.iter().rev() {
                    expanded = subst_expr(&expanded, &HashMap::from([(d.name.clone(), d.body.clone())]));
                }
                self.expand_init_conjuncts_depth(&expanded, out, depth + 1);
            } else if let ExprKind::Ident(n) = &c.kind
                && let Some(&tdef) = self.defs.get(n.as_str())
                && tdef.params.is_empty()
                && (is_type_invariant_name(n)
                    || n.ends_with("_Init")
                    || n.ends_with("Init")
                    || n.starts_with("Init")
                    || self.init_conjunction_binds_var(&tdef.body))
            {
                self.expand_init_conjuncts_depth(&tdef.body, out, depth + 1);
            } else if let ExprKind::Apply { callee, args } = &c.kind
                && let ExprKind::Ident(n) = &callee.kind
                && let Some(&tdef) = self.defs.get(n.as_str())
                && tdef.params.len() == args.len()
                && tdef.params.iter().all(|p| p.arity == 0)
                && (n.ends_with("Init")
                    || n.starts_with("Init")
                    || args.iter().any(|a| matches!(&a.kind, ExprKind::Ident(v) if self.var_set.contains(v.as_str()))))
            {
                let bindings: HashMap<String, Expr> = tdef
                    .params
                    .iter()
                    .zip(args.iter())
                    .map(|(p, a)| (p.name.clone(), a.clone()))
                    .collect();
                let expanded = subst_expr(&tdef.body, &bindings);
                if self.init_expr_binds_var(&expanded) {
                    self.expand_init_conjuncts_depth(&expanded, out, depth + 1);
                } else {
                    out.push(c.clone());
                }
            } else {
                out.push(c.clone());
            }
        }
    }

    /// Distribute a pure, already-bound selector over aligned initialization
    /// clauses. Keep each arm's guards in front of the next dependent choice.
    fn conditional_init_clauses(&self, expr: &Expr) -> Option<Vec<Expr>> {
        let ExprKind::If { cond, then_br, else_br } = &expr.kind else { return None };
        let ExprKind::Ident(selector) = &cond.kind else { return None };
        // Each arm can name an operator (`IF Bootstrapped THEN BootInit ELSE Init`)
        // whose body is a conjunction of assignments. Expand both arms before
        // pairing their bindings; otherwise the whole branch becomes a guard
        // and no state field is initialized.
        let mut left = Vec::new();
        let mut right = Vec::new();
        self.expand_init_conjuncts_owned(then_br, &mut left);
        self.expand_init_conjuncts_owned(else_br, &mut right);
        if left.len() < 2 || right.len() < 2 {
            return None;
        }
        let name = |c: &Expr| match &c.kind {
            ExprKind::Infix(InfixOp::Eq | InfixOp::In, lhs, _)
                if let ExprKind::Ident(v) = &lhs.kind
                    && self.var_set.contains(v.as_str()) =>
            {
                Some(v.clone())
            }
            _ => None,
        };
        let names = left.iter().filter_map(&name).collect::<Vec<_>>();
        if names.len() < 2
            || names.contains(selector)
            || !names.iter().cloned().eq(right.iter().filter_map(&name))
        {
            return None;
        }
        let mut left = left.into_iter().peekable();
        let mut right = right.into_iter().peekable();
        let mut clauses = Vec::new();
        let skip = Expr::new(ExprKind::Bool(true), expr.span);
        while left.peek().is_some() || right.peek().is_some() {
            let l = left.peek().and_then(&name);
            let r = right.peek().and_then(&name);
            let then_br = if l.is_none() || r.is_some() { left.next() } else { None };
            let else_br = if r.is_none() || l.is_some() { right.next() } else { None };
            clauses.push(Expr::new(
                ExprKind::If {
                    cond: cond.clone(),
                    then_br: Box::new(then_br.unwrap_or_else(|| skip.clone())),
                    else_br: Box::new(else_br.unwrap_or_else(|| skip.clone())),
                },
                expr.span,
            ));
        }
        Some(clauses)
    }

    // An inductive check can start from an invariant whose state domains
    // are supplied by another named conjunct. Follow aliases and conjunctions
    // only. A reference under a negation or implication is a test, not a binder.
    fn init_conjunction_binds_var(&self, expr: &Expr) -> bool {
        if self.init_expr_binds_var(expr) {
            return true;
        }
        let mut pending = vec![expr];
        let mut seen = HashSet::new();
        while let Some(body) = pending.pop() {
            for clause in split_conjuncts(body) {
                if let ExprKind::Ident(name) = &clause.kind
                    && let Some(def) = self.defs.get(name.as_str())
                    && def.params.is_empty()
                    && !def.is_recursive
                    && seen.insert(name.as_str())
                {
                    if self.init_expr_binds_var(&def.body) {
                        return true;
                    }
                    pending.push(&def.body);
                }
            }
        }
        false
    }

    fn init_expr_binds_var(&self, expr: &Expr) -> bool {
        match &expr.kind {
            ExprKind::Infix(InfixOp::Eq | InfixOp::In, lhs, _) => {
                matches!(&lhs.kind, ExprKind::Ident(v) if self.var_set.contains(v.as_str()))
            }
            // An existential can generate initial assignments in its body.
            // Its domain is always a read, as is a universal quantifier.
            ExprKind::Let { body, .. } | ExprKind::Quant { kind: QuantKind::Exists, body, .. } => {
                self.init_expr_binds_var(body)
            }
            ExprKind::ConjList(xs) | ExprKind::DisjList(xs) => {
                xs.iter().any(|x| self.init_expr_binds_var(x))
            }
            ExprKind::Infix(InfixOp::And | InfixOp::Or, a, b) => {
                self.init_expr_binds_var(a) || self.init_expr_binds_var(b)
            }
            _ => false,
        }
    }

    // Choices assign a value just like deterministic updates. In particular
    // a domain of T supplies Some(t) when the destination is Option<T>.
    fn typed_choice_set(&mut self, dom: &Expr, ty: Option<&Ty>, scope: &Scope) -> Option<String> {
        let ty = ty?;
        if !matches!(ty, Ty::Option(_))
            && !(matches!(ty, Ty::Seq(_)) && matches!(dom.kind, ExprKind::FuncSet { .. }))
        {
            return None;
        }
        Some(self.emit_expr(dom, scope, Some(&Ty::Set(Box::new(ty.clone())))))
    }

    fn try_set_expr_for_one_of_typed(
        &mut self,
        dom: &Expr,
        vty: Option<&Ty>,
        scope: &Scope,
    ) -> Option<String> {
        if let Some(set) = self.typed_choice_set(dom, vty, scope) {
            return Some(set);
        }
        match &dom.kind {
            ExprKind::FuncSet { domain, codomain } => {
                let d = self.emit_set_value(domain, scope);
                let val_set_ty = match vty {
                    Some(Ty::Map(_, v)) => Some(Ty::Set(v.clone())),
                    _ => None,
                };
                let c = if let Some(ref vst) = val_set_ty {
                    self.emit_expr(codomain, scope, Some(vst))
                } else {
                    self.emit_set_value(codomain, scope)
                };
                Some(format!("maps({d}, {c})"))
            }
            _ => self.try_set_expr_for_one_of(dom, scope),
        }
    }

    fn try_set_expr_for_one_of(&mut self, dom: &Expr, scope: &Scope) -> Option<String> {
        match &dom.kind {
            ExprKind::FuncSet { domain, codomain } => {
                let d = self.emit_set_value(domain, scope);
                let c = self.emit_set_value(codomain, scope);
                Some(format!("maps({d}, {c})"))
            }
            ExprKind::Infix(InfixOp::Range, _, _) => Some(self.emit_expr(dom, scope, None)),
            ExprKind::Ident(n) => {
                if let Some(Ty::Alias(a)) = self.env.set_def_types.get(n)
                    && let Some(Ty::Range { lo, hi, inclusive }) = self.env.aliases.get(a)
                {
                    return Some(if *inclusive {
                        format!("{lo}..={hi}")
                    } else {
                        format!("{lo}..{hi}")
                    });
                }
                None
            }
            _ => None,
        }
    }

    // Moving an update out of the state literal removes the field's
    // expected type. Empty literals need that context on the local.
    fn empty_local_annotation(value: &str, ty: Option<&Ty>) -> String {
        match (value, ty) {
            ("{}" | "[]", Some(t)) => format!(": {}", t.render()),
            _ => String::new(),
        }
    }

    fn emit_action(&mut self, def: &OpDef, sig: &crate::infer::OpSig, out: &mut String) {
        let fname = self.op_names[&def.name].clone();
        let mut scope = Scope::new(true);
        let mut params = vec!["self".to_string()];
        for (pname, pty) in &sig.params {
            let sp = fresh_local_name(pname, &scope);
            scope.locals.insert(pname.clone(), sp.clone());
            scope.local_tys.insert(pname.clone(), pty.clone());
            params.push(format!("{sp}: {}", pty.render()));
        }

        let body = self.emit_action_expr(&def.body, &scope);
        out.push_str(&format!(
            "    action {fname}({}) -> State {{\n        {body}\n    }}\n\n",
            params.join(", ")
        ));
    }

    /// An ACTION_CONSTRAINT filters transitions after generation. Removing
    /// branches by name changes overlapping actions and hides boundary checks.
    fn emit_action_constraints(&mut self, out: &mut String) -> Vec<String> {
        let mut constraints = Vec::new();
        for (i, name) in self.cfg.action_constraints.iter().enumerate() {
            let Some(&def) = self.defs.get(name.as_str()) else {
                self.unsupported_errors.push(format!("unknown ACTION_CONSTRAINT {name}"));
                continue;
            };
            if self.env.ops.get(name).is_some_and(|sig| sig.is_temporal || sig.is_step_prop) {
                self.unsupported_errors
                    .push(format!("temporal ACTION_CONSTRAINT {name} requires a step predicate"));
                continue;
            }
            let mut method = format!("_step_constraint_{i}");
            while self.op_names.values().any(|op| *op == method) {
                method.push('_');
            }
            let expr = self.inline_step_action(&def.body, 12);
            let mut scope = Scope::new(true);
            scope.in_step_prop = true;
            let body = self.emit_expr(&expr, &scope, Some(&Ty::Bool));
            out.push_str(&format!(
                "    fn {method}(self, next: State) -> Bool {{\n        {body}\n    }}\n\n"
            ));
            constraints.push(format!("State::{method}"));
        }
        constraints
    }

    // A function on 1..n is a sequence when its consumer requires one.
    // Infer its element with the index in scope, separately from its key.
    fn sequence_type(&self, e: &Expr, scope: &Scope) -> Option<Ty> {
        let (index, body) = one_based_function(e)?;
        let mut inner = scope.clone();
        inner.local_tys.insert(index.into(), Ty::Int);
        let elem = match &body.kind {
            ExprKind::Str(_) => Ty::Str,
            ExprKind::Infix(InfixOp::Add | InfixOp::Sub | InfixOp::Mul, _, _) => Ty::Int,
            ExprKind::Infix(
                InfixOp::Eq | InfixOp::Neq | InfixOp::Lt | InfixOp::Le | InfixOp::Gt | InfixOp::Ge,
                _,
                _,
            ) => Ty::Bool,
            _ => self.guess_expr_ty(body, &inner)?,
        };
        Some(Ty::Seq(Box::new(elem)))
    }

    fn sequence_element(&self, operand: &Expr, scope: &Scope) -> Option<Ty> {
        self.sequence_type(operand, scope)
            .or_else(|| self.guess_expr_ty(operand, scope))?
            .indexed_element()
    }

    // `[i \in lo..hi |-> body]` has a range of keys, so a consumer that needs
    // a sequence can read it in ascending key order.
    fn range_function_element(&self, e: &Expr, scope: &Scope) -> Option<Ty> {
        let (index, body) = range_function(e)?;
        let mut inner = scope.clone();
        inner.local_tys.insert(index.to_string(), Ty::Int);
        self.guess_expr_ty(body, &inner)
    }

    fn emit_range_function_sequence(&mut self, e: &Expr, elem_ty: &Ty, scope: &Scope) -> String {
        let Some((index, body, lo, hi)) = range_function_parts(e) else {
            return self.emit_expr(e, scope, Some(&Ty::Seq(Box::new(elem_ty.clone()))));
        };
        let elem_ty_str = elem_ty.render();
        let lo_s = self.emit_expr(lo, scope, Some(&Ty::Int));
        let hi_s = self.emit_expr(hi, scope, Some(&Ty::Int));
        let idx = self.seq_from_helpers.len();
        let helper = self
            .seq_from_helpers
            .entry(elem_ty_str)
            .or_insert_with(|| format!("_seq_from_{idx}"))
            .clone();
        let j = fresh_local_name("_pos", scope);
        let mut inner = scope.clone();
        inner.locals.insert(index.to_string(), format!("({lo_s} + {j} - 1)"));
        inner.local_tys.insert(index.to_string(), Ty::Int);
        let val_s = self.emit_expr(body, &inner, Some(elem_ty));
        format!("{helper}(({hi_s}) - ({lo_s}) + 1, fn({j}: Int) {{ {val_s} }})")
    }

    // Materialize the one-based function view only for sequence layouts.
    // Keep map operands intact, especially partial maps with arbitrary keys.
    fn emit_function_table(&mut self, arg: &Expr, scope: &Scope) -> String {
        let raw = self.emit_expr(arg, scope, None);
        let Some(ty) = self.guess_expr_ty(arg, scope) else { return raw };
        if ty.indexed_element().is_none() {
            return raw;
        }
        let seq = fresh_local_name("_seq", scope);
        if let Ty::Tuple(items) = ty {
            let entries = (0..items.len())
                .map(|i| format!("{} -> {seq}.{i}", i + 1))
                .collect::<Vec<_>>()
                .join(", ");
            return format!("({{ let {seq} = {raw}; {{ {entries} }} }})");
        }
        let key = fresh_local_name("_index", scope);
        format!(
            "({{ let {seq} = {raw}; {{ {key} -> {seq}[{key} - 1] for {key} in 1..={seq}.len() }} }})"
        )
    }

    fn emit_sequence_operand(&mut self, operand: &Expr, scope: &Scope) -> String {
        let hint = if matches!(operand.kind, ExprKind::TupleLit(_)) {
            Some(Ty::Seq(Box::new(Ty::Unknown("seq_elem".into()))))
        } else {
            self.sequence_type(operand, scope)
        };
        self.emit_expr(operand, scope, hint.as_ref())
    }

    // A LET-bound function normally stays a map. For a sequence consumer,
    // carry its representation back to the definition, including local indexing.
    fn emit_local_value(
        &mut self,
        def: &OpDef,
        context: &Expr,
        scope: &mut Scope,
        mut hint: Option<Ty>,
    ) -> String {
        if let Some((_, body)) = one_based_function(&def.body) {
            if contains_division(body) {
                return self.unresolved_expr(format!(
                    "cannot eagerly evaluate division in the lazy function {}",
                    def.name
                ));
            }
            if needs_sequence(context, &def.name, self.env) {
                hint = self.sequence_type(&def.body, scope);
            }
        }
        let value = self.emit_expr(&def.body, scope, hint.as_ref());
        if let Some(ty) = hint.clone().or_else(|| self.guess_let_ty(&def.body, scope)) {
            scope.local_tys.insert(def.name.clone(), ty);
        }
        if value == "[]"
            && let Some(ty) = hint
        {
            return format!("{{ let _empty: {} = []; _empty }}", ty.render());
        }
        value
    }

    // A simple view can be tested directly on the successor. A computed
    // view may hide state reads in another operator and needs separate lowering.
    fn frame_test(&self, view: &Expr, changed: bool) -> Option<Expr> {
        let view = self.inline_step_action(view, 8);
        let is_var =
            |e: &Expr| matches!(&e.kind, ExprKind::Ident(n) if self.var_set.contains(n.as_str()));
        if !is_var(&view) && !matches!(&view.kind, ExprKind::TupleLit(xs) if xs.iter().all(is_var))
        {
            return None;
        }
        let op = if changed { InfixOp::Neq } else { InfixOp::Eq };
        let next = prime_state_vars(&view, &self.var_set);
        let span = view.span;
        Some(Expr::new(ExprKind::Infix(op, Box::new(next), Box::new(view)), span))
    }

    fn emit_action_expr(&mut self, expr: &Expr, scope: &Scope) -> String {
        // Unwrap single-element ConjList/DisjList (e.g. `Next == \/ \E t \in Threads : ...`).
        if let ExprKind::DisjList(xs) | ExprKind::ConjList(xs) = &expr.kind
            && xs.len() == 1
        {
            return self.emit_action_expr(&xs[0], scope);
        }
        // Expand `[A]_v` (`ExprKind::Stutter { action, vars, is_box: true }`) inside an action
        // conjunction (e.g. `BigNext == [NowNext]_now /\ [HCnxt]_hr /\ TNext /\ ...` in
        // MCRealTimeHourClock): distribute into `any { A /\ ..., UNCHANGED v /\ ... }`, and when
        // `A` is a named zero-arg action (like `HCnxt`), substitute `HCnxt -> true` in the `A`
        // branch and `HCnxt -> false` in the `UNCHANGED v` branch!
        {
            let conjs = split_conjuncts(expr);
            // <<A>>_v constructs the successor using A and then filters out
            // stuttering steps. Do not turn an unbound prime into a choice.
            for (i, term) in conjs.iter().enumerate() {
                if let ExprKind::Stutter { no_stutter: true, action, vars } = &term.kind
                    && let Some(change) = self.frame_test(vars, true)
                    && self.complete_fair_action(&self.inline_step_action(action, 8))
                {
                    let mut path: Vec<_> = conjs.iter().copied().cloned().collect();
                    path.splice(i..=i, [(**action).clone(), change]);
                    return self
                        .emit_action_expr(&Expr::new(ExprKind::ConjList(path), expr.span), scope);
                }
            }
            if let Some(sidx) = conjs
                .iter()
                .position(|c| matches!(&c.kind, ExprKind::Stutter { no_stutter: false, .. }))
            {
                let ExprKind::Stutter { action: st_act, vars: st_vars, .. } = &conjs[sidx].kind
                else {
                    unreachable!()
                };
                let act_name_opt = match &st_act.kind {
                    ExprKind::Ident(n) => Some(n.clone()),
                    _ => None,
                };
                let mut rest_true: Vec<Expr> = Vec::new();
                let mut rest_false: Vec<Expr> = Vec::new();
                for (i, c) in conjs.iter().enumerate() {
                    if i == sidx {
                        rest_true.push((**st_act).clone());
                        rest_false.push(Expr::new(
                            ExprKind::Prefix(PrefixOp::Unchanged, st_vars.clone()),
                            c.span,
                        ));
                    } else if let Some(ref aname) = act_name_opt {
                        // Inline zero-arg action op conjuncts (e.g. `TNext` referencing `HCnxt`)
                        // before substituting `aname -> true/false`!
                        let expanded_c = if let ExprKind::Ident(cn) = &c.kind
                            && let Some(def) = self.defs.get(cn.as_str())
                            && def.params.is_empty()
                            && self.env.ops.get(cn).is_some_and(|s| s.is_action)
                        {
                            def.body.clone()
                        } else {
                            (*c).clone()
                        };
                        let mut bt = HashMap::new();
                        bt.insert(aname.clone(), Expr::new(ExprKind::Bool(true), c.span));
                        let mut bf = HashMap::new();
                        bf.insert(aname.clone(), Expr::new(ExprKind::Bool(false), c.span));
                        rest_true.push(subst_expr(&expanded_c, &bt));
                        rest_false.push(subst_expr(&expanded_c, &bf));
                    } else {
                        rest_true.push((*c).clone());
                        rest_false.push((*c).clone());
                    }
                }
                let arm_t = self
                    .emit_action_expr(&Expr::new(ExprKind::ConjList(rest_true), expr.span), scope);
                let arm_f = self
                    .emit_action_expr(&Expr::new(ExprKind::ConjList(rest_false), expr.span), scope);
                let wrap = |s: String| {
                    if s.contains(';')
                        && !s.starts_with('{')
                        && !s.starts_with("any ")
                        && !s.starts_with("if ")
                    {
                        format!("{{ {s} }}")
                    } else {
                        s
                    }
                };
                return format!("any {{ {}, {} }}", wrap(arm_t), wrap(arm_f));
            }
        }

        // Disjunction of actions -> `any { ... }` (wrap multi-statement arms in `{ ... }`).
        if is_action_disjunction(expr, self.env) {
            let arms: Vec<String> = split_disjuncts(expr)
                .into_iter()
                .map(|a| {
                    let s = self.emit_action_expr(a, scope);
                    if s.contains(';')
                        && !s.starts_with('{')
                        && !s.starts_with("any ")
                        && !s.starts_with("if ")
                    {
                        format!("{{ {s} }}")
                    } else {
                        s
                    }
                })
                .collect();
            if arms.is_empty() {
                return "require false; self".into();
            }
            if arms.len() == 1 {
                return arms.into_iter().next().unwrap();
            }
            return format!("any {{ {} }}", arms.join(", "));
        }

        // Existential wrapping an action -> `any x in S { ... }`
        if let ExprKind::Quant { kind: QuantKind::Exists, bounds, body } = &expr.kind
            && is_action_expr(body, self.env)
        {
            return self.emit_exists_action(bounds, body, &[], scope);
        }

        // Direct call to another action (`TMCommit`, `RMPrepare(rm)`).
        if let ExprKind::Ident(n) = &expr.kind
            && let Some(sig) = self.env.ops.get(n)
            && sig.is_action
            && !self.inline_subactions.contains(n)
            && let Some(sp) = self.op_names.get(n)
        {
            return format!("self.{sp}()");
        }
        if let ExprKind::Apply { callee, args } = &expr.kind
            && let ExprKind::Ident(n) = &callee.kind
            && let Some(sig) = self.env.ops.get(n)
            && sig.is_action
            && !self.inline_subactions.contains(n)
            && let Some(sp) = self.op_names.get(n).cloned()
        {
            let a_strs: Vec<String> = args
                .iter()
                .enumerate()
                .map(|(i, a)| {
                    let exp = sig.params.get(i).map(|(_, t)| t);
                    self.emit_expr(a, scope, exp)
                })
                .collect();
            return format!("self.{sp}({})", a_strs.join(", "));
        }

        if matches!(expr.kind, ExprKind::Let { .. }) && contains_action_case(expr, self.env) {
            return self.emit_case_path(expr, &[], scope);
        }

        // `LET x == e IN ActionBody`
        if matches!(expr.kind, ExprKind::Let { .. }) {
            // Unwrap nested `LET ... IN LET ... IN body` chains so pure guards in `body`
            // (e.g. `HaveQuorum` before `LET currentLease == current_lease[leader] IN LET index == ...`)
            // hoist above ALL `let` bindings, preserving TLA+ lazy `LET` evaluation!
            let mut all_defs: Vec<OpDef> = Vec::new();
            let mut cur_body = expr;
            while let ExprKind::Let { defs, body } = &cur_body.kind {
                all_defs.extend(defs.iter().cloned());
                cur_body = body;
            }
            // Interleave `let` bindings and pure guards from `body`: emit every pure guard as soon
            // as all `LET` bindings it references have been emitted (so `eState.direction /= "Stationary"`
            // runs AFTER `let e_state` and BEFORE `let getting_on = PeopleWaiting[e_state.floor, e_state.direction]`!).
            let mut pending_guards: Vec<(Expr, HashSet<String>)> = Vec::new();
            let mut kept_body = Vec::new();
            for bc in split_conjuncts(cur_body) {
                if !is_action_expr(bc, self.env) {
                    let mut refs = HashSet::new();
                    free_idents(bc, &mut refs);
                    pending_guards.push((bc.clone(), refs));
                } else {
                    kept_body.push(bc.clone());
                }
            }
            let mut stmts = Vec::new();
            let mut inner = scope.clone();
            let (eager_defs, lazy_map) = self.action_let_bindings(&all_defs, cur_body, &[]);
            if !lazy_map.is_empty() {
                for (g, refs) in &mut pending_guards {
                    *g = subst_expr(g, &lazy_map);
                    refs.clear();
                    free_idents(g, refs);
                }
                for kb in &mut kept_body {
                    *kb = subst_expr(kb, &lazy_map);
                }
            }
            for (di, ld) in eager_defs.iter().enumerate() {
                let remaining: HashSet<&str> =
                    eager_defs[di..].iter().map(|d| d.name.as_str()).collect();
                // Keep the source order of the guards. A guard that needs a
                // later binding blocks the ones after it too: hoisting a
                // demanding guard above a discriminating one changes which
                // witness fails (e.g. `IsUp(t.node)` before the transition
                // check would look up `unassigned` in `nodes`).
                let mut still_pending = Vec::new();
                let mut blocked = false;
                for (g, refs) in pending_guards {
                    if !blocked && !refs.iter().any(|r| remaining.contains(r.as_str())) {
                        if !(self.opts.optimize && matches!(g.kind, ExprKind::Bool(true))) {
                            stmts.push(self.emit_action_guard(&g, &inner));
                        }
                    } else {
                        blocked = true;
                        still_pending.push((g, refs));
                    }
                }
                pending_guards = still_pending;
                let sp = fresh_local_name(&ld.name, &inner);
                let val = self.emit_local_value(ld, expr, &mut inner, None);
                inner.bind_let(ld, sp.clone());
                stmts.push(format!("let {sp} = {val};"));
            }
            for (g, _) in pending_guards {
                if !(self.opts.optimize && matches!(g.kind, ExprKind::Bool(true))) {
                    stmts.push(self.emit_action_guard(&g, &inner));
                }
            }
            let rem_body = if kept_body.len() == 1 {
                kept_body.into_iter().next().unwrap()
            } else {
                Expr::new(ExprKind::ConjList(kept_body), cur_body.span)
            };
            let tail = self.emit_action_expr(&rem_body, &inner);
            stmts.push(tail);
            return stmts.join("\n        ");
        }

        // `IF cond THEN Act1 ELSE Act2`
        if let ExprKind::If { cond, then_br, else_br } = &expr.kind {
            let c = group_condition(self.emit_expr(cond, scope, Some(&Ty::Bool)));
            let t = self.emit_action_expr(then_br, scope);
            let e = self.emit_action_expr(else_br, scope);
            return format!("if {c} {{ {t} }} else {{ {e} }}");
        }

        if matches!(expr.kind, ExprKind::Case { .. }) {
            return self.emit_case_path(expr, &[], scope);
        }

        // General conjunction of guards, existential action conjuncts, inline sub-actions,
        // primed assignments, and UNCHANGED.
        self.emit_action_conjunction(expr, scope)
    }

    // Collect the state variables named by an UNCHANGED operand. A zero-arg
    // operator such as hudi's `lock_vars == << table_lock, fg_lock >>` names a
    // tuple of variables and must expand to each of them.
    fn unchanged_var_names(&self, value: &Expr, out: &mut Vec<String>, depth: usize) {
        if depth > 8 {
            return;
        }
        match &value.kind {
            ExprKind::TupleLit(xs) => {
                for x in xs {
                    self.unchanged_var_names(x, out, depth + 1);
                }
            }
            ExprKind::Ident(n) => {
                if self.var_set.contains(n.as_str()) {
                    out.push(n.clone());
                } else if let Some(d) = self.defs.get(n.as_str())
                    && d.params.is_empty()
                    && matches!(d.body.kind, ExprKind::TupleLit(_))
                {
                    let body = d.body.clone();
                    self.unchanged_var_names(&body, out, depth + 1);
                }
            }
            _ => {}
        }
    }

    // A missing OTHER is observable. Consume the prefix in source order, then
    // put the suffix inside each selected arm, before normal guard hoisting.
    fn emit_case_path(&mut self, first: &Expr, rest: &[Expr], scope: &Scope) -> String {
        let follow = |em: &mut Self, a: &Expr| {
            if rest.is_empty() {
                return em.emit_action_expr(a, scope);
            }
            let mut path = vec![a.clone()];
            path.extend_from_slice(rest);
            em.emit_action_expr(&Expr::new(ExprKind::ConjList(path), a.span), scope)
        };
        match &first.kind {
            ExprKind::Case { arms, other } => {
                let mut out = String::new();
                for (g, a) in arms {
                    let guard = group_condition(self.emit_expr(g, scope, Some(&Ty::Bool)));
                    let body = follow(self, a);
                    if !out.is_empty() {
                        out.push_str(" else ");
                    }
                    out.push_str(&format!("if {guard} {{ {body} }}"));
                }
                if let Some(o) = other {
                    let fallback = follow(self, o);
                    out.push_str(&format!(" else {{ {fallback} }}"));
                } else {
                    out.push_str(" else { require (choose _case_none: Bool { false }); self }");
                }
                out
            }
            ExprKind::Let { defs, body } => {
                let mut values = HashMap::new();
                for d in defs {
                    if !d.params.is_empty() || d.is_recursive {
                        return self.unresolved_expr("operator LET before action CASE".into());
                    }
                    let value = subst_expr(&d.body, &values);
                    values.insert(d.name.clone(), value);
                }
                follow(self, &subst_expr(body, &values))
            }
            ExprKind::If { cond, then_br, else_br } if is_action_expr(first, self.env) => {
                let g = group_condition(self.emit_expr(cond, scope, Some(&Ty::Bool)));
                let t = follow(self, then_br);
                let f = follow(self, else_br);
                format!("if {g} {{ {t} }} else {{ {f} }}")
            }
            ExprKind::Quant { kind: QuantKind::Exists, bounds, body }
                if is_action_expr(body, self.env) =>
            {
                self.emit_exists_action(bounds, body, rest, scope)
            }
            ExprKind::DisjList(_) | ExprKind::Infix(InfixOp::Or, _, _)
                if is_action_expr(first, self.env) =>
            {
                let arms: Vec<_> = split_disjuncts(first)
                    .into_iter()
                    .map(|a| format!("{{ {} }}", follow(self, a)))
                    .collect();
                format!("any {{ {} }}", arms.join(", "))
            }
            ExprKind::Prefix(PrefixOp::Unchanged, value) => {
                // Keep the constraint even if the chosen branch also writes v.
                let mut path = Vec::new();
                let mut names = Vec::new();
                self.unchanged_var_names(value, &mut names, 0);
                for n in names {
                    let v = Expr::new(ExprKind::Ident(n.clone()), value.span);
                    let prime =
                        Expr::new(ExprKind::Postfix(PostfixOp::Prime, Box::new(v.clone())), v.span);
                    path.push(Expr::new(
                        ExprKind::Infix(InfixOp::Eq, Box::new(prime), Box::new(v.clone())),
                        v.span,
                    ));
                }
                if path.is_empty() {
                    return self
                        .unresolved_expr("non-variable UNCHANGED before action CASE".into());
                }
                path.extend_from_slice(rest);
                self.emit_action_expr(&Expr::new(ExprKind::ConjList(path), first.span), scope)
            }
            ExprKind::Infix(op @ (InfixOp::Eq | InfixOp::In), lhs, rhs)
                if let ExprKind::Postfix(PostfixOp::Prime, var) = &lhs.kind
                    && let ExprKind::Ident(v) = &var.kind
                    && self.var_set.contains(v.as_str())
                    && !scope.primed_locals.contains_key(v) =>
            {
                // Bind once before the CASE (an empty choice stops here). Carry
                // the value into the ordinary state builder after branching.
                let mut inner = scope.clone();
                let temp = fresh_local_name(&format!("case_{v}"), scope);
                let key = format!("case-{v}");
                let ty = self.env.vars.get(v);
                let val = if *op == InfixOp::In {
                    let domain = self
                        .typed_choice_set(rhs, ty, scope)
                        .unwrap_or_else(|| self.emit_set_value(rhs, scope));
                    format!("one_of({domain})")
                } else {
                    self.emit_expr(rhs, scope, ty)
                };
                let annotation = ty
                    .filter(|t| !matches!(t, Ty::Unknown(_)))
                    .map(|t| format!(": {}", t.render()))
                    .unwrap_or_default();
                inner.primed_locals.insert(v.clone(), temp.clone());
                inner.locals.insert(key.clone(), temp.clone());
                let fixed = Expr::new(ExprKind::Ident(key), first.span);
                let mut path = rest.to_vec();
                path.push(Expr::new(
                    ExprKind::Infix(InfixOp::Eq, lhs.clone(), Box::new(fixed)),
                    first.span,
                ));
                let next =
                    self.emit_action_expr(&Expr::new(ExprKind::ConjList(path), first.span), &inner);
                format!("let {temp}{annotation} = {val}; {next}")
            }
            _ => {
                let guard = self.emit_expr(first, scope, Some(&Ty::Bool));
                let next = self.emit_action_expr(
                    &Expr::new(ExprKind::ConjList(rest.to_vec()), first.span),
                    scope,
                );
                format!("require {guard}; {next}")
            }
        }
    }

    fn emit_exists_action(
        &mut self,
        bounds: &[QuantBound],
        body: &Expr,
        extra_conjs: &[Expr],
        scope: &Scope,
    ) -> String {
        // A disabled family of actions has no successors. In particular,
        // a replacement like NoChanges(N) == {} demands neither its
        // argument nor the body of the existential. Preserve outer guards.
        if let [bound] = bounds {
            let domain = &bound.domain;
            let literal_empty_call = if let ExprKind::Apply { callee, args } = &domain.kind
                && let ExprKind::Ident(name) = &callee.kind
                && !scope.locals.contains_key(name)
                && let effective = self.env.cfg_overrides.get(name).unwrap_or(name)
                && !self.env.cfg_overrides.contains_key(effective)
                && let Some(def) = self.defs.get(effective.as_str())
                && def.params.len() == args.len()
            {
                matches!(&def.body.kind, ExprKind::SetLit(xs) if xs.is_empty())
            } else {
                false
            };
            if literal_empty_call || self.empty_binder(bounds) {
                return "require false; self".to_string();
            }
        }
        let mut inner = scope.clone();

        // Check for tagged-set splitting on `\E m \in msgs : m.type = "1a" /\ ...`!
        if bounds.len() == 1
            && bounds[0].pats.len() == 1
            && let BoundPat::Ident(mvar) = &bounds[0].pats[0]
            && let ExprKind::Ident(set_var) = &bounds[0].domain.kind
            && let Some(sv) = self.split_vars.get(set_var).cloned()
            && let Some((tag, rest_conjs)) = extract_tag_guard(body, mvar, &sv.tag_field)
            && let Some(bucket) = sv.tags.get(&tag)
        {
            let sm = to_snake(mvar);
            inner.locals.insert(mvar.clone(), sm.clone());
            let mut all_conjs: Vec<Expr> = rest_conjs.into_iter().cloned().collect();
            all_conjs.extend(extra_conjs.iter().cloned());
            let combined = Expr::new(ExprKind::ConjList(all_conjs), body.span);
            if let Some(sname) = &bucket.struct_name {
                inner.local_tys.insert(mvar.clone(), Ty::Struct(sname.clone()));
                let inner_body = self.emit_action_expr(&combined, &inner);
                return format!("any {sm} in self.{} {{ {inner_body} }}", bucket.field_name);
            } else {
                let inner_body = self.emit_action_expr(&combined, &inner);
                return format!("require self.{}; {inner_body}", bucket.field_name);
            }
        }

        // Check for non-split tagged enum destructuring: `any m in self.msgs { require let M1a { .. } = m; ... }`
        let mut destructure_stmt = None;
        let mut body_to_emit = body.clone();
        if bounds.len() == 1
            && bounds[0].pats.len() == 1
            && let BoundPat::Ident(mvar) = &bounds[0].pats[0]
            && let ExprKind::Ident(set_var) = &bounds[0].domain.kind
            && let Some(Ty::Set(elem_ty)) = self.env.vars.get(set_var)
            && let Ty::TaggedEnum(ename) = elem_ty.as_ref()
            && let Some(te) = self.env.tagged_enums.get(ename)
            && let Some((tag, rest_conjs)) = extract_tag_guard(body, mvar, &te.tag_field)
            && let Some(variant) = te.variants.iter().find(|v| v.tla_tag == tag)
        {
            let sm = to_snake(mvar);
            let ctor = self.env.format_ctor(ename, &variant.ctor_name);
            if variant.fields.is_empty() {
                destructure_stmt = Some(format!("require {sm} == {ctor};"));
            } else {
                let mut field_map = HashMap::new();
                let mut fnames = Vec::new();
                for (f, fty) in &variant.fields {
                    let lf = format!("{sm}_{}", to_snake(f));
                    fnames.push(format!("{}: {lf}", to_snake(f)));
                    field_map.insert(f.clone(), lf.clone());
                    inner.local_tys.insert(lf, fty.clone());
                }
                inner.destructured_fields.insert(mvar.clone(), field_map);
                destructure_stmt =
                    Some(format!("require let {ctor} {{ {} }} = {sm};", fnames.join(", ")));
            }
            body_to_emit =
                Expr::new(ExprKind::ConjList(rest_conjs.into_iter().cloned().collect()), body.span);
        }

        // In \E s \in SUBSET S : s = {} /\ A, only {} reaches A.
        // Keep the guard and evaluate S once. Looking past any preceding
        // predicate could skip an error on one of the nonempty subsets.
        let first = match &body.kind {
            ExprKind::Infix(InfixOp::And, first, _) => first.as_ref(),
            ExprKind::ConjList(parts) if !parts.is_empty() => &parts[0],
            _ => body,
        };
        let bs = if self.opts.optimize
            && let [bound] = bounds
            && let [pat @ BoundPat::Ident(name)] = bound.pats.as_slice()
            && let ExprKind::Prefix(PrefixOp::Powerset, domain) = &bound.domain.kind
            && let ExprKind::Infix(InfixOp::Eq, lhs, rhs) = &first.kind
            && matches!(&lhs.kind, ExprKind::Ident(id) if id == name)
            && matches!(&rhs.kind, ExprKind::SetLit(xs) if xs.is_empty())
        {
            let value = self.emit_set_value(domain, scope);
            let local = fresh_local_name("_domain", scope);
            let var = match self.guess_expr_ty(domain, scope) {
                Some(ty @ Ty::Set(_)) => bind_pat_typed(pat, &ty, &mut inner),
                _ => bind_pat_into(pat, &mut inner),
            };
            format!("{var} in {{({{ let {local} = {value}; {local} - {local} }})}}")
        } else {
            self.emit_binders_into(bounds, scope, &mut inner)
        };
        let combined = if extra_conjs.is_empty() {
            body_to_emit
        } else {
            let mut xs = vec![body_to_emit];
            xs.extend(extra_conjs.iter().cloned());
            Expr::new(ExprKind::ConjList(xs), body.span)
        };
        let rendered_body = self.emit_action_expr(&combined, &inner);
        if let Some(ds) = destructure_stmt {
            format!("any {bs} {{ {ds} {rendered_body} }}")
        } else {
            format!("any {bs} {{ {rendered_body} }}")
        }
    }

    fn guard_body(&self, expr: &Expr, scope: &Scope) -> Option<Expr> {
        let (n, args) = match &expr.kind {
            ExprKind::Ident(n) => (n, &[][..]),
            ExprKind::Apply { callee, args } => {
                let ExprKind::Ident(n) = &callee.kind else {
                    return None;
                };
                (n, args.as_slice())
            }
            _ => return None,
        };
        let def = self.defs.get(n.as_str())?;
        let sig = self.env.ops.get(n)?;
        if scope.locals.contains_key(n)
            || def.is_recursive
            || def.params.len() != args.len()
            || def.params.iter().any(|p| p.arity != 0)
            || sig.is_action
            || sig.ret != Ty::Bool
            || self.env.cfg_overrides.contains_key(n)
        {
            return None;
        }
        // A caller's local with the same spelling as a free name in
        // the helper must not capture it during expansion.
        let mut refs = HashSet::new();
        free_idents(&def.body, &mut refs);
        for p in &def.params {
            refs.remove(&p.name);
        }
        if refs.iter().any(|id| scope.locals.contains_key(id)) {
            return None;
        }
        let bindings =
            def.params.iter().zip(args).map(|(p, a)| (p.name.clone(), a.clone())).collect();
        Some(subst_expr(&def.body, &bindings))
    }

    // Find the alternative paths through a single nested guard. The
    // condition of IF (or the premise of implication) is a value test,
    // never itself a choice. Only expand small products, to avoid turning
    // a linear sequence of tests into an exponential generated program.
    fn guard_paths(&self, expr: &Expr, scope: &Scope, depth: usize) -> Option<Vec<Expr>> {
        if depth == 0 {
            return None;
        }
        let paths = |term: &Expr| self.guard_paths(term, scope, depth - 1);
        let and = |l: Expr, r: Expr| {
            Expr::new(ExprKind::Infix(InfixOp::And, Box::new(l), Box::new(r)), expr.span)
        };
        let mut result = Vec::new();
        match &expr.kind {
            ExprKind::Ident(_) | ExprKind::Apply { .. } => {
                return paths(&self.guard_body(expr, scope)?);
            }
            ExprKind::DisjList(_) | ExprKind::Infix(InfixOp::Or, ..) => {
                for term in split_disjuncts(expr) {
                    if let Some(p) = paths(term) {
                        result.extend(p);
                    } else {
                        result.push(term.clone());
                    }
                    if result.len() > 32 {
                        return None;
                    }
                }
            }
            ExprKind::ConjList(_) | ExprKind::Infix(InfixOp::And, ..) => {
                for term in split_conjuncts(expr) {
                    let part = paths(term).unwrap_or_else(|| vec![term.clone()]);
                    if result.is_empty() {
                        result = part;
                        continue;
                    }
                    if result.len() * part.len() > 32 {
                        return None;
                    }
                    result = result
                        .into_iter()
                        .flat_map(|x| part.iter().map(move |y| and(x.clone(), y.clone())))
                        .collect();
                }
            }
            ExprKind::Case { arms, other: Some(other) } if arms.len() < depth => {
                // CASE selects the first true guard. Only its value can
                // generate alternatives, just like nested IF expressions.
                let mut selected = other.as_ref().clone();
                for (cond, branch) in arms.iter().rev() {
                    selected = Expr::new(
                        ExprKind::If {
                            cond: Box::new(cond.clone()),
                            then_br: Box::new(branch.clone()),
                            else_br: Box::new(selected),
                        },
                        expr.span,
                    );
                }
                return self.guard_paths(&selected, scope, depth);
            }
            ExprKind::If { cond, then_br, .. }
            | ExprKind::Infix(InfixOp::Implies, cond, then_br) => {
                let yes = paths(then_br);
                let other = if let ExprKind::If { else_br, .. } = &expr.kind {
                    Some(else_br.as_ref())
                } else {
                    None
                };
                let no = other.and_then(paths);
                if yes.is_none() && no.is_none() {
                    return None;
                }
                let neg = Expr::new(ExprKind::Prefix(PrefixOp::Not, cond.clone()), cond.span);
                for branch in yes.unwrap_or_else(|| vec![(**then_br).clone()]) {
                    // Keep the condition in value position even if an outer
                    // disjunction inspects the generated alternative again.
                    result.push(Expr::new(
                        ExprKind::If {
                            cond: cond.clone(),
                            then_br: Box::new(branch),
                            else_br: Box::new(Expr::new(ExprKind::Bool(false), expr.span)),
                        },
                        expr.span,
                    ));
                }
                if let Some(term) = other {
                    for branch in no.unwrap_or_else(|| vec![term.clone()]) {
                        result.push(Expr::new(
                            ExprKind::If {
                                cond: cond.clone(),
                                then_br: Box::new(Expr::new(ExprKind::Bool(false), expr.span)),
                                else_br: Box::new(branch),
                            },
                            expr.span,
                        ));
                    }
                } else {
                    result.push(neg);
                }
            }
            _ => return None,
        }
        (2..=32).contains(&result.len()).then_some(result)
    }

    // In action position a predicate call may enumerate several successors
    // with the same value. Only expand the positive conjunction spine.
    // Inside negation, equality, or an assignment it is a Boolean value.
    fn guard_conjuncts(&self, expr: &Expr, scope: &Scope, depth: usize) -> Option<Vec<Expr>> {
        if depth == 0 {
            return None;
        }
        match &expr.kind {
            ExprKind::Ident(_) | ExprKind::Apply { .. } => {
                let body = self.guard_body(expr, scope)?;
                self.guard_conjuncts(&body, scope, depth - 1)
            }
            // A named action guard can bind a local value before branching.
            // Keep that value local to each path so a conditional still
            // demands only the selected branch, and no binder is captured.
            ExprKind::Let { defs, body }
                if defs.iter().all(|d| d.params.is_empty() && !d.is_recursive) =>
            {
                let mut inner = scope.clone();
                for d in defs {
                    inner.locals.insert(d.name.clone(), to_snake(&d.name));
                }
                let Some(paths) = self.guard_paths(body, &inner, depth - 1) else {
                    // A LET around a quantifier can have a single syntactic
                    // path but many satisfying witnesses. Substitute values
                    // only at use sites and avoid capturing bound variables.
                    self.guard_conjuncts(body, &inner, depth - 1)?;
                    let mut expanded = (**body).clone();
                    for d in defs.iter().rev() {
                        expanded = subst_expr(
                            &expanded,
                            &HashMap::from([(d.name.clone(), d.body.clone())]),
                        );
                    }
                    return self.guard_conjuncts(&expanded, scope, depth - 1);
                };
                let arms = paths
                    .into_iter()
                    .map(|path| {
                        let kind = ExprKind::Let { defs: defs.clone(), body: Box::new(path) };
                        Expr::new(kind, expr.span)
                    })
                    .collect();
                Some(vec![Expr::new(ExprKind::DisjList(arms), expr.span)])
            }
            ExprKind::ConjList(_) | ExprKind::Infix(InfixOp::And, ..) => {
                let mut parts = Vec::new();
                let mut branches = false;
                for term in split_conjuncts(expr) {
                    if let Some(inner) = self.guard_conjuncts(term, scope, depth - 1) {
                        parts.extend(inner);
                        branches = true;
                    } else {
                        parts.push(term.clone());
                    }
                }
                branches.then_some(parts)
            }
            ExprKind::DisjList(_) | ExprKind::Infix(InfixOp::Or, ..) => {
                (split_disjuncts(expr).len() > 1).then(|| vec![expr.clone()])
            }
            ExprKind::Case { .. } | ExprKind::If { .. } | ExprKind::Infix(InfixOp::Implies, ..) => {
                self.guard_paths(expr, scope, depth)
                    .map(|paths| vec![Expr::new(ExprKind::DisjList(paths), expr.span)])
            }
            ExprKind::Quant { kind: QuantKind::Exists, .. } => Some(vec![expr.clone()]),
            _ => None,
        }
    }

    // A universal action guard chooses a successful branch independently
    // for each bound value. Where only one side holds that choice is forced.
    // For the remaining values, each subset gives one way to take the right
    // side. Stream those subsets instead of building all Boolean maps.
    fn universal_choices(&mut self, expr: &Expr, scope: &Scope) -> Option<(String, String)> {
        // A false premise contributes exactly one success. Neither a
        // quantified domain nor a branch below it is demanded in that case.
        if let ExprKind::Infix(InfixOp::Implies, premise, consequent) = &expr.kind {
            let (valid, both) = self.universal_choices(consequent, scope)?;
            let cond = group_condition(self.emit_expr(premise, scope, Some(&Ty::Bool)));
            return Some((
                format!("if {cond} {{ {valid} }} else {{ true }}"),
                format!("if {cond} {{ {both} }} else {{ {{}} }}"),
            ));
        }
        let ExprKind::Quant { kind: QuantKind::Forall, bounds, body } = &expr.kind else {
            return None;
        };
        let [bound] = bounds.as_slice() else {
            return None;
        };
        let [BoundPat::Ident(name)] = bound.pats.as_slice() else {
            return None;
        };
        let (premise, alternatives) = match &body.kind {
            ExprKind::Infix(InfixOp::Implies, p, alts) => (Some(p), alts.as_ref()),
            _ => (None, body.as_ref()),
        };
        let branches = guard_order::branches(alternatives)?;
        if self.empty_binder(bounds)
            || matches!(&bound.domain.kind, ExprKind::Ident(n) if self.split_vars.contains_key(n))
        {
            return None;
        }
        let mut inner = scope.clone();
        let binder = self.emit_binders_into(bounds, scope, &mut inner);
        let item = inner.locals.get(name)?.clone();
        let left = self.emit_guard_value(&branches[0], &inner);
        let right = self.emit_guard_value(&branches[1], &inner);
        let (left, right) = if let Some(p) = premise {
            let cond = self.emit_expr(p, &inner, Some(&Ty::Bool));
            // Encode a skipped element as just the left arm matching.
            (format!("({cond}) ==> ({left})"), format!("({cond}) && ({right})"))
        } else {
            (left, right)
        };
        // Both alternatives must be evaluated at each reached element.
        // 'all' stops before the next element if neither is possible.
        let predicate = format!("({left}, {right}) != (false, false)");
        let valid = self
            .ordered_all(bounds, &inner, &predicate)
            .unwrap_or_else(|| format!("all {binder} {{ {predicate} }}"));
        let both = format!("{{{item} for {binder} if ({left}) && ({right})}}");
        Some((valid, both))
    }

    /// During successor generation TLC explores every disjunct of an action
    /// guard, even when the guard only reads the current state. In a value
    /// expression the same operator still short-circuits. Choose an arm here
    /// so we preserve both evaluation errors and duplicate successors without
    /// duplicating the rest of the action for each arm.
    fn emit_action_guard(&mut self, guard: &Expr, scope: &Scope) -> String {
        if matches!(
            guard.kind,
            ExprKind::Ident(_)
                | ExprKind::Apply { .. }
                | ExprKind::Case { .. }
                | ExprKind::If { .. }
                | ExprKind::Infix(InfixOp::Implies, ..)
        ) && let Some(terms) = self.guard_conjuncts(guard, scope, 8)
        {
            return terms
                .iter()
                .map(|t| self.emit_guard_term(t, scope))
                .collect::<Vec<_>>()
                .join(" ");
        }
        self.emit_guard_term(guard, scope)
    }

    fn guard_witness(
        &mut self,
        bounds: &[QuantBound],
        scope: &Scope,
    ) -> Option<(String, String, Scope)> {
        let [bound] = bounds else { return None };
        let [BoundPat::Ident(var)] = bound.pats.as_slice() else { return None };
        if self.empty_binder(bounds)
            || matches!(&bound.domain.kind, ExprKind::Ident(n) if self.split_vars.contains_key(n) || self.builtin_domain(n))
        {
            return None;
        }
        let Ty::Set(elem) = self.guess_expr_ty(&bound.domain, scope)? else { return None };
        let domain = self.emit_set_value(&bound.domain, scope);
        let item = fresh_local_name("guard_witness", scope);
        let mut inner = scope.clone();
        inner.locals.insert(var.clone(), item.clone());
        inner.local_tys.insert(var.clone(), *elem);
        Some((item, domain, inner))
    }

    // In a positive action guard every successful assignment generates
    // a successor, even when the bound names never occur in the update.
    // Sibling domains are evaluated in the enclosing scope, but the body
    // must see all the fresh names at once.
    fn action_witnesses(
        &mut self,
        bounds: &[QuantBound],
        scope: &Scope,
    ) -> Option<(Vec<(String, String)>, Scope)> {
        if bounds.is_empty() || bounds.iter().any(|bound| {
            self.empty_binder(std::slice::from_ref(bound))
                || matches!(&bound.domain.kind, ExprKind::Ident(n) if self.split_vars.contains_key(n) || self.builtin_domain(n))
                || bound.pats.iter().any(|pat| !matches!(pat, BoundPat::Ident(_)))
        }) {
            return None;
        }
        let types = bounds
            .iter()
            .map(|bound| match self.guess_expr_ty(&bound.domain, scope)? {
                Ty::Set(elem) => Some(*elem),
                _ => None,
            })
            .collect::<Option<Vec<_>>>()?;
        let mut inner = scope.clone();
        let mut choices = Vec::new();
        for (bound, elem) in bounds.iter().zip(types) {
            let domain = self.emit_set_value(&bound.domain, scope);
            for pat in &bound.pats {
                let BoundPat::Ident(var) = pat else { return None };
                let item = fresh_local_name("guard_witness", &inner);
                choices.push((item.clone(), domain.clone()));
                inner.locals.insert(var.clone(), item);
                inner.local_tys.insert(var.clone(), elem.clone());
            }
        }
        Some((choices, inner))
    }

    // The branch not selected contributes one neutral choice. Evaluate
    // neither its domain nor its body. The tuple keeps assignments distinct
    // even when every assignment computes the same successor state.
    fn branch_witness(&mut self, arm: &Expr, scope: &Scope) -> Option<String> {
        let expanded;
        let arm = if matches!(arm.kind, ExprKind::Apply { .. } | ExprKind::Ident(_)) {
            expanded = self.guard_body(arm, scope)?;
            &expanded
        } else {
            arm
        };
        let ExprKind::Quant { kind: QuantKind::Exists, bounds, body } = &arm.kind else {
            return None;
        };
        let (choices, inner) = self.action_witnesses(bounds, scope)?;
        let predicate = self.emit_guard_value(body, &inner);
        let names = choices.iter().map(|(item, _)| item.as_str()).collect::<Vec<_>>().join(", ");
        let items = if choices.len() == 1 { names } else { format!("({names})") };
        let bindings = choices
            .iter()
            .map(|(item, domain)| format!("{item} in {domain}"))
            .collect::<Vec<_>>()
            .join(", ");
        Some(format!("{{Some({items}) for {bindings} if {predicate}}}"))
    }

    fn emit_guard_term(&mut self, guard: &Expr, scope: &Scope) -> String {
        // LET preserves action context. Inline nonrecursive value bindings
        // lazily when the body branches, so partial domains stay guarded.
        if let ExprKind::Let { defs, body } = &guard.kind
            && defs.iter().all(|d| d.params.is_empty() && !d.is_recursive)
            && self.guard_conjuncts(body, scope, 8).is_some()
        {
            let mut expanded = (**body).clone();
            for def in defs.iter().rev() {
                expanded =
                    subst_expr(&expanded, &HashMap::from([(def.name.clone(), def.body.clone())]));
            }
            return split_conjuncts(&expanded)
                .into_iter()
                .map(|term| self.emit_guard_term(term, scope))
                .collect::<Vec<_>>()
                .join(" ");
        }
        // A positive existential in an action is a choice of witness.
        // Keep it at the guard's position so an earlier failing guard
        // prevents demand, and later witnesses can still report errors.
        if let ExprKind::Quant { kind: QuantKind::Exists, bounds, body } = &guard.kind
            && let Some((choices, inner)) = self.action_witnesses(bounds, scope)
        {
            let test = split_conjuncts(body)
                .into_iter()
                .map(|term| self.emit_guard_term(term, &inner))
                .collect::<Vec<_>>()
                .join(" ");
            let prefix = choices
                .iter()
                .map(|(item, domain)| format!("let {item} = one_of({domain}); "))
                .collect::<String>();
            return format!("{prefix}{test}");
        }
        if let Some(statement) = self.universal_witnesses(guard, scope) {
            return statement;
        }
        if let Some((valid, both)) = self.universal_choices(guard, scope) {
            let path = fresh_local_name("guard_path", scope);
            return format!("require {valid}; let {path} = one_of(({both}).subsets());");
        }
        // A conditional selects one action path. Its condition is still
        // a Boolean, even when it contains a quantifier of its own.
        if let ExprKind::If { cond, then_br, .. }
        | ExprKind::Infix(InfixOp::Implies, cond, then_br) = &guard.kind
        {
            let other = match &guard.kind {
                ExprKind::If { else_br, .. } => Some(else_br.as_ref()),
                _ => None,
            };
            let yes = self.branch_witness(then_br, scope);
            let no = other.and_then(|arm| self.branch_witness(arm, scope));
            if yes.is_some() || no.is_some() {
                let take = fresh_local_name("guard_taken", scope);
                let condition = self.emit_guard_value(cond, scope);
                let mut code = format!("let {take} = {condition};");
                for (selected, choices, arm) in
                    [(true, yes, Some(then_br.as_ref())), (false, no, other)]
                {
                    let when = if selected { take.clone() } else { format!("!{take}") };
                    if let Some(values) = choices {
                        let path = fresh_local_name(
                            if selected { "then_witness" } else { "else_witness" },
                            scope,
                        );
                        code.push_str(&format!(
                            " let {path} = one_of(if {when} {{ {values} }} else {{ {{None}} }});"
                        ));
                    } else if let Some(expr) = arm {
                        let value = self.emit_guard_value(expr, scope);
                        code.push_str(&format!(" require {when} ==> ({value});"));
                    }
                }
                return code;
            }
        }
        let indices = |start, end| {
            let ids = (start..end).map(|i: usize| i.to_string()).collect::<Vec<_>>().join(", ");
            format!("{{{ids}}}")
        };
        let mut expanded = Vec::new();
        let (arms, domain) = match &guard.kind {
            ExprKind::DisjList(_) | ExprKind::Infix(InfixOp::Or, ..) => {
                for arm in split_disjuncts(guard) {
                    if let Some(paths) = self.guard_paths(arm, scope, 8) {
                        expanded.extend(paths);
                    } else {
                        expanded.push(arm.clone());
                    }
                }
                let arms = expanded.iter().collect::<Vec<_>>();
                let domain = indices(0, arms.len());
                (arms, domain)
            }
            ExprKind::If { cond, then_br, else_br } => {
                let mut arms = split_disjuncts(then_br);
                let middle = arms.len();
                arms.extend(split_disjuncts(else_br));
                if middle <= 1 && arms.len() - middle <= 1 {
                    return format!("require {};", self.emit_guard_value(guard, scope));
                }
                // Choose only among the selected branch's disjuncts. The
                // condition is evaluated once and the other branch stays lazy.
                let condition = group_condition(self.emit_expr(cond, scope, Some(&Ty::Bool)));
                let yes = indices(0, middle);
                let no = indices(middle, arms.len());
                (arms, format!("if {condition} {{ {yes} }} else {{ {no} }}"))
            }
            _ => return format!("require {};", self.emit_guard_value(guard, scope)),
        };
        if arms.len() < 2 {
            return format!("require {};", self.emit_guard_value(guard, scope));
        }
        let name = fresh_local_name("guard_arm", scope);
        let mut out = format!("let {name} = one_of({domain}); require ");
        let mut choices = String::new();
        for (i, arm) in arms.iter().enumerate() {
            let terms = split_conjuncts(arm);
            let value = if let Some((valid, both)) = self.universal_choices(arm, scope) {
                let path = fresh_local_name("guard_path", scope);
                choices.push_str(&format!(
                    " let {path} = one_of((if {name} == {i} {{ {both} }} else {{ {{}} }}).subsets());"
                ));
                valid
            } else if let Some((last, prefix)) = terms.split_last()
                && let Some(values) = self.branch_witness(last, scope)
            {
                // Every successful witness of the chosen disjunct produces
                // a successor. Unchosen arms must contribute exactly one
                // neutral choice and must not evaluate their domain.
                let path = fresh_local_name("guard_path", scope);
                choices.push_str(&format!(
                    " let {path} = one_of(if {name} == {i} {{ {values} }} else {{ {{None}} }});"
                ));
                // The preceding guard is part of this arm. It must succeed
                // before the quantifier's domain or its predicate is evaluated.
                if prefix.is_empty() {
                    "true".into()
                } else {
                    let tests = ExprKind::ConjList(prefix.iter().copied().cloned().collect());
                    self.emit_guard_value(&Expr::new(tests, arm.span), scope)
                }
            } else {
                self.emit_guard_value(arm, scope)
            };
            if i + 1 == arms.len() {
                out.push_str(&format!("{{ {value} }};"));
            } else {
                out.push_str(&format!("if {name} == {i} {{ {value} }} else "));
            }
        }
        out.push_str(&choices);
        out
    }

    // Once all successor fields are bound, a comparison involving a
    // prime tests a value. Keep the disjunction intact for predicate_from
    // below so it short-circuits and overlapping arms produce one state.
    fn bound_comparisons(&self, prefix: &[Expr], disjunction: &Expr) -> bool {
        if prefix.is_empty() || self.var_set.is_empty() {
            return false;
        }
        let mut bound = HashSet::new();
        for term in prefix {
            match &term.kind {
                ExprKind::Infix(InfixOp::Eq | InfixOp::In, lhs, _) => {
                    if let ExprKind::Postfix(PostfixOp::Prime, inner) = &lhs.kind
                        && let ExprKind::Ident(name) = &inner.kind
                        && self.var_set.contains(name.as_str())
                    {
                        bound.insert(name.clone());
                    }
                }
                ExprKind::Prefix(PrefixOp::Unchanged, inner) => {
                    collect_unchanged_vars(inner, &self.var_set, &mut bound);
                }
                _ => {}
            }
        }
        bound.len() == self.var_set.len()
            && split_disjuncts(disjunction).iter().all(|arm| {
                matches!(
                    &arm.kind,
                    ExprKind::Infix(
                        InfixOp::Eq
                            | InfixOp::Neq
                            | InfixOp::Lt
                            | InfixOp::Le
                            | InfixOp::Gt
                            | InfixOp::Ge
                            | InfixOp::In
                            | InfixOp::NotIn,
                        _,
                        _
                    )
                ) || !is_action_expr(arm, self.env)
            })
    }

    fn emit_action_conjunction(&mut self, expr: &Expr, scope: &Scope) -> String {
        // Expand inline sub-actions (like `Send(m)`) and flatten conjuncts.
        let mut flat = Vec::new();
        self.flatten_action_conjuncts(expr, &mut flat);
        // TLC evaluates a conjunction left to right and stops at a literal
        // FALSE: later conjuncts never run, so they must not demand values
        // (primed reads in particular) that the disabled branch cannot supply.
        if let Some(end) = flat.iter().position(|c| matches!(c.kind, ExprKind::Bool(false))) {
            flat.truncate(end + 1);
        }

        // Conjoined actions share a single successor. Expand through wrappers
        // too: leaving a nested action in the guard list would use it as a Bool.
        // Standalone calls remain calls. Bound the work for cyclic definitions
        // and for small definitions whose expansion would grow exponentially.
        if flat.len() >= 2 {
            let mut pending = std::mem::take(&mut flat);
            pending.reverse();
            let mut expansions = 0;
            while let Some(c) = pending.pop() {
                let (callee, args) = match &c.kind {
                    ExprKind::Apply { callee, args } => (callee.as_ref(), args.as_slice()),
                    _ => (&c, &[][..]),
                };
                if let ExprKind::Ident(n) = &callee.kind
                    && self.env.ops.get(n).is_some_and(|s| s.is_action)
                    && let Some(&def) = self.defs.get(n.as_str())
                    && !def.is_recursive
                    && def.params.len() == args.len()
                {
                    expansions += 1;
                    if expansions > 1024 {
                        return self.unresolved_expr(format!(
                            "too many nested action expansions in conjunction at {n}"
                        ));
                    }
                    let start = pending.len();
                    if args.is_empty() {
                        self.flatten_action_conjuncts(&def.body, &mut pending);
                    } else {
                        let bindings = def
                            .params
                            .iter()
                            .zip(args)
                            .map(|(p, a)| (p.name.clone(), a.clone()))
                            .collect();
                        let inlined = subst_expr(&def.body, &bindings);
                        self.flatten_action_conjuncts(&inlined, &mut pending);
                    }
                    pending[start..].reverse();
                } else {
                    flat.push(c);
                }
            }
        }

        // A standalone action call can stay a call. Merging a recursive
        // partial update with siblings would unfold it without a base case
        // at translation time, even when its runtime argument decreases.
        for c in &flat {
            let callee = match &c.kind {
                ExprKind::Apply { callee, .. } => callee.as_ref(),
                _ => c,
            };
            if let ExprKind::Ident(n) = &callee.kind
                && self.defs.get(n.as_str()).is_some_and(|d| d.is_recursive)
                && self.env.ops.get(n).is_some_and(|sig| sig.is_action)
            {
                return self.unresolved_expr(format!(
                    "cannot inline recursive action {n} into a conjunction"
                ));
            }
        }

        if flat.iter().any(|e| contains_action_case(e, self.env)) {
            return self.emit_case_path(&flat[0], &flat[1..], scope);
        }

        // If one of the conjuncts is an action-carrying `\E x \in S : Body`, hoist all pure
        // guards that don't mention `x` BEFORE `any`, and push remaining primed assignments inside!
        // Once the successor is bound an existential comparison is a
        // predicate. Its domain may itself read a prime and successful
        // witnesses must not multiply an already completed successor.
        if let Some(ex_idx) = flat.iter().enumerate().find_map(|(i, e)| {
            let ExprKind::Quant { kind: QuantKind::Exists, body, .. } = &e.kind else {
                return None;
            };
            (is_action_expr(body, self.env) && !self.bound_comparisons(&flat[..i], body))
                .then_some(i)
        }) {
            let mut ex = flat.remove(ex_idx);
            let ExprKind::Quant { bounds, .. } = &ex.kind else { unreachable!() };
            let mut bound_names = HashSet::new();
            for b in bounds {
                for p in &b.pats {
                    for n in p.names() {
                        bound_names.insert(n.to_string());
                    }
                }
            }
            let mut hoisted_guards = Vec::new();
            let mut inner_conjs = Vec::new();
            for (position, c) in flat.into_iter().enumerate() {
                if !is_action_expr(&c, self.env) {
                    // Leading guards must run before entering an existential
                    // action. Otherwise a disabled branch can demand an invalid
                    // projection or index while constructing the successor.
                    if position < ex_idx && inner_conjs.is_empty() {
                        hoisted_guards.push(c);
                        continue;
                    }
                    let mut frees = HashSet::new();
                    free_idents(&c, &mut frees);
                    if self.opts.optimize && frees.is_disjoint(&bound_names) {
                        hoisted_guards.push(c);
                        continue;
                    }
                }
                inner_conjs.push(c);
            }
            let mut stmts = Vec::new();
            for g in &hoisted_guards {
                if self.opts.optimize && matches!(g.kind, ExprKind::Bool(true)) {
                    continue;
                }
                stmts.push(self.emit_action_guard(g, scope));
            }
            // Inlining can expose a helper's existential binder with the same
            // name as a caller's parameter. Moving x' = t into that helper
            // must keep the caller's t, including inside quantified fairness.
            let mut reserved = HashSet::new();
            for c in &inner_conjs {
                free_idents(c, &mut reserved);
            }
            if !reserved.is_disjoint(&bound_names) {
                reserved.extend(bound_names);
                ex = crate::action::avoid_action_capture(&ex, reserved);
            }
            let ExprKind::Quant { bounds, body, .. } = ex.kind else { unreachable!() };
            let ex_str = self.emit_exists_action(&bounds, &body, &inner_conjs, scope);
            stmts.push(ex_str);
            return stmts.join("\n        ");
        }

        // If one of the conjuncts is an action-carrying disjunction `(arm1 \/ arm2)` (common in
        // PlusCal translations like Bakery), emit pure guards first and push remaining conjuncts
        // into each arm of `any { ... }`!
        // When multiple disjunctions coexist (like `UpdateFailureDetector(p) /\ UponSent(p)` in
        // `nbacc_ray97`), prefer splitting the one that *produces* a primed var read by another
        // conjunct (so `fd' = ...` is known as a `let fd_next` inside `UponSent(p)`!).
        if let Some(disj_idx) = {
            let disj_indices: Vec<usize> = flat
                .iter()
                .enumerate()
                .filter_map(|(i, e)| {
                    (is_action_disjunction(e, self.env) && !self.bound_comparisons(&flat[..i], e))
                        .then_some(i)
                })
                .collect();
            if disj_indices.len() <= 1 {
                disj_indices.into_iter().next()
            } else {
                // Pick the first disjunction that has NO primed var references inside pure guards
                // (i.e. a producer like `fd' = ... \/ fd' = ...` before a consumer reading `fd'[p]`).
                disj_indices
                    .iter()
                    .copied()
                    .find(|&idx| {
                        let mut read_in_guards = HashSet::new();
                        for arm in split_disjuncts(&flat[idx]) {
                            for c in split_conjuncts(arm) {
                                let is_lhs_assign = matches!(
                                    &c.kind,
                                    ExprKind::Infix(InfixOp::Eq | InfixOp::In, lhs, _)
                                    if matches!(&lhs.kind, ExprKind::Postfix(PostfixOp::Prime, _))
                                );
                                if !is_lhs_assign {
                                    primed_refs(c, &mut read_in_guards);
                                }
                            }
                        }
                        read_in_guards.is_empty()
                    })
                    .or_else(|| disj_indices.into_iter().next())
            }
        } {
            let disj = flat.remove(disj_idx);
            let mut hoisted = Vec::new();
            let mut rest = Vec::new();
            for c in flat {
                if !is_action_expr(&c, self.env) {
                    hoisted.push(c);
                } else {
                    rest.push(c);
                }
            }
            let mut stmts = Vec::new();
            for g in &hoisted {
                if self.opts.optimize && matches!(g.kind, ExprKind::Bool(true)) {
                    continue;
                }
                stmts.push(self.emit_action_guard(g, scope));
            }
            let mut disj_scope = scope.clone();
            // If `disj` reads `v'` and `rest` already has deterministic `v' = rhs` or `UNCHANGED v`,
            // bind `v` in `disj_scope.primed_locals` so arms of `disj` can read `v'`!
            let mut disj_prefs = HashSet::new();
            primed_refs(&disj, &mut disj_prefs);
            if !disj_prefs.is_empty() {
                let mut unch = HashSet::new();
                for r in &rest {
                    if let ExprKind::Prefix(PrefixOp::Unchanged, inner) = &r.kind {
                        collect_unchanged_vars(inner, &self.var_set, &mut unch);
                    }
                }
                for uv in unch {
                    if disj_prefs.contains(&uv)
                        && let Some(sname) = self.var_names.get(&uv)
                    {
                        disj_scope.primed_locals.insert(uv, format!("self.{sname}"));
                    }
                }
            }
            let arms: Vec<String> = split_disjuncts(&disj)
                .into_iter()
                .map(|arm| {
                    let combined = if rest.is_empty() {
                        arm.clone()
                    } else {
                        let mut xs = vec![arm.clone()];
                        xs.extend(rest.iter().cloned());
                        Expr::new(ExprKind::ConjList(xs), arm.span)
                    };
                    let s = self.emit_action_expr(&combined, &disj_scope);
                    if s.contains(';')
                        && !s.starts_with('{')
                        && !s.starts_with("any ")
                        && !s.starts_with("if ")
                    {
                        format!("{{ {s} }}")
                    } else {
                        s
                    }
                })
                .collect();
            stmts.push(format!("any {{ {} }}", arms.join(", ")));
            return stmts.join("\n        ");
        }

        // `P => Action` is `IF P THEN Action ELSE TRUE`. The vacuous side
        // adds no assignments; sibling conjuncts still have to determine the
        // successor, as they do for an ordinary IF.
        if let Some(imp_idx) = flat.iter().position(|e| {
            matches!(
                &e.kind,
                ExprKind::Infix(InfixOp::Implies, premise, consequent)
                    if !is_action_expr(premise, self.env) && is_action_expr(consequent, self.env)
            )
        }) {
            let imp = flat.remove(imp_idx);
            let ExprKind::Infix(_, premise, consequent) = imp.kind else { unreachable!() };
            let rewritten = Expr::new(
                ExprKind::If {
                    cond: premise,
                    then_br: consequent,
                    else_br: Box::new(Expr::new(ExprKind::Bool(true), imp.span)),
                },
                imp.span,
            );
            flat.insert(imp_idx, rewritten);
        }

        // If one of the conjuncts is an action-carrying `IF cond THEN Act1 ELSE Act2`, emit pure
        // guards first and push remaining conjuncts into both branches!
        if let Some(if_idx) = flat.iter().position(|e| {
            matches!(&e.kind, ExprKind::If { then_br, else_br, .. } if is_action_expr(then_br, self.env) || is_action_expr(else_br, self.env))
        }) {
            let if_e = flat.remove(if_idx);
            let ExprKind::If { cond, then_br, else_br } = if_e.kind else {
                unreachable!()
            };
            let mut hoisted = Vec::new();
            let mut rest = Vec::new();
            for c in flat {
                if !is_action_expr(&c, self.env) {
                    hoisted.push(c);
                } else {
                    rest.push(c);
                }
            }
            let mut stmts = Vec::new();
            for g in &hoisted {
                if self.opts.optimize && matches!(g.kind, ExprKind::Bool(true)) {
                    continue;
                }
                stmts.push(self.emit_action_guard(g, scope));
            }
            // If `cond` or a branch references primed variables (like Boulanger's `IF unchecked'[p] = {}`
            // or Sailfish's `IF r > 2 THEN LET votes == { ... \in es' }`), hoist any deterministic
            // `v' = rhs` from `rest` (including inside sibling `LET`s) BEFORE the `if` as `let v_next = rhs;`!
            let mut cond_prefs = HashSet::new();
            primed_refs(&cond, &mut cond_prefs);
            primed_refs(&then_br, &mut cond_prefs);
            primed_refs(&else_br, &mut cond_prefs);
            let mut if_scope = scope.clone();
            if !cond_prefs.is_empty() {
                // Flatten any sibling `LET d == e IN body` in `rest` that assigns a needed primed var.
                let mut expanded_rest = Vec::new();
                for r in rest {
                    if let ExprKind::Let { defs: ldefs, body: lbody } = &r.kind
                        && ldefs.iter().all(|ld| ld.params.is_empty() && !expr_has_prime(&ld.body))
                    {
                        let lconjs = split_conjuncts(lbody);
                        let assigns_needed = lconjs.iter().any(|c| {
                            matches!(
                                &c.kind,
                                ExprKind::Infix(InfixOp::Eq, lhs, _)
                                    if matches!(&lhs.kind, ExprKind::Postfix(PostfixOp::Prime, ve)
                                        if matches!(&ve.kind, ExprKind::Ident(v) if cond_prefs.contains(v)))
                            )
                        });
                        if assigns_needed {
                            for ld in ldefs {
                                let sp_n = fresh_local_name(&to_snake(&ld.name), &if_scope);
                                let lval = self.emit_expr(&ld.body, &if_scope, None);
                                if let Some(lt) = self.guess_let_ty(&ld.body, &if_scope) {
                                    if_scope.local_tys.insert(ld.name.clone(), lt);
                                }
                                if_scope.bind_let(ld, sp_n.clone());
                                stmts.push(format!("let {sp_n} = {lval};"));
                            }
                            expanded_rest.extend(lconjs.into_iter().cloned());
                            continue;
                        }
                    }
                    expanded_rest.push(r);
                }
                let mut hoisted_assigns = Vec::new();
                let mut kept_rest = Vec::new();
                for r in expanded_rest {
                    if let ExprKind::Infix(InfixOp::Eq, lhs, rhs) = &r.kind
                        && let ExprKind::Postfix(PostfixOp::Prime, var_e) = &lhs.kind
                        && let ExprKind::Ident(v) = &var_e.kind
                        && cond_prefs.contains(v)
                    {
                        hoisted_assigns.push((v.clone(), (**rhs).clone(), r.span));
                    } else {
                        kept_rest.push(r);
                    }
                }
                let mut bound_here = HashSet::new();
                for (v, rhs, sp) in hoisted_assigns {
                    let expected = self.env.vars.get(&v);
                    let val = self.emit_expr(&rhs, &if_scope, expected);
                    // Later equalities constrain the same successor. Check them
                    // before the IF so a contradiction disables both branches.
                    if !bound_here.insert(v.clone()) {
                        let prev = &if_scope.primed_locals[&v];
                        stmts.push(format!("require {prev} == ({val});"));
                        continue;
                    }
                    let next_local =
                        fresh_local_name(&format!("{}_next", self.var_names[&v]), &if_scope);
                    let annotation = Self::empty_local_annotation(&val, expected);
                    stmts.push(format!("let {next_local}{annotation} = {val};"));
                    if_scope.primed_locals.insert(v.clone(), next_local.clone());
                    // Still carry `v' = v_next` into both branches so `Self { ..self, v: v_next }` is emitted!
                    if_scope.locals.insert(next_local.clone(), next_local.clone());
                    if let Some(et) = expected {
                        if_scope.local_tys.insert(next_local.clone(), et.clone());
                    }
                    kept_rest.push(Expr::new(
                        ExprKind::Infix(
                            InfixOp::Eq,
                            Box::new(Expr::new(
                                ExprKind::Postfix(
                                    PostfixOp::Prime,
                                    Box::new(Expr::new(ExprKind::Ident(v), sp)),
                                ),
                                sp,
                            )),
                            Box::new(Expr::new(ExprKind::Ident(next_local), sp)),
                        ),
                        sp,
                    ));
                }
                rest = kept_rest;
            }
            let c_str = group_condition(self.emit_expr(&cond, &if_scope, Some(&Ty::Bool)));
            let then_comb = if rest.is_empty() {
                *then_br
            } else {
                let mut xs = vec![*then_br];
                xs.extend(rest.iter().cloned());
                Expr::new(ExprKind::ConjList(xs), if_e.span)
            };
            let else_comb = if rest.is_empty() {
                *else_br
            } else {
                let mut xs = vec![*else_br];
                xs.extend(rest.iter().cloned());
                Expr::new(ExprKind::ConjList(xs), if_e.span)
            };
            let t_str = self.emit_action_expr(&then_comb, &if_scope);
            let e_str = self.emit_action_expr(&else_comb, &if_scope);
            stmts.push(format!("if {c_str} {{ {t_str} }} else {{ {e_str} }}"));
            return stmts.join("\n        ");
        }

        // If one of the conjuncts is an action-carrying `LET`, unwrap nested `LET`s and hoist
        // pure guards first (including pure pre-guards inside `body` that don't reference any
        // `LET` binding, since TLA+ `LET` is lazy — e.g. `HaveQuorum` before `current_lease[leader]`)!
        if let Some(let_idx) = flat.iter().position(|e| matches!(&e.kind, ExprKind::Let { .. })) {
            let le = flat.remove(let_idx);
            let mut defs: Vec<OpDef> = Vec::new();
            let mut cur_body = le;
            while let ExprKind::Let { defs: more, body } = cur_body.kind {
                defs.extend(more);
                cur_body = *body;
            }
            let (zero_arg_defs, lazy) =
                self.action_let_bindings(&defs, &cur_body, &flat[..let_idx]);
            let body = if lazy.is_empty() { cur_body } else { subst_expr(&cur_body, &lazy) };
            let mut hoisted = Vec::new();
            let mut rest = Vec::new();
            for c in flat {
                if !is_action_expr(&c, self.env) {
                    hoisted.push(c);
                } else {
                    rest.push(c);
                }
            }
            let mut pending_guards: Vec<(Expr, HashSet<String>)> = Vec::new();
            let mut kept_body = Vec::new();
            for bc in split_conjuncts(&body) {
                if !is_action_expr(bc, self.env) {
                    let mut refs = HashSet::new();
                    free_idents(bc, &mut refs);
                    pending_guards.push((bc.clone(), refs));
                } else {
                    kept_body.push(bc.clone());
                }
            }
            let body = if kept_body.len() == 1 {
                kept_body.into_iter().next().unwrap()
            } else {
                Expr::new(ExprKind::ConjList(kept_body), body.span)
            };
            let mut inner = scope.clone();
            let mut stmts = Vec::new();
            for g in &hoisted {
                if self.opts.optimize && matches!(g.kind, ExprKind::Bool(true)) {
                    continue;
                }
                stmts.push(self.emit_action_guard(g, scope));
            }
            // If any `LET` def references a primed var `v'` (e.g. `LET diskPosA == lo'` in braf)
            // whose assignment `v' = rhs` is a sibling conjunct in `rest`, hoist `let v_next = rhs;`
            // into `inner.primed_locals` first!
            let mut let_primed_refs: HashSet<String> = HashSet::new();
            let let_def_names: HashSet<&str> = defs.iter().map(|d| d.name.as_str()).collect();
            for ld in &defs {
                primed_refs(&ld.body, &mut let_primed_refs);
            }
            if !let_primed_refs.is_empty() {
                // Each arm of an action IF supplies its own bindings. A
                // sibling UNCHANGED supplies the old value in this arm.
                let mut unchanged = HashSet::new();
                for rc in &rest {
                    if let ExprKind::Prefix(PrefixOp::Unchanged, fields) = &rc.kind {
                        collect_unchanged_vars(fields, &self.var_set, &mut unchanged);
                    }
                }
                for name in unchanged.intersection(&let_primed_refs) {
                    if let Some(field) = self.var_names.get(name) {
                        inner
                            .primed_locals
                            .entry(name.clone())
                            .or_insert_with(|| format!("self.{field}"));
                    }
                }
                for rc in &rest {
                    if let ExprKind::Infix(InfixOp::Eq, lhs, rhs) = &rc.kind
                        && let ExprKind::Postfix(PostfixOp::Prime, inner_v) = &lhs.kind
                        && let ExprKind::Ident(vn) = &inner_v.kind
                        && let_primed_refs.contains(vn)
                        && !inner.primed_locals.contains_key(vn)
                    {
                        let mut rids = HashSet::new();
                        free_idents(rhs, &mut rids);
                        let mut rprimed = HashSet::new();
                        primed_refs(rhs, &mut rprimed);
                        if rprimed.is_empty()
                            && !rids.iter().any(|r| let_def_names.contains(r.as_str()))
                        {
                            let v_next = fresh_local_name(&format!("{vn}_next"), &inner);
                            let v_ty = self.env.vars.get(vn);
                            let r_s = self.emit_expr(rhs, &inner, v_ty);
                            stmts.push(format!("let {v_next} = {r_s};"));
                            inner.primed_locals.insert(vn.clone(), v_next);
                        }
                    }
                }
            }
            for (di, ld) in zero_arg_defs.iter().enumerate() {
                let remaining: HashSet<&str> =
                    zero_arg_defs[di..].iter().map(|d| d.name.as_str()).collect();
                // Keep the source order of the guards. A guard that needs a
                // later binding blocks the ones after it too: hoisting a
                // demanding guard above a discriminating one changes which
                // witness fails (e.g. `IsUp(t.node)` before the transition
                // check would look up `unassigned` in `nodes`).
                let mut still_pending = Vec::new();
                let mut blocked = false;
                for (g, refs) in pending_guards {
                    if !blocked && !refs.iter().any(|r| remaining.contains(r.as_str())) {
                        if !(self.opts.optimize && matches!(g.kind, ExprKind::Bool(true))) {
                            stmts.push(self.emit_action_guard(&g, &inner));
                        }
                    } else {
                        blocked = true;
                        still_pending.push((g, refs));
                    }
                }
                pending_guards = still_pending;
                let sp = fresh_local_name(&ld.name, &inner);
                // A chosen function over 1..n used as a concatenation
                // operand is a sequence. Use that layout both inside the
                // choice predicate and at uses of its LET binding.
                let as_seq = if let ExprKind::Choose { domain: Some(d), .. } = &ld.body.kind
                    && let ExprKind::FuncSet { domain, codomain } = &d.kind
                    && matches!(&domain.kind,ExprKind::Infix(InfixOp::Range,lo,_) if matches!(lo.kind,ExprKind::Int(1)))
                    && let Some(Ty::Set(t)) = self.guess_expr_ty(codomain, &inner)
                    && split_conjuncts(&body).iter().any(|c| {
                        let ExprKind::Infix(InfixOp::Eq, _, rhs) = &c.kind else {
                            return false;
                        };
                        let ExprKind::Infix(InfixOp::Concat, a, b) = &rhs.kind else {
                            return false;
                        };
                        [a, b].iter().any(|e| matches!(&e.kind,ExprKind::Ident(n) if n == &ld.name))
                    }) {
                    Some(Ty::Seq(t))
                } else {
                    None
                };
                let val = self.emit_local_value(ld, expr, &mut inner, as_seq);
                inner.bind_let(ld, sp.clone());
                stmts.push(format!("let {sp} = {val};"));
            }
            for (g, _) in pending_guards {
                if !(self.opts.optimize && matches!(g.kind, ExprKind::Bool(true))) {
                    stmts.push(self.emit_action_guard(&g, &inner));
                }
            }
            if rest.is_empty() {
                stmts.push(self.emit_action_expr(&body, &inner));
            } else {
                let mut remaining = vec![body];
                remaining.extend(rest);
                let combined = Expr::new(ExprKind::ConjList(remaining), expr.span);
                stmts.push(self.emit_action_conjunction(&combined, &inner));
            }
            return stmts.join("\n        ");
        }

        // Partition into guards, primed assignments (`x' = e`), primed choices (`x' \in S`),
        // and unchanged vars.
        let mut guards: Vec<Expr> = Vec::new();
        let mut guards_before_assign = Vec::new();
        let mut primed_assigns: Vec<(String, Expr)> = Vec::new();
        let mut primed_choices: Vec<(String, Expr)> = Vec::new();
        let mut unchanged: HashSet<String> = HashSet::new();

        // TLC switches from constructing successors to checking a predicate
        // once every state variable has a value. Record that boundary in
        // source order, before scheduling assignments or hoisting UNCHANGED.
        // Repeated bindings of the same field do not complete the successor.
        let mut predicate_from = None;
        for c in flat {
            if predicate_from.is_none()
                && unchanged.len()
                    + primed_assigns.len()
                    + primed_choices.len()
                    + scope.primed_locals.len()
                    >= self.var_set.len()
                && self.module.variables.iter().all(|v| {
                    unchanged.contains(v)
                        || scope.primed_locals.contains_key(v)
                        || primed_assigns.iter().chain(&primed_choices).any(|(name, _)| name == v)
                })
            {
                predicate_from = Some(guards.len());
            }
            let c = if let Some((guard, frame)) = self.forall_frame(&c, scope) {
                guards.push(guard);
                frame
            } else {
                c
            };
            match &c.kind {
                ExprKind::Bool(true) if self.opts.optimize => {}
                ExprKind::Prefix(PrefixOp::Unchanged, inner) => {
                    // A named tuple such as “vars” binds its individual fields.
                    // A computed projection constrains a successor but does not bind it.
                    let mut pending = vec![inner.as_ref()];
                    let mut expanded = HashSet::new();
                    while let Some(view) = pending.pop() {
                        match &view.kind {
                            ExprKind::TupleLit(xs) => pending.extend(xs.iter().rev()),
                            ExprKind::Ident(name) if self.var_set.contains(name.as_str()) => {
                                unchanged.insert(name.clone());
                            }
                            ExprKind::Ident(name)
                                if !scope.locals.contains_key(name)
                                    && self
                                        .defs
                                        .get(name.as_str())
                                        .is_some_and(|d| d.params.is_empty()) =>
                            {
                                if expanded.insert(name) {
                                    pending.push(&self.defs[name.as_str()].body);
                                }
                            }
                            _ => {
                                let after = prime_state_vars(view, &self.var_set);
                                guards.push(Expr::new(
                                    ExprKind::Infix(
                                        InfixOp::Eq,
                                        Box::new(after),
                                        Box::new(view.clone()),
                                    ),
                                    view.span,
                                ));
                            }
                        }
                    }
                }
                ExprKind::Infix(InfixOp::Eq, lhs, rhs) => {
                    if let ExprKind::Postfix(PostfixOp::Prime, var_e) = &lhs.kind
                        && let ExprKind::Ident(v) = &var_e.kind
                        && self.var_set.contains(v.as_str())
                    {
                        if let ExprKind::Postfix(PostfixOp::Prime, read) = &rhs.kind
                            && let ExprKind::Ident(name) = &read.kind
                            && self.var_set.contains(name.as_str())
                            && !unchanged.contains(name)
                            && !scope.primed_locals.contains_key(name)
                            && !primed_assigns.iter().chain(&primed_choices).any(|(v, _)| v == name)
                        {
                            guards.push(Self::unbound_read(name, rhs.span));
                        }
                        // After a choice, equality filters the selected value.
                        // Replacing the choice with its later RHS could demand
                        // an undefined value even when the domain was empty.
                        if primed_choices.iter().any(|(name, _)| name == v) {
                            guards.push(c);
                            continue;
                        }
                        // Identity elision: `turn' = turn` -> UNCHANGED!
                        if self.opts.optimize && matches!(&rhs.kind, ExprKind::Ident(rv) if rv == v)
                        {
                            unchanged.insert(v.clone());
                            continue;
                        }
                        guards_before_assign.push(guards.len());
                        primed_assigns.push((v.clone(), (**rhs).clone()));
                        continue;
                    }
                    guards.push(c);
                }
                ExprKind::Infix(InfixOp::In, lhs, rhs) => {
                    if let ExprKind::Postfix(PostfixOp::Prime, var_e) = &lhs.kind
                        && let ExprKind::Ident(v) = &var_e.kind
                        && self.var_set.contains(v.as_str())
                    {
                        primed_choices.push((v.clone(), (**rhs).clone()));
                        continue;
                    }
                    guards.push(c);
                }
                _ => guards.push(c),
            }
        }

        let mut stmts: Vec<String> = Vec::new();
        let mut local_scope = scope.clone();

        // Any variable listed in `UNCHANGED` keeps its pre-state value `self.<var>` if referenced
        // as `v'` by another assignment in the same step (e.g. `Prisoner`'s `announced' = (count' >= ...)`).
        for uv in &unchanged {
            if let Some(sname) = self.var_names.get(uv) {
                local_scope.primed_locals.insert(uv.clone(), format!("self.{sname}"));
            }
        }

        // A later false guard must not mask an earlier undefined expression.
        // When deterministic bindings are already in dependency order, place each
        // guard immediately after its preceding bindings. Otherwise retain the
        // choice/dependency schedule below. UNCHANGED fields are already in scope.
        let assign_deps: Vec<HashSet<String>> = primed_assigns
            .iter()
            .map(|(v, rhs)| {
                let mut deps = self.primed_dependencies(rhs, scope);
                deps.remove(v);
                deps
            })
            .collect();
        let ordered = topo_sort_primed_assigns(&primed_assigns, &assign_deps);
        let interleave = primed_choices.is_empty()
            && self.split_vars.is_empty()
            && ordered.iter().map(|(v, _)| v).eq(primed_assigns.iter().map(|(v, _)| v));
        let mut between = BTreeMap::<usize, Vec<&Expr>>::new();
        let mut post_guards = Vec::new();
        let mut needed_as_let: HashSet<String> = HashSet::new();
        let mut ready: HashSet<_> = local_scope.primed_locals.keys().cloned().collect();
        let mut bound = 0;
        for (index, g) in guards.iter().enumerate() {
            if interleave {
                while guards_before_assign.get(bound).is_some_and(|&n| n <= index) {
                    ready.insert(primed_assigns[bound].0.clone());
                    bound += 1;
                }
            }
            let prefs = self.primed_dependencies(g, &local_scope);
            let predicate = predicate_from.is_some_and(|start| index >= start);
            if !predicate && post_guards.is_empty() && prefs.is_subset(&ready) {
                if bound == 0 {
                    stmts.push(self.emit_action_guard(g, &local_scope));
                } else {
                    between.entry(bound).or_default().push(g);
                }
            } else {
                needed_as_let.extend(prefs);
                if predicate && predicate_from == Some(index) {
                    // A trailing false predicate must not suppress an error in
                    // an earlier assignment, even when it reads no primed fields.
                    needed_as_let.extend(primed_assigns.iter().map(|(v, _)| v.clone()));
                }
                post_guards.push((g, predicate));
            }
        }
        needed_as_let.extend(primed_assigns.iter().take(bound).map(|(v, _)| v.clone()));

        // A membership following an assignment is a predicate on that
        // value. The reverse ordering was handled while collecting guards.
        let assigned_vars: HashSet<String> =
            primed_assigns.iter().map(|(v, _)| v.clone()).collect();
        let mut choice_post_guards: Vec<(String, Expr)> = Vec::new();
        let mut kept_choices: Vec<(String, Expr)> = Vec::new();
        let mut choice_vars = HashSet::new();
        for (v, dom) in primed_choices {
            // A second choice for the same field restricts the first.
            if assigned_vars.contains(&v) || !choice_vars.insert(v.clone()) {
                needed_as_let.insert(v.clone());
                choice_post_guards.push((v, dom));
            } else {
                kept_choices.push((v, dom));
            }
        }

        // UNCHANGED is an equality, even if another conjunct also
        // binds the field. This includes an optimized identity assignment.
        let unchanged_updates: BTreeSet<_> = unchanged
            .iter()
            .filter(|v| assigned_vars.contains(*v) || choice_vars.contains(*v))
            .collect();
        needed_as_let.extend(unchanged_updates.iter().copied().cloned());

        // Collect primed dependencies across choices & deterministic assigns (including primed 0-arg ops).
        for (_, dom) in kept_choices.iter().chain(&choice_post_guards) {
            needed_as_let.extend(self.primed_dependencies(dom, scope));
        }
        for (_, rhs) in &ordered {
            needed_as_let.extend(self.primed_dependencies(rhs, scope));
        }
        // Any state var referenced primed in a post-guard (e.g. `fd'[p] = TRUE` inside a `WF_vars`
        // subaction) that is neither assigned, chosen, nor UNCHANGED is existentially quantified over
        // its full type domain in TLA+!
        let unconstrained_primed: Vec<String> = needed_as_let
            .iter()
            .filter(|v| {
                self.var_set.contains(v.as_str())
                    && !assigned_vars.contains(*v)
                    && !choice_vars.contains(*v)
                    && !unchanged.contains(*v)
                    && !local_scope.primed_locals.contains_key(*v)
            })
            .cloned()
            .collect();
        let mut extra_type_choices: Vec<(String, String)> = Vec::new();
        for uv in unconstrained_primed {
            if let Some(ty) = self.env.vars.get(&uv) {
                let dom_str = self.set_expr_for_type(ty);
                if !dom_str.contains("TODO") {
                    choice_vars.insert(uv.clone());
                    extra_type_choices.push((uv, dom_str));
                }
            }
        }
        let mut extra_close = 0usize;
        let mut extra_field_updates: Vec<(String, String)> = Vec::new();
        for (uv, dom_str) in extra_type_choices {
            let next_local = format!("{}_next", self.var_names[&uv]);
            let f = self.var_names[&uv].clone();
            stmts.push(format!("any {next_local} in {dom_str} {{"));
            local_scope.primed_locals.insert(uv, next_local.clone());
            extra_field_updates.push((f, next_local));
            extra_close += 1;
        }
        let extra_primed: Vec<String> =
            needed_as_let.iter().filter(|n| !self.var_set.contains(n.as_str())).cloned().collect();
        // A primed state operator reads the successor fields in its body.
        // Keep those dependencies for scheduling as well as local bindings.
        let mut operator_fields = HashMap::new();
        for op_name in extra_primed {
            if let Some(&d) = self.defs.get(op_name.as_str()) {
                let fvars = self.operator_state_fields(d);
                needed_as_let.extend(fvars.iter().cloned());
                operator_fields.insert(op_name, fvars);
            }
        }

        // A choice domain can read an earlier deterministic assignment, so
        // emit independent bindings first. In topological order, every binding
        // delayed until after a choice also delays its dependents.
        let mut after_choice: HashSet<_> = kept_choices.iter().map(|(v, _)| v.clone()).collect();
        let mut pre_choice_assigns = Vec::new();
        let mut post_choice_assigns = Vec::new();
        for (v, rhs) in ordered {
            let prefs = self.primed_dependencies(&rhs, scope);
            if prefs.iter().any(|p| {
                after_choice.contains(p)
                    || operator_fields
                        .get(p)
                        .is_some_and(|fields| !fields.is_disjoint(&after_choice))
            }) {
                after_choice.insert(v.clone());
                post_choice_assigns.push((v, rhs));
            } else {
                pre_choice_assigns.push((v, rhs));
            }
        }

        let mut field_updates: Vec<(String, String)> = Vec::new();
        for (phase, batch) in [(0u8, pre_choice_assigns), (1u8, post_choice_assigns)] {
            if phase == 1 {
                // Emit nondeterministic primed choices (`x' \in S`).
                for (v, dom) in &kept_choices {
                    let next_local = format!("{}_next", self.var_names[v]);
                    let dom_s = self
                        .typed_choice_set(dom, self.env.vars.get(v), &local_scope)
                        .unwrap_or_else(|| self.emit_set_value(dom, &local_scope));
                    // An empty choice has no element from which to infer the type.
                    let ty = self
                        .env
                        .vars
                        .get(v)
                        .filter(|t| !matches!(t, Ty::Unknown(_)))
                        .filter(|_| matches!(&dom.kind, ExprKind::SetLit(xs) if xs.is_empty()))
                        .map(|t| format!(": {}", t.render()))
                        .unwrap_or_default();
                    stmts.push(format!("let {next_local}{ty} = one_of({dom_s});"));
                    local_scope.primed_locals.insert(v.clone(), next_local.clone());
                    field_updates.push((self.var_names[v].clone(), next_local));
                }
            }
            for (index, (v, rhs)) in batch.into_iter().enumerate() {
                if let Some(sv) = self.split_vars.get(&v).cloned()
                    && let Some((bucket_field, val_expr)) =
                        self.try_emit_split_insert(&sv, &rhs, &local_scope)
                {
                    field_updates.push((bucket_field, val_expr));
                    continue;
                }
                if self.split_vars.contains_key(&v) {
                    if !matches!(&rhs.kind, ExprKind::Ident(name) if name == &v) {
                        self.needs_unsplit_layout = true;
                    }
                    continue;
                }
                let expected = self.env.vars.get(&v);
                // The values selected from a set of permutations may still
                // be represented as maps. An assignment to a sequence field
                // reads every one-based key, in order. A missing key must be
                // an evaluation error, not a silently shortened sequence.
                let val = if let Some(Ty::Seq(elem)) = expected
                    && let ExprKind::Ident(id) = &rhs.kind
                    && let Some(Ty::Map(key, _)) = local_scope.local_tys.get(id)
                    && key.is_int_like()
                {
                    let map = self.emit_ident(id, &local_scope);
                    let i = fresh_local_name("_index", &local_scope);
                    let idx = self.seq_from_helpers.len();
                    let helper = self
                        .seq_from_helpers
                        .entry(elem.render())
                        .or_insert_with(|| format!("_seq_from_{idx}"));
                    format!("{helper}({map}.len(), fn({i}: Int) {{ {map}[{i}] }})")
                } else {
                    self.emit_expr(&rhs, &local_scope, expected)
                };
                let field_name = self.var_names[&v].clone();
                if let Some((_, prev_val)) = field_updates.iter().find(|(f, _)| f == &field_name) {
                    stmts.push(format!("require {prev_val} == {val};"));
                } else if needed_as_let.contains(&v) {
                    let next_local = format!("{field_name}_next");
                    let annotation = Self::empty_local_annotation(&val, expected);
                    stmts.push(format!("let {next_local}{annotation} = {val};"));
                    local_scope.primed_locals.insert(v.clone(), next_local.clone());
                    field_updates.push((field_name, next_local));
                } else {
                    field_updates.push((field_name, val));
                }
                if let Some(gs) = between.remove(&(index + 1)) {
                    for g in gs {
                        stmts.push(self.emit_action_guard(g, &local_scope));
                    }
                }
            }
        }

        // Emit post-assignment guards referencing primed variables (`!self.flag[nxt_next[p]]`).
        for v in unchanged_updates {
            let value = &local_scope.primed_locals[v];
            let field = &self.var_names[v];
            stmts.push(format!("require {value} == self.{field};"));
        }
        for (v, dom) in choice_post_guards {
            if let Some(next_local) = local_scope.primed_locals.get(&v) {
                let dom_s = self.emit_set_value(&dom, &local_scope);
                stmts.push(format!("require {next_local} in {dom_s};"));
            }
        }
        for (g, predicate) in post_guards {
            if predicate {
                let value = self.emit_expr(g, &local_scope, Some(&Ty::Bool));
                stmts.push(format!("require {value};"));
            } else {
                stmts.push(self.emit_action_guard(g, &local_scope));
            }
        }

        for (f, val) in extra_field_updates {
            if !field_updates.iter().any(|(ef, _)| ef == &f) {
                field_updates.push((f, val));
            }
        }
        // Spock's struct update copies omitted fields. TLC instead reports an
        // incomplete successor. Demand the error only after choices and guards
        // succeed, so a disabled branch cannot make exploration fail.
        if let Some(missing) = self.module.variables.iter().find(|v| {
            !assigned_vars.contains(*v)
                && !choice_vars.contains(*v)
                && !unchanged.contains(*v)
                && !scope.primed_locals.contains_key(*v)
        }) {
            let field = &self.var_names[missing];
            stmts.push(format!("require (choose _missing_next_{field}: Bool {{ false }});"));
        }
        let state_expr = if field_updates.is_empty() {
            "self".to_string()
        } else {
            let parts: Vec<String> = field_updates
                .into_iter()
                .map(|(f, val)| if f == val { f } else { format!("{f}: {val}") })
                .collect();
            format!("Self {{ ..self, {} }}", parts.join(", "))
        };
        stmts.push(state_expr);
        for _ in 0..extra_close {
            stmts.push("}".to_string());
        }
        stmts.join("\n        ")
    }

    fn try_emit_split_insert(
        &mut self,
        sv: &SplitTagVar,
        rhs: &Expr,
        scope: &Scope,
    ) -> Option<(String, String)> {
        // Match `msgs \cup { [type |-> "1a", ...] }`
        let ExprKind::Infix(InfixOp::Cup, lhs, set_rhs) = &rhs.kind else {
            return None;
        };
        let (base, elem_set) = match (&lhs.kind, &set_rhs.kind) {
            (ExprKind::Ident(n), ExprKind::SetLit(xs)) if n == &sv.tla_var && xs.len() == 1 => {
                (n, &xs[0])
            }
            (ExprKind::SetLit(xs), ExprKind::Ident(n)) if n == &sv.tla_var && xs.len() == 1 => {
                (n, &xs[0])
            }
            _ => return None,
        };
        let _ = base;
        let ExprKind::RecordLit(fields) = &elem_set.kind else {
            return None;
        };
        let (_, tag_expr) = fields.iter().find(|(k, _)| k == &sv.tag_field)?;
        let ExprKind::Str(tag) = &tag_expr.kind else {
            return None;
        };
        let bucket = sv.tags.get(tag)?;
        if fields.len() != bucket.fields.len() + 1
            || !bucket.fields.iter().all(|(name, _)| fields.iter().any(|(key, _)| key == name))
        {
            return None;
        }
        if let Some(sname) = &bucket.struct_name {
            let mut fstrs = Vec::new();
            for (bf, bty) in &bucket.fields {
                if let Some((_, fval)) = fields.iter().find(|(k, _)| k == bf) {
                    let sp_f = to_snake(bf);
                    let v = self.emit_expr(fval, scope, Some(bty));
                    if v == sp_f {
                        fstrs.push(sp_f);
                    } else {
                        fstrs.push(format!("{sp_f}: {v}"));
                    }
                }
            }
            let lit = format!("{sname} {{ {} }}", fstrs.join(", "));
            Some((bucket.field_name.clone(), format!("self.{} | {{{lit}}}", bucket.field_name)))
        } else {
            Some((bucket.field_name.clone(), "true".to_string()))
        }
    }

    // For a nonempty S and a frame independent of n, the action
    //   \A n \in S : P(n) /\ UNCHANGED vars
    // binds the same successor fields as (\A n \in S : P(n)) /\ UNCHANGED vars.
    // An empty universal binds nothing. Leave its missing-successor check intact.
    fn forall_frame(&self, expr: &Expr, scope: &Scope) -> Option<(Expr, Expr)> {
        let ExprKind::Quant { kind: QuantKind::Forall, bounds, body } = &expr.kind else {
            return None;
        };
        let [bound] = bounds.as_slice() else { return None };
        let parts = split_conjuncts(body);
        let (&frame, guards) = parts.split_last()?;
        if !matches!(frame.kind, ExprKind::Prefix(PrefixOp::Unchanged, _))
            || guards.iter().any(|g| is_action_expr(g, self.env))
        {
            return None;
        }
        let nonempty = match &bound.domain.kind {
            ExprKind::Ident(name) if !scope.locals.contains_key(name) => {
                self.cfg.constants.iter().any(|c| {
                    c.module.is_none() && c.name == *name && matches!(&c.kind,
                        crate::cfg::AssignKind::Value(crate::cfg::CfgVal::Set(xs)) if !xs.is_empty())
                })
            }
            _ => self.known_empty_set(&bound.domain) == Some(false),
        };
        let mut refs = HashSet::new();
        free_idents(frame, &mut refs);
        if !nonempty || bound.pats.iter().flat_map(BoundPat::names).any(|n| refs.contains(n)) {
            return None;
        }
        let guard = match guards {
            [] => Expr::new(ExprKind::Bool(true), body.span),
            [guard] => (*guard).clone(),
            _ => {
                Expr::new(ExprKind::ConjList(guards.iter().copied().cloned().collect()), body.span)
            }
        };
        let check = ExprKind::Quant {
            kind: QuantKind::Forall,
            bounds: bounds.clone(),
            body: Box::new(guard),
        };
        Some((Expr::new(check, expr.span), frame.clone()))
    }

    fn flatten_action_conjuncts(&self, expr: &Expr, out: &mut Vec<Expr>) {
        for c in split_conjuncts(expr) {
            // Inline zero-arg partial sub-actions like `InChan_Rcv` / `OutChan_Rcv`!
            if let ExprKind::Ident(n) = &c.kind
                && self.inline_subactions.contains(n)
                && let Some(&def) = self.defs.get(n.as_str())
                && !def.is_recursive
                && def.params.is_empty()
            {
                self.flatten_action_conjuncts(&def.body, out);
                continue;
            }
            // Inline parameterized sub-actions like `Send(m) == msgs' = msgs \cup {m}`!
            if let ExprKind::Apply { callee, args } = &c.kind
                && let ExprKind::Ident(n) = &callee.kind
                && self.inline_subactions.contains(n)
                && let Some(&def) = self.defs.get(n.as_str())
                && !def.is_recursive
            {
                let bindings: HashMap<String, Expr> = def
                    .params
                    .iter()
                    .zip(args.iter())
                    .map(|(p, a)| (p.name.clone(), a.clone()))
                    .collect();
                let inlined = subst_expr(&def.body, &bindings);
                self.flatten_action_conjuncts(&inlined, out);
                continue;
            }
            out.push(c.clone());
        }
    }

    // A primed helper can read a successor field through another
    // state-reading operator. Follow the call graph once per definition,
    // keeping formal parameters separate from free state variables.
    fn operator_state_fields(&self, def: &OpDef) -> HashSet<String> {
        let mut fields = HashSet::new();
        let mut seen = HashSet::new();
        let mut pending = vec![def];
        while let Some(op) = pending.pop() {
            if !seen.insert(op.name.as_str()) {
                continue;
            }
            let mut names = HashSet::new();
            free_idents(&op.body, &mut names);
            for param in &op.params {
                names.remove(&param.name);
            }
            for name in names {
                if self.var_set.contains(name.as_str()) {
                    fields.insert(name);
                } else if self.env.ops.get(&name).is_some_and(|sig| sig.uses_state)
                    && let Some(&nested) = self.defs.get(name.as_str())
                {
                    pending.push(nested);
                }
            }
        }
        fields
    }

    // State fields read primed inside a state-reading operator, followed
    // through the call graph. An action conjunct that calls such an operator
    // reads the successor of every field its body primes.
    fn primed_operator_fields(&self, def: &OpDef) -> HashSet<String> {
        let mut fields = HashSet::new();
        let mut seen = HashSet::new();
        let mut pending = vec![def];
        while let Some(op) = pending.pop() {
            if !seen.insert(op.name.as_str()) {
                continue;
            }
            let mut primed = HashSet::new();
            primed_refs(&op.body, &mut primed);
            for name in primed {
                if self.var_set.contains(name.as_str()) {
                    fields.insert(name);
                }
            }
            let mut names = HashSet::new();
            free_idents(&op.body, &mut names);
            for param in &op.params {
                names.remove(&param.name);
            }
            for name in names {
                if let Some(&nested) = self.defs.get(name.as_str())
                    && self.env.ops.get(&name).is_some_and(|sig| sig.uses_state && !sig.is_temporal)
                {
                    pending.push(nested);
                }
            }
        }
        fields
    }

    // Primed state a conjunct reads, directly or through a state-reading
    // operator call. Scheduling must order the conjunct after the sibling
    // that assigns those successor fields.
    fn primed_dependencies(&self, expr: &Expr, scope: &Scope) -> HashSet<String> {
        let mut deps = HashSet::new();
        primed_refs(expr, &mut deps);
        let mut names = HashSet::new();
        free_idents(expr, &mut names);
        for name in names {
            if scope.locals.contains_key(&name) {
                continue;
            }
            if let Some(&def) = self.defs.get(name.as_str())
                && self
                    .env
                    .ops
                    .get(name.as_str())
                    .is_some_and(|sig| sig.uses_state && !sig.is_temporal)
            {
                deps.extend(self.primed_operator_fields(def));
            }
        }
        deps
    }

    fn emit_primed_body(&mut self, expr: &Expr, scope: &Scope, expected: Option<&Ty>) -> String {
        let primed = prime_state_vars(expr, &self.var_set);
        let mut names = HashSet::new();
        free_idents(expr, &mut names);
        if !names.iter().any(|name| {
            self.env
                .ops
                .get(name)
                .is_some_and(|sig| sig.uses_state && !sig.is_action && !sig.is_temporal)
        }) {
            return self.emit_expr(&primed, scope, expected);
        }
        // As in Init, the fields of the state being evaluated are local
        // bindings. Inline state-reading helpers so they observe the partial
        // successor instead of dispatching methods on the predecessor.
        let mut successor = scope.clone();
        successor.in_state_method = false;
        for name in &self.module.variables {
            let value = if let Some(value) = scope.primed_locals.get(name) {
                value.clone()
            } else if scope.in_state_method {
                // A partial successor (e.g. inside ENABLED) has no value
                // for this field. An unused branch must not force the error.
                let current = self.emit_ident(name, scope);
                format!("(choose _unbound in {{{current}}} {{ false }})")
            } else {
                continue;
            };
            successor.locals.entry(name.clone()).or_insert(value);
        }
        self.emit_expr(&primed, &successor, expected)
    }

    fn record_as_map(&mut self, expr: &Expr, scope: &Scope, key: &Ty) -> Option<String> {
        // TLA+ records are functions over their original field names.
        // A named record compared with a map needs the same representation
        // as a literal. Evaluate the record once before projecting its fields.
        if matches!(key, Ty::Str | Ty::Enum(_))
            && !matches!(expr.kind, ExprKind::RecordLit(_))
            && let Some(Ty::Struct(name)) = self.guess_expr_ty(expr, scope)
            && let Some(sd) = self.env.structs.get(&name)
            && sd.projected_type().is_some()
        {
            let local = fresh_local_name("_as_map", scope);
            let record = self.emit_expr(expr, scope, None);
            let entries = sd
                .fields
                .iter()
                .map(|(field, _)| {
                    let label = Expr::new(ExprKind::Str(field.clone()), expr.span);
                    let k = self.emit_expr(&label, scope, Some(key));
                    format!("{k} -> {local}.{}", to_snake(field))
                })
                .collect::<Vec<_>>();
            return Some(format!("({{ let {local} = {record}; {{ {} }} }})", entries.join(", ")));
        }
        None
    }

    fn emit_expr(&mut self, expr: &Expr, scope: &Scope, expected: Option<&Ty>) -> String {
        if let Some(Ty::Map(key, _)) = expected
            && let Some(map) = self.record_as_map(expr, scope, key)
        {
            return map;
        }
        // A finite recursive step can nest a quantifier and several arithmetic
        // nodes per iteration. Keep the large general-purpose match frames
        // off that recursive path, especially in unoptimized builds.
        let raw = match &expr.kind {
            ExprKind::Quant { kind, bounds, body } => self.emit_quant(*kind, bounds, body, scope),
            ExprKind::Infix(op, lhs, rhs) => match op {
                InfixOp::Add | InfixOp::Sub | InfixOp::Mul | InfixOp::Div | InfixOp::Mod => {
                    self.emit_plain_infix(op, lhs, rhs, scope, expected)
                }
                _ => self.emit_infix(op, lhs, rhs, scope, expected),
            },
            _ => self.emit_expr_inner(expr, scope, expected),
        };
        self.coerce_expr(expr, scope, expected, raw)
    }

    fn coerce_expr(
        &mut self,
        expr: &Expr,
        scope: &Scope,
        expected: Option<&Ty>,
        raw: String,
    ) -> String {
        // A string-set enum passed where a plain `String` is expected (e.g. a
        // parameter unified with a literal outside the enum's closed set):
        // recover the original TLA+ string from the variant.
        if matches!(expected, Some(Ty::Str))
            && !matches!(expr.kind, ExprKind::Str(_))
            && let Some(Ty::Enum(en)) = self.guess_expr_ty(expr, scope)
            && let Some(ed) = self.env.enums.get(&en)
        {
            let arms: Vec<String> = ed
                .variants
                .iter()
                .map(|(tla, v)| {
                    let ctor = self.env.format_ctor(&en, v);
                    format!("{ctor} => {:?}", tla)
                })
                .collect();
            return format!("(match {raw} {{ {} }})", arms.join(", "));
        }

        // 1. Disjoint Sum wrapping/unwrapping (`expected = Ty::Sum(sn)` vs concrete variant type `T`,
        //    Sum-subset coercion `DictVal -> RetVal`, or `expected = T` vs `Ty::Sum(sn)`).
        // Branches already receive the expected sum type. Wrapping the
        // whole conditional again would put a sum in its own payload.
        if let Some(Ty::Sum(sn)) = expected
            && !matches!(expr.kind, ExprKind::If { .. } | ExprKind::Case { .. })
        {
            let gty =
                self.guess_expr_ty(expr, scope).or_else(|| scalar_syntax(expr)).or_else(|| {
                    // An unambiguous raw string can identify the tuple variant
                    // even when context-free tuple inference declines to guess.
                    let ExprKind::TupleLit(parts) = &expr.kind else {
                        return None;
                    };
                    if !self.env.enums.is_empty()
                        || !self.env.str_atom_members.is_empty()
                        || parts.len() < 2
                    {
                        return None;
                    }
                    parts
                        .iter()
                        .map(|p| self.guess_expr_ty(p, scope).or_else(|| scalar_syntax(p)))
                        .collect::<Option<Vec<_>>>()
                        .map(Ty::Tuple)
                });
            if let Some(Ty::Sum(s2)) = &gty
                && s2 != sn
                && let Some(sd2) = self.env.sums.get(s2)
                && sd2.variants.iter().all(|(_, vt)| self.env.find_sum_variant(sn, vt).is_some())
            {
                let arms: Vec<String> = sd2
                    .variants
                    .iter()
                    .map(|(c2, vt)| {
                        let (c1, _) = self.env.find_sum_variant(sn, vt).unwrap();
                        let fq2 = self.env.format_ctor(s2, c2);
                        let fq1 = self.env.format_ctor(sn, &c1);
                        format!("{fq2} {{ val }} => {fq1} {{ val }}")
                    })
                    .collect();
                return format!("(match {raw} {{ {} }})", arms.join(", "));
            }
            if !matches!(&gty, Some(Ty::Sum(s2)) if s2 == sn)
                && let Some(et) = gty
                && let Some((ctor, _)) = self.env.find_sum_variant(sn, &et)
            {
                let fq = self.env.format_ctor(sn, &ctor);
                return format!("({fq} {{ val: {raw} }})");
            }
        } else if let Some(Ty::Option(inner)) = expected
            && let Ty::Sum(sn) = inner.as_ref()
            && !matches!(expr.kind, ExprKind::If { .. } | ExprKind::Case { .. })
            && raw != "None"
            && !raw.starts_with("Some(")
        {
            let gty = self.guess_expr_ty(expr, scope);
            if let Some(Ty::Sum(s2)) = &gty
                && s2 != sn
                && let Some(sd2) = self.env.sums.get(s2)
                && sd2.variants.iter().all(|(_, vt)| self.env.find_sum_variant(sn, vt).is_some())
            {
                let arms: Vec<String> = sd2
                    .variants
                    .iter()
                    .map(|(c2, vt)| {
                        let (c1, _) = self.env.find_sum_variant(sn, vt).unwrap();
                        let fq2 = self.env.format_ctor(s2, c2);
                        let fq1 = self.env.format_ctor(sn, &c1);
                        format!("{fq2} {{ val }} => Some({fq1} {{ val }})")
                    })
                    .collect();
                return format!("(match {raw} {{ {} }})", arms.join(", "));
            }
            if let Some(Ty::Option(et)) = &gty
                && !matches!(et.as_ref(), Ty::Sum(s2) if s2 == sn)
                && let Some((ctor, _)) = self.env.find_sum_variant(sn, et)
            {
                let fq = self.env.format_ctor(sn, &ctor);
                return format!(
                    "(match {raw} {{ Some(_v) => Some({fq} {{ val: _v }}), None => None }})"
                );
            }
            if !matches!(&gty, Some(Ty::Option(_)))
                && !matches!(&gty, Some(Ty::Sum(s2)) if s2 == sn)
                && let Some(et) = gty
                && let Some((ctor, _)) = self.env.find_sum_variant(sn, &et)
            {
                let fq = self.env.format_ctor(sn, &ctor);
                return format!("Some({fq} {{ val: {raw} }})");
            }
        } else if let Some(Ty::Option(want)) = expected
            && matches!(want.as_ref(), Ty::Struct(_))
            && !matches!(
                expr.kind,
                ExprKind::If { .. } | ExprKind::Case { .. } | ExprKind::Let { .. }
            )
            && let Some(Ty::Option(got)) = self.guess_expr_ty(expr, scope)
            && let Ty::Sum(sn) = got.as_ref()
            && let Some((ctor, _)) = self.env.find_sum_variant(sn, want)
        {
            let fq = self.env.format_ctor(sn, &ctor);
            let absent = missing_field_value(&Ty::Option(want.clone()));
            return format!(
                "(match {raw} {{ Some({fq} {{ val }}) => Some(val), None => None, _ => ({absent}) }})"
            );
        } else if let Some(exp_ty) = expected
            && !matches!(exp_ty, Ty::Unknown(_) | Ty::Sum(_) | Ty::Option(_))
            && !matches!(expr.kind, ExprKind::If { .. } | ExprKind::Case { .. })
            && !raw.starts_with(&format!("(choose _fv: {}", exp_ty.render()))
            && let Some(Ty::Sum(sn)) = self.guess_expr_ty(expr, scope)
            && let Some((ctor, vty)) = self.env.find_sum_variant(&sn, exp_ty)
        {
            let fq = self.env.format_ctor(&sn, &ctor);
            let def_s = missing_field_value(&vty);
            return format!("(match {raw} {{ {fq} {{ val }} => val, _ => ({def_s}) }})");
        } else if let Some(exp_ty) = expected
            && !matches!(exp_ty, Ty::Unknown(_) | Ty::Sum(_) | Ty::Option(_))
            && let Some(Ty::Option(inner)) = self.guess_expr_ty(expr, scope)
            && let Ty::Sum(sn) = inner.as_ref()
            && let Some((ctor, vty)) = self.env.find_sum_variant(sn, exp_ty)
        {
            let fq = self.env.format_ctor(sn, &ctor);
            let def_s = self.emit_default_val(&vty);
            return format!("(match {raw} {{ Some({fq} {{ val }}) => val, _ => ({def_s}) }})");
        }

        // A named tuple can also be passed as a TLA+ function. Its domain
        // is 1..Len(tuple) even when a caller only reads some of those keys.
        if let Some(Ty::Map(key, _)) = expected
            && key.is_int_like()
            && matches!(expr.kind, ExprKind::Ident(_))
            && let Some(Ty::Tuple(ts)) = self.guess_expr_ty(expr, scope)
            && !ts.is_empty()
        {
            let name = fresh_local_name("_tuple", scope);
            let entries =
                (0..ts.len()).map(|i| format!("{} -> {name}.{i}", i + 1)).collect::<Vec<_>>();
            return format!("{{ let {name} = {raw}; {{{}}} }}", entries.join(", "));
        }

        // Coerce a homogeneous tuple `(T, T, ...)` into `Seq<T>` when `Seq<_>` is expected
        // (e.g. `sumList(tup)` where `tup \in (0..a) \X (0..b) \X (0..c)` in glowingRaccoon/product!).
        if let Some(Ty::Seq(_)) = expected
            && let Some(Ty::Tuple(ts)) = self.guess_expr_ty(expr, scope)
            && !ts.is_empty()
            && matches!(expr.kind, ExprKind::Ident(_))
        {
            let elems: Vec<String> = (0..ts.len()).map(|i| format!("{raw}.{i}")).collect();
            return format!("[{}]", elems.join(", "));
        }

        // A zero-arg operator that is an empty function (`EmptyF == [x \in {} |-> 42]`)
        // carries its own `Map<K, Int>` type at its definition site, which cannot
        // match every consumer. Re-emit the empty function at the expected map type.
        if let Some(Ty::Map(_, _)) = expected
            && let ExprKind::Ident(n) = &expr.kind
            && let Some(&d) = self.defs.get(n.as_str())
            && d.params.is_empty()
            && let ExprKind::FuncLit { bounds, .. } = &d.body.kind
            && self.empty_binder(bounds)
        {
            let body = d.body.clone();
            return self.emit_expr(&body, scope, expected);
        }

        // A TLA+ sequence *is* a function on `1..Len`, so an integer-keyed
        // function such as ObjWAL's `[pos \in remaming |-> entries[pos]]`
        // reads back into sequence layout when a `Seq<T>` is expected. Take the
        // present keys in ascending order, since the map may be sparse.
        if let Some(Ty::Seq(elem)) = expected
            && matches!(
                expr.kind,
                ExprKind::FuncLit { .. } | ExprKind::Ident(_) | ExprKind::Except { .. }
            )
            // Only rewrite a function that emitted as a map; one-based
            // functions and `DOMAIN seq` domains already emit as sequences.
            && raw.starts_with('{')
            && let Some(Ty::Map(k, v)) = self.guess_expr_ty(expr, scope)
            && k.is_int_like()
            && &v == elem
        {
            let elem_ty_str = elem.render();
            let idx = self.map_seq_helpers.len();
            let helper = self
                .map_seq_helpers
                .entry(elem_ty_str.clone())
                .or_insert_with(|| format!("_map_seq_{idx}"))
                .clone();
            let m = fresh_local_name("_map", scope);
            return format!("{{ let {m}: Map<Int, {elem_ty_str}> = {raw}; {helper}({m}) }}");
        }

        // Project an `Option<Sum>` onto one of its variant payloads when the
        // consumer wants `Option<Variant>`, as SwarmKit's
        // `node |-> IF vslot \in Node THEN vslot ELSE None` does with
        // `vslot: Option<Node \cup Slot>`.
        if let Some(Ty::Option(opt_inner)) = expected
            && !matches!(opt_inner.as_ref(), Ty::Sum(_) | Ty::Option(_) | Ty::Unknown(_))
            && !matches!(expr.kind, ExprKind::If { .. } | ExprKind::Case { .. })
            && let Some(Ty::Option(got_inner)) = self.guess_expr_ty(expr, scope)
            && let Ty::Sum(sn) = got_inner.as_ref()
            && let Some((ctor, vty)) = self.env.find_sum_variant(sn, opt_inner)
            && &vty == opt_inner.as_ref()
        {
            let fq = self.env.format_ctor(sn, &ctor);
            return format!("(match {raw} {{ Some({fq} {{ val }}) => Some(val), _ => None }})");
        }

        // Auto-wrap plain value into `Some(v)` when expected type is `Option<T>` and expr isn't
        // already `None` or an `Option<T>` variable!
        if let Some(Ty::Option(opt_inner)) = expected {
            let already_option = matches!(&expr.kind, ExprKind::Ident(n) if self.env.sentinels.contains_key(n))
                || matches!(&expr.kind, ExprKind::Ident(n) if matches!(scope.local_tys.get(n), Some(Ty::Option(_))))
                || matches!(&expr.kind, ExprKind::Ident(n) if matches!(self.env.vars.get(n), Some(Ty::Option(_))))
                || matches!(&expr.kind, ExprKind::FuncApply { base, .. } if self.is_option_valued_map(base, scope))
                || matches!(&expr.kind, ExprKind::FieldAccess(base, f) if self.is_option_field(base, f, scope))
                || matches!(self.guess_expr_ty(expr, scope), Some(Ty::Option(_)))
                || matches!(
                    &expr.kind,
                    ExprKind::If { .. } | ExprKind::Case { .. } | ExprKind::Let { .. }
                )
                || raw == "None"
                || raw.starts_with("Some(");
            if !already_option {
                if let Ty::Sum(sum_name) = opt_inner.as_ref()
                    && let Some(got_ty) = self.guess_expr_ty(expr, scope)
                    && !matches!(got_ty, Ty::Sum(_))
                    && let Some((ctor, _)) = self.env.find_sum_variant(sum_name, &got_ty)
                {
                    let fq = self.env.format_ctor(sum_name, &ctor);
                    return format!("Some({fq} {{ val: {raw} }})");
                }
                return format!("Some({raw})");
            }
        } else if let Some(exp_ty) = expected
            && !matches!(exp_ty, Ty::Unknown(_))
            && !matches!(
                expr.kind,
                ExprKind::If { .. }
                    | ExprKind::Case { .. }
                    | ExprKind::Let { .. }
                    | ExprKind::Except { .. }
            )
            && !(matches!(&expr.kind, ExprKind::Ident(n)
                if !scope.in_state_method
                    && self.defs.get(n.as_str()).is_some_and(|d| d.params.is_empty() && matches!(d.body.kind, ExprKind::Choose { .. }))))
            && let Some(Ty::Option(inner)) = self.guess_expr_ty(expr, scope)
            && raw != "None"
            && !raw.starts_with("Some(")
        {
            // `Option<SumA>` into a wider `SumB` (SwarmKit's `slot |-> vslot`
            // reading `Option<Node \cup Slot \cup {unassigned}>` as `SlotVal`).
            if let Ty::Sum(s2) = inner.as_ref()
                && let Ty::Sum(sn) = exp_ty
                && s2 != sn
                && let Some(sd2) = self.env.sums.get(s2)
                && let Some(sd_n) = self.env.sums.get(sn)
            {
                // Project the variants the target sum shares. A guard such as
                // SwarmKit's `vslot \in Slot` means only those variants reach
                // this point; any other is an unreachable default.
                let arms: Vec<String> = sd2
                    .variants
                    .iter()
                    .filter_map(|(c2, vt)| {
                        let (c1, _) = self.env.find_sum_variant(sn, vt)?;
                        let fq2 = self.env.format_ctor(s2, c2);
                        let fq1 = self.env.format_ctor(sn, &c1);
                        Some(format!("Some({fq2} {{ val }}) => {fq1} {{ val }}"))
                    })
                    .collect();
                if !arms.is_empty() && !sd_n.variants.is_empty() {
                    return format!(
                        "(match {raw} {{ {}, Some(_o) => (choose _d: {sn} {{ false }}), None => (choose _d: {sn} {{ false }}) }})",
                        arms.join(", ")
                    );
                }
            }
            // Auto-unwrap `Option<T>` when a non-Option `T` is expected (including non-finite
            // `Option<Int>` via `match` and `Option<Sum>` -> `T`!).
            let unwrapped = if inner.is_finite_type(self.env) {
                format!(
                    "(match {raw} {{ Some(_opt_v) => _opt_v, None => (choose _opt_v: {} {{ false }}) }})",
                    inner.render()
                )
            } else {
                let def_s = self.emit_default_val(&inner);
                format!("(match {raw} {{ Some(_opt_v) => _opt_v, None => ({def_s}) }})")
            };
            if let Ty::Sum(sn) = inner.as_ref()
                && !matches!(exp_ty, Ty::Sum(_))
                && let Some((ctor, vty)) = self.env.find_sum_variant(sn, exp_ty)
            {
                let fq = self.env.format_ctor(sn, &ctor);
                return format!(
                    "(match {unwrapped} {{ {fq} {{ val }} => val, _ => choose _d: {} {{ false }} }})",
                    vty.render()
                );
            }
            return unwrapped;
        }
        // Auto-wrap `Set<T>` into `Set<Option<T>>` via `{ Some(_ov) for _ov in raw }`!
        if let Some(Ty::Set(exp_elem)) = expected
            && let Ty::Option(inner) = exp_elem.as_ref()
            && !matches!(
                expr.kind,
                ExprKind::SetLit(_)
                    | ExprKind::SetMap { .. }
                    | ExprKind::RecordSet(_)
                    | ExprKind::Let { .. }
                    | ExprKind::Infix(InfixOp::Cup | InfixOp::SetMinus | InfixOp::Cap, _, _)
                    | ExprKind::If { .. }
                    | ExprKind::Case { .. }
            )
            // Inlined operators already pass the expected type to the body.
            && !matches!(&expr.kind, ExprKind::Apply { callee, .. }
                if matches!(&callee.kind, ExprKind::Ident(name) if self.env.polymorphic_ops.contains(name)))
            && let Some(Ty::Set(got_elem)) = self.guess_expr_ty(expr, scope)
            && !matches!(got_elem.as_ref(), Ty::Option(_))
            && (got_elem.as_ref() == inner.as_ref()
                || (got_elem.is_int_like() && inner.is_int_like()))
        {
            return format!("{{ Some(_ov) for _ov in {raw} }}");
        }
        // Dead fallback `ELSE m` returning a different `TaggedEnum` than expected
        // (e.g. `EWD998ChanInbox` projecting rich `Message` onto stripped `EWD998ChanMessage`):
        // emit the expected tagged enum's default variant.
        if let Some(Ty::TaggedEnum(exp_te)) = expected
            && matches!(expr.kind, ExprKind::Ident(_) | ExprKind::FuncApply { .. })
            && let Some(Ty::TaggedEnum(got_te)) = self.guess_expr_ty(expr, scope)
            && got_te != *exp_te
        {
            return self.emit_default_val(&Ty::TaggedEnum(exp_te.clone()));
        }
        // Auto-unwrap `Set<Option<T>>` into `Set<T>` via `{ match _ov { Some(_v) => _v, None => def } for _ov in raw }`!
        if let Some(Ty::Set(exp_elem)) = expected
            && !matches!(exp_elem.as_ref(), Ty::Option(_))
            && !matches!(
                expr.kind,
                ExprKind::SetLit(_) | ExprKind::If { .. } | ExprKind::Case { .. }
            )
            && let Some(Ty::Set(got_elem)) = self.guess_expr_ty(expr, scope)
            && let Ty::Option(inner) = got_elem.as_ref()
            && (inner.as_ref() == exp_elem.as_ref()
                || (inner.is_int_like()
                    && (exp_elem.is_int_like() || matches!(exp_elem.as_ref(), Ty::Unknown(_)))))
        {
            let def_s = self.emit_default_val(exp_elem);
            // Annotate the binder: the source comprehension's own element
            // type may be absent (e.g. a field read from a sentinel-collapsed
            // record), leaving `Some(_v)` with nothing to resolve against.
            let ov_ty = Ty::Option(inner.clone()).render();
            return format!(
                "{{ (match _ov {{ Some(_v) => _v, None => ({def_s}) }}) for _ov in ({{ let _ovs: Set<{ov_ty}> = {raw}; _ovs }}) }}"
            );
        }
        // Auto-wrap `Set<Member>` into `Set<Sum>` via `{ Ctor { val: _sv } for _sv in raw }`!
        if let Some(Ty::Set(exp_elem)) = expected
            && let Ty::Sum(sum_name) = exp_elem.as_ref()
            && !matches!(
                expr.kind,
                ExprKind::SetLit(_)
                    | ExprKind::SetMap { .. }
                    | ExprKind::RecordSet(_)
                    | ExprKind::Infix(InfixOp::Cup | InfixOp::SetMinus | InfixOp::Cap, _, _)
                    | ExprKind::If { .. }
                    | ExprKind::Case { .. }
            )
            && let Some(Ty::Set(got_elem)) = self.guess_expr_ty(expr, scope)
            && got_elem.as_ref() != exp_elem.as_ref()
            && let Some((ctor, _)) = self.env.find_sum_variant(sum_name, &got_elem)
        {
            let fq = self.env.format_ctor(sum_name, &ctor);
            if matches!(expr.kind, ExprKind::SetFilter { .. })
                || !raw.contains(&format!("{fq} {{ val:"))
            {
                return format!("{{ {fq} {{ val: _sv }} for _sv in {raw} }}");
            }
        }
        raw
    }

    fn is_option_valued_map(&self, base: &Expr, scope: &Scope) -> bool {
        if let Some(Ty::Map(_, v)) = self.guess_expr_ty(base, scope) {
            return matches!(v.as_ref(), Ty::Option(_));
        }
        false
    }

    // A field may be present unconditionally in one record shape, while
    // another shape also permits a sentinel. Both projections need one
    // representation, independent of constructor order.
    fn shared_optional_field(&self, sum: &str, field: &str) -> Option<Ty> {
        let mut plain = None;
        let mut opt = None;
        for (_, variant) in &self.env.sums.get(sum)?.variants {
            let Ty::Struct(record) = variant else { return None };
            let Some((_, ty)) =
                self.env.structs.get(record)?.fields.iter().find(|(name, _)| name == field)
            else {
                continue;
            };
            let (base, slot) = match ty {
                Ty::Option(inner) => (inner.as_ref(), &mut opt),
                other => (other, &mut plain),
            };
            if slot.replace(base).is_some_and(|old| old != base) {
                return None;
            }
        }
        let inner = opt?;
        (plain? == inner).then(|| Ty::Option(Box::new(inner.clone())))
    }

    fn is_option_field(&self, base: &Expr, field: &str, scope: &Scope) -> bool {
        if let ExprKind::Ident(n) = &base.kind
            && let Some(Ty::Struct(sn)) = scope.local_tys.get(n)
        {
            if let Some(sd) = self.env.structs.get(sn)
                && let Some((_, ft)) = sd.fields.iter().find(|(k, _)| k == field)
            {
                return matches!(ft, Ty::Option(_));
            }
            for sv in self.split_vars.values() {
                for b in sv.tags.values() {
                    if b.struct_name.as_deref() == Some(sn.as_str())
                        && let Some((_, ft)) = b.fields.iter().find(|(k, _)| k == field)
                    {
                        return matches!(ft, Ty::Option(_));
                    }
                }
            }
        }
        false
    }

    fn emit_expr_inner(&mut self, expr: &Expr, scope: &Scope, expected: Option<&Ty>) -> String {
        // Only the deadlock flag follows directly from the imported
        // model. Search mode and worker count are TLC runtime settings.
        if let Some(field) = crate::infer::tlc_config_field(expr)
            && self.module.extends.iter().any(|m| m == "TLC")
            && self.is_builtin_call("TLCGet")
            && !scope.locals.contains_key("TLCGet")
        {
            return match field {
                "deadlock" => self.cfg.check_deadlock.unwrap_or(true).to_string(),
                "worker" | "mode" => self.unresolved_expr(format!(
                    "TLCGet(\"config\").{field} requires TLC runtime settings unavailable during migration"
                )),
                _ => self.unresolved_expr(format!("unsupported TLCGet config field {field}")),
            };
        }
        match &expr.kind {
            ExprKind::Bool(b) => b.to_string(),
            ExprKind::Int(n) => n.to_string(),
            ExprKind::Str(s) => {
                if matches!(expected, Some(Ty::Str)) {
                    format!("{s:?}")
                } else if let Some((at_name, mv_ident)) = self.env.str_atom_members.get(s) {
                    if expected.is_none() || matches!(expected, Some(Ty::Atom(a)) if a == at_name) {
                        mv_ident.clone()
                    } else if let Some(Ty::Sum(sn)) = expected
                        && let Some((ctor, _)) =
                            self.env.find_sum_variant(sn, &Ty::Atom(at_name.clone()))
                    {
                        let fq = self.env.format_ctor(sn, &ctor);
                        format!("{fq} {{ val: {mv_ident} }}")
                    } else if let Some((ename, vname)) = self.env.resolve_enum_lit(s, expected) {
                        self.env.format_ctor(&ename, &vname)
                    } else {
                        format!("{s:?}")
                    }
                } else if let Some(Ty::Sum(sn)) = expected
                    && let Some((ctor, ename, vname)) = self.env.sums.get(sn).and_then(|sd| {
                        sd.variants.iter().find_map(|(c, vt)| {
                            if let Ty::Enum(en) = vt
                                && let Some((_, vn)) = self.env.resolve_enum_lit(s, Some(vt))
                            {
                                Some((c.clone(), en.clone(), vn))
                            } else {
                                None
                            }
                        })
                    })
                {
                    let fq = self.env.format_ctor(sn, &ctor);
                    let ev = self.env.format_ctor(&ename, &vname);
                    format!("{fq} {{ val: {ev} }}")
                } else if let Some(Ty::Option(opt_in)) = expected
                    && let Ty::Sum(sn) = opt_in.as_ref()
                    && let Some((ctor, ename, vname)) = self.env.sums.get(sn).and_then(|sd| {
                        sd.variants.iter().find_map(|(c, vt)| {
                            if let Ty::Enum(en) = vt
                                && let Some((_, vn)) = self.env.resolve_enum_lit(s, Some(vt))
                            {
                                Some((c.clone(), en.clone(), vn))
                            } else {
                                None
                            }
                        })
                    })
                {
                    let fq = self.env.format_ctor(sn, &ctor);
                    let ev = self.env.format_ctor(&ename, &vname);
                    format!("Some({fq} {{ val: {ev} }})")
                } else if let Some((ename, vname)) = self.env.resolve_enum_lit(s, expected) {
                    self.env.format_ctor(&ename, &vname)
                } else {
                    format!("{s:?}")
                }
            }
            ExprKind::BoolSet => "{true, false}".into(),
            ExprKind::NatSet => {
                if let Some(set) = self.finite_nat_set() {
                    set
                } else {
                    self.unresolved_expr("enumerating Nat requires a finite override".into())
                }
            }
            ExprKind::PrevFuncVal => {
                scope.at_expr.clone().unwrap_or_else(|| "/* TODO: @ */".into())
            }
            ExprKind::Ident(name) => {
                // Inside `Init` (where state variables are local bindings, not `self.x`),
                // inline zero-arg state predicates like `terminated()`!
                if !scope.in_state_method
                    && !scope.locals.contains_key(name)
                    && self.env.ops.get(name).is_some_and(|s| s.uses_state && s.params.is_empty())
                    && let Some(&sub) = self.defs.get(name.as_str())
                {
                    if let Some(call) = self.init_helper_call(name, &[], scope) {
                        return call;
                    }
                    return format!("({})", self.emit_expr(&sub.body, scope, expected));
                }
                // `Init` is an `action` in Spock; inline its predicate body when referenced in a fn!
                if scope.in_state_method
                    && self.spec.init_op.as_deref() == Some(name.as_str())
                    && let Some(&sub) = self.defs.get(name.as_str())
                {
                    return format!("({})", self.emit_expr(&sub.body, scope, Some(&Ty::Bool)));
                }
                if let Some(Ty::Set(exp_in)) = expected
                    && let Ty::Sum(sum_n) = exp_in.as_ref()
                    && let Some(inner_ty) = self.env.set_def_types.get(name)
                    && !matches!(inner_ty, Ty::Sum(_))
                    && let Some((ctor, _)) = self.env.find_sum_variant(sum_n, inner_ty)
                {
                    let fq = self.env.format_ctor(sum_n, &ctor);
                    let base = self.emit_named_domain(name, inner_ty, scope);
                    return format!("{{ {fq} {{ val: _v }} for _v in {base} }}");
                }
                self.emit_ident(name, scope)
            }
            ExprKind::Postfix(PostfixOp::Prime, inner) => {
                if let ExprKind::Ident(v) = &inner.kind
                    && let Some(pl) = scope.primed_locals.get(v)
                {
                    return pl.clone();
                }
                if scope.in_step_prop {
                    if let ExprKind::Ident(v) = &inner.kind
                        && let Some(tv) = scope.temporal_vars.get(v)
                    {
                        return format!("after({tv})");
                    }
                    if !scope.temporal_vars.is_empty() {
                        let mut prime_scope = scope.clone();
                        for (tla_v, sp_v) in &scope.temporal_vars {
                            prime_scope.locals.insert(tla_v.clone(), format!("after({sp_v})"));
                        }
                        let s = self.emit_expr(inner, &prime_scope, expected);
                        return group_compound(inner, s.replace("self.", "next."));
                    }
                    let s = self.emit_expr(inner, scope, expected);
                    return group_compound(inner, s.replace("self.", "next."));
                }
                if let ExprKind::Ident(v) = &inner.kind
                    && !self.var_set.contains(v.as_str())
                    && let Some(&d) = self.defs.get(v.as_str())
                    && d.params.is_empty()
                {
                    let rendered = self.emit_primed_body(&d.body, scope, expected);
                    return if matches!(
                        d.body.kind,
                        ExprKind::Infix(..) | ExprKind::ConjList(_) | ExprKind::DisjList(_)
                    ) {
                        format!("({rendered})")
                    } else {
                        rendered
                    };
                }
                if let ExprKind::Apply { callee, args } = &inner.kind
                    && let ExprKind::Ident(op_n) = &callee.kind
                    && let Some(&d) = self.defs.get(op_n.as_str())
                    && d.params.len() == args.len()
                {
                    let bindings: HashMap<String, Expr> = d
                        .params
                        .iter()
                        .zip(args.iter())
                        .map(|(p, a)| (p.name.clone(), a.clone()))
                        .collect();
                    let inlined = subst_expr(&d.body, &bindings);
                    let rendered = self.emit_primed_body(&inlined, scope, expected);
                    return if matches!(
                        inlined.kind,
                        ExprKind::Infix(..) | ExprKind::ConjList(_) | ExprKind::DisjList(_)
                    ) {
                        format!("({rendered})")
                    } else {
                        rendered
                    };
                }
                // ENABLED on a Boolean state field is the field itself.
                // (ENABLED b)' reads b in the enclosing successor. Moving
                // the prime inside ENABLED would start a fresh search for b'.
                if let ExprKind::Prefix(PrefixOp::Enabled, predicate) = &inner.kind
                    && let ExprKind::Ident(name) = &predicate.kind
                    && !scope.locals.contains_key(name)
                    && matches!(self.env.vars.get(name), Some(Ty::Bool))
                {
                    let successor = Expr::new(
                        ExprKind::Postfix(PostfixOp::Prime, predicate.clone()),
                        expr.span,
                    );
                    return self.emit_expr(&successor, scope, expected);
                }
                // General compound primed expr (e.g. `weight[p]'` -> `weight_next[p]`):
                if !matches!(
                    inner.kind,
                    ExprKind::Ident(_) | ExprKind::Postfix(PostfixOp::Prime, _)
                ) {
                    let value = self.emit_primed_body(inner, scope, expected);
                    return group_compound(inner, value);
                }
                self.unresolved_expr("cannot translate this primed expression".into())
            }
            ExprKind::Prefix(op, rhs) => match op {
                PrefixOp::Not => {
                    // `~ (x \in s)` -> `!(x in s)`
                    let inner = self.emit_expr(rhs, scope, Some(&Ty::Bool));
                    if needs_unary_parens(rhs) {
                        format!("!({inner})")
                    } else {
                        format!("!{inner}")
                    }
                }
                PrefixOp::Neg => {
                    let operand = self.emit_expr(rhs, scope, Some(&Ty::Int));
                    if needs_unary_parens(rhs) {
                        format!("-({operand})")
                    } else {
                        format!("-{operand}")
                    }
                }
                PrefixOp::Domain => {
                    // The empty tuple has no elements to evaluate and no element
                    // type to infer. Variable operands may still be sparse maps.
                    if matches!(&rhs.kind, ExprKind::TupleLit(items) if items.is_empty()) {
                        return "(1..=0)".into();
                    }
                    let mut domain_ty = self.domain_operand_ty(rhs, scope);
                    // A sentinel-collapsed map/set/record may be an `Option<T>`
                    // whose `None` stands for the absent container. DOMAIN on
                    // the absent case has no keys, so unwrap before asking for
                    // the container's keys.
                    if let Some(Ty::Option(inner)) = &domain_ty
                        && matches!(
                            inner.as_ref(),
                            Ty::Map(..)
                                | Ty::Set(_)
                                | Ty::Seq(_)
                                | Ty::Struct(_)
                                | Ty::TaggedEnum(_)
                                | Ty::Sum(_)
                                | Ty::Tuple(_)
                        )
                    {
                        let raw = self.emit_expr(rhs, scope, None);
                        let unwrapped = self.unwrap_option_raw(&raw, inner);
                        let s = unwrapped;
                        return match inner.as_ref() {
                            Ty::Seq(_) => format!("1..={}.len()", s),
                            Ty::Tuple(ts) => format!("1..={}", ts.len()),
                            Ty::Struct(sn) if self.env.structs.contains_key(sn) => {
                                let rec = &self.env.structs[sn];
                                let keys = rec
                                    .fields
                                    .iter()
                                    .map(|(name, _)| format!("{name:?}"))
                                    .collect::<Vec<_>>()
                                    .join(", ");
                                format!("({{ let _domain_record = {s}; {{{keys}}} }})")
                            }
                            _ => format!("{}.keys()", s),
                        };
                    }
                    let s = self.emit_expr(rhs, scope, None);
                    match domain_ty.take() {
                        Some(Ty::Seq(_)) => format!("1..={}.len()", wrap_recv(&s, rhs)),
                        Some(Ty::Tuple(ts)) => {
                            // Computing DOMAIN also demands every tuple element.
                            let local = fresh_local_name("_domain_tuple", scope);
                            format!("({{ let {local} = {s}; 1..={} }})", ts.len())
                        }
                        Some(Ty::Struct(sn)) if let Some(rec) = self.env.structs.get(&sn) => {
                            // DOMAIN returns TLA+ keys with their original case.
                            // Bind the record first to preserve evaluation errors.
                            let keys = rec
                                .fields
                                .iter()
                                .map(|(name, _)| format!("{name:?}"))
                                .collect::<Vec<_>>()
                                .join(", ");
                            let local = fresh_local_name("_domain_record", scope);
                            format!("({{ let {local} = {s}; {{{keys}}} }})")
                        }
                        Some(Ty::TaggedEnum(name))
                            if let Some(te) = self.env.tagged_enums.get(&name) =>
                        {
                            // The tag is stored in the constructor but remains a
                            // TLA+ field, including on payload-free variants.
                            let arms = te
                                .variants
                                .iter()
                                .map(|variant| {
                                    let ctor = self.env.format_ctor(&name, &variant.ctor_name);
                                    let pat = if variant.fields.is_empty() {
                                        ctor
                                    } else {
                                        format!("{ctor} {{ .. }}")
                                    };
                                    let keys = std::iter::once(&te.tag_field)
                                        .chain(variant.fields.iter().map(|(field, _)| field))
                                        .map(|field| format!("{field:?}"))
                                        .collect::<Vec<_>>()
                                        .join(", ");
                                    format!("{pat} => ({{{keys}}})")
                                })
                                .collect::<Vec<_>>();
                            format!("(match {s} {{ {} }})", arms.join(", "))
                        }
                        Some(Ty::Sum(sn)) if let Some(sum) = self.env.record_sum(&sn) => {
                            let arms = sum
                                .variants
                                .iter()
                                .map(|(ctor, ty)| {
                                    let Ty::Struct(record) = ty else { unreachable!() };
                                    let name = self.env.format_ctor(&sn, ctor);
                                    let keys = self.env.structs[record]
                                        .fields
                                        .iter()
                                        .map(|(k, _)| format!("{k:?}"))
                                        .collect::<Vec<_>>()
                                        .join(", ");
                                    format!("{name} {{ .. }} => ({{{keys}}})")
                                })
                                .collect::<Vec<_>>()
                                .join(", ");
                            format!("(match {s} {{ {arms} }})")
                        }
                        _ => format!("{}.keys()", wrap_recv(&s, rhs)),
                    }
                }
                PrefixOp::Powerset => {
                    let s = self.emit_set_value(rhs, scope);
                    format!("{}.subsets()", wrap_recv(&s, rhs))
                }
                PrefixOp::Union => {
                    // Lower `UNION { [1..n -> S] : n \in lo..hi }` (or `n \in Nat` with `NatOverride`)
                    // to bounded `Set<Seq<T>>` helper!
                    if let ExprKind::SetMap { expr: body, bounds } = &rhs.kind
                        && bounds.len() == 1
                        && bounds[0].pats.len() == 1
                        && let BoundPat::Ident(nvar) = &bounds[0].pats[0]
                        && let ExprKind::FuncSet { domain, codomain } = &body.kind
                        && let ExprKind::Infix(InfixOp::Range, dlo, dhi) = &domain.kind
                        && matches!(dlo.kind, ExprKind::Int(1))
                        && matches!(&dhi.kind, ExprKind::Ident(x) if x == nvar)
                    {
                        let bounds_lo_hi: Option<(Option<String>, String)> = match &bounds[0]
                            .domain
                            .kind
                        {
                            ExprKind::Infix(InfixOp::Range, lo_e, hi_e) => {
                                let lo = if matches!(lo_e.kind, ExprKind::Int(0)) {
                                    None
                                } else {
                                    Some(self.emit_expr(lo_e, scope, Some(&Ty::Int)))
                                };
                                Some((lo, self.emit_expr(hi_e, scope, Some(&Ty::Int))))
                            }
                            ExprKind::NatSet => {
                                if let Some(Ty::Range { lo, hi, inclusive }) =
                                    &self.env.nat_override
                                {
                                    let lo_opt = if lo == "0" { None } else { Some(lo.clone()) };
                                    let hi_s =
                                        if *inclusive { hi.clone() } else { format!("({hi} - 1)") };
                                    Some((lo_opt, hi_s))
                                } else {
                                    None
                                }
                            }
                            _ => None,
                        };
                        let mut deps = HashSet::new();
                        free_idents(codomain, &mut deps);
                        if let Some((lo_opt, hi_s)) = bounds_lo_hi
                            && !deps.contains(nvar)
                        {
                            // A quoted literal may lower to a uniquely inferred
                            // enum constructor rather than a String.
                            let elem_ty_str = match self.guess_expr_ty(codomain, scope) {
                                Some(Ty::Set(et)) => et.render(),
                                _ if let ExprKind::SetLit(items) = &codomain.kind
                                    && let Some(ExprKind::Str(s)) =
                                        items.first().map(|e| &e.kind)
                                    && let Some((name, _)) = self.env.resolve_enum_lit(s, None) =>
                                {
                                    Ty::Enum(name).render()
                                }
                                _ => match expected {
                                    Some(Ty::Set(inner)) => match inner.as_ref() {
                                        Ty::Seq(et) => et.render(),
                                        _ => "Int".into(),
                                    },
                                    _ => "Int".into(),
                                },
                            };
                            let idx = self.seqs_upto_helpers.len();
                            let helper = self
                                .seqs_upto_helpers
                                .entry(elem_ty_str)
                                .or_insert_with(|| format!("_seqs_upto_{idx}"))
                                .clone();
                            let s_str = self.emit_set_value(codomain, scope);
                            if let Some(lo_s) = lo_opt {
                                return format!(
                                    "{{ _s for _s in {helper}({s_str}, {hi_s}) if _s.len() >= {lo_s} }}"
                                );
                            }
                            return format!("{helper}({s_str}, {hi_s})");
                        }
                    }
                    // Sparse or length-dependent sequence domains need the
                    // exact-length generator inside the comprehension. Pass
                    // the extra set layer that UNION removes.
                    let sets = expected
                        .filter(
                            |ty| matches!(ty, Ty::Set(item) if matches!(item.as_ref(), Ty::Seq(_))),
                        )
                        .map(|ty| Ty::Set(Box::new(ty.clone())));
                    let s = self.emit_expr(rhs, scope, sets.as_ref());
                    format!("{}.flatten()", wrap_recv(&s, rhs))
                }
                PrefixOp::Enabled => self.explicit_enabled(rhs, scope),
                PrefixOp::Unchanged => {
                    if matches!(&rhs.kind, ExprKind::TupleLit(xs) if xs.is_empty()) {
                        "true".into()
                    } else if scope.in_init {
                        // Init has no successor. Evaluate the view with missing
                        // future fields only when reached. A constant view or
                        // a short-circuited read can still succeed.
                        let mut future = scope.clone();
                        future.in_state_method = false;
                        for (name, ty) in &self.env.vars {
                            future.locals.insert(name.clone(), missing_field_value(ty));
                        }
                        let current = self.emit_expr(rhs, scope, None);
                        let next = self.emit_expr(rhs, &future, None);
                        format!("(({current}) == ({next}))")
                    } else if scope.in_step_prop {
                        let s = self.emit_expr(rhs, scope, None);
                        let next_s = if !scope.temporal_vars.is_empty() {
                            let mut prime_scope = scope.clone();
                            for (tla_v, sp_v) in &scope.temporal_vars {
                                prime_scope.locals.insert(tla_v.clone(), format!("after({sp_v})"));
                            }
                            self.emit_expr(rhs, &prime_scope, None).replace("self.", "next.")
                        } else {
                            s.replace("self.", "next.")
                        };
                        format!("{} == {}", group_compound(rhs, next_s), group_compound(rhs, s))
                    } else if scope.in_state_method
                        && !self.var_set.is_empty()
                        && self.var_set.iter().all(|v| scope.primed_locals.contains_key(*v))
                    {
                        // Indexing a state variable reads both the map and its key.
                        // A computed key can hide state reads in a definition, so
                        // accept it only if every variable is known to stutter.
                        if let ExprKind::FuncApply { base, args } = &rhs.kind
                            && matches!(&base.kind, ExprKind::Ident(n) if self.var_set.contains(n.as_str()))
                            && (args.iter().all(|key| match &key.kind {
                                ExprKind::Int(_) | ExprKind::Str(_) | ExprKind::Bool(_) => true,
                                ExprKind::Ident(n) => self.var_set.contains(n.as_str()),
                                _ => false,
                            }) || self.var_set.iter().all(|v| {
                                scope.primed_locals[*v] == format!("self.{}", self.var_names[*v])
                            }))
                        {
                            let next = prime_state_vars(rhs, &self.var_set);
                            let current = self.emit_expr(rhs, scope, None);
                            let future = self.emit_expr(&next, scope, None);
                            return format!("(({future}) == ({current}))");
                        }
                        let Some(test) = self.frame_test(rhs, false) else {
                            return self.unresolved_expr("computed UNCHANGED predicate".into());
                        };
                        let value = self.emit_expr(&test, scope, Some(&Ty::Bool));
                        format!("({value})")
                    } else {
                        "true /* UNCHANGED */".into()
                    }
                }
                PrefixOp::Always | PrefixOp::Eventually => self.emit_temporal_expr_in(expr, scope),
            },
            ExprKind::ConjList(xs) => {
                let parts: Vec<String> = xs
                    .iter()
                    .filter(|x| !(self.opts.optimize && matches!(x.kind, ExprKind::Bool(true))))
                    .map(|x| {
                        let s = self.emit_expr(x, scope, Some(&Ty::Bool));
                        if matches!(
                            x.kind,
                            ExprKind::DisjList(_)
                                | ExprKind::Infix(
                                    InfixOp::Or | InfixOp::Implies | InfixOp::Iff,
                                    _,
                                    _
                                )
                        ) {
                            format!("({s})")
                        } else {
                            s
                        }
                    })
                    .collect();
                if parts.is_empty() { "true".into() } else { parts.join(" && ") }
            }
            ExprKind::DisjList(xs) => {
                let parts: Vec<String> = xs
                    .iter()
                    .map(|x| {
                        let s = self.emit_expr(x, scope, Some(&Ty::Bool));
                        if matches!(x.kind, ExprKind::Infix(InfixOp::Implies | InfixOp::Iff, _, _))
                        {
                            format!("({s})")
                        } else {
                            s
                        }
                    })
                    .collect();
                parts.join(" || ")
            }
            ExprKind::Apply { callee, args } => self.emit_apply(callee, args, scope, expected),
            ExprKind::TemporalQuant { .. } => self.emit_temporal_expr_in(expr, scope),
            ExprKind::Choose { pat, domain, body } => {
                let mut inner = scope.clone();
                let dom_ty = domain.as_deref().and_then(|d| self.guess_expr_ty(d, scope));
                let exp_seq_dom = expected
                    .filter(|t| matches!(t, Ty::Seq(_)))
                    .map(|t| Ty::Set(Box::new(t.clone())));
                let elem_ty = if let Some(Ty::Set(ref e)) = exp_seq_dom
                    && matches!(domain.as_deref().map(|d| &d.kind), Some(ExprKind::FuncSet { .. }))
                {
                    Some((**e).clone())
                } else {
                    match dom_ty {
                        Some(Ty::Set(e)) => Some(*e),
                        _ => None,
                    }
                };
                let Some(d) = domain.as_deref() else {
                    return self.unresolved_expr("cannot evaluate unbounded CHOOSE".into());
                };
                let dom_str = if exp_seq_dom.is_some() && matches!(d.kind, ExprKind::FuncSet { .. })
                {
                    self.emit_expr(d, scope, exp_seq_dom.as_ref())
                } else {
                    self.emit_set_value(d, scope)
                };
                let p_str = if let Some(ref et) = elem_ty {
                    bind_pat_typed(pat, et, &mut inner)
                } else {
                    bind_pat_into(pat, &mut inner)
                };
                let b_str = self.emit_expr(body, &inner, Some(&Ty::Bool));
                format!("choose {p_str} in {dom_str} {{ {b_str} }}")
            }
            ExprKind::If { cond, then_br, else_br } => {
                // `IF "KEY" \in DOMAIN IOEnv THEN ... ELSE default`: `IOEnv` is empty in static
                // Spock models, so evaluate the `else` default branch directly!
                if let ExprKind::Infix(InfixOp::In, _, dom) = &cond.kind
                    && let ExprKind::Prefix(PrefixOp::Domain, env_e) = &dom.kind
                    && matches!(&env_e.kind, ExprKind::Ident(n) if n == "IOEnv")
                {
                    return self.emit_expr(else_br, scope, expected);
                }
                let c = group_condition(self.emit_expr(cond, scope, Some(&Ty::Bool)));
                let inferred_exp = if expected.is_some() {
                    None
                } else {
                    let t1 = self.guess_expr_ty(then_br, scope);
                    let t2 = self.guess_expr_ty(else_br, scope);
                    match (t1, t2) {
                        // An IF can select either a sequence or its elementwise
                        // update. Reuse the sequence layout only on 1..n.
                        (_, Some(b @ Ty::Seq(_))) if one_based_function(then_br).is_some() => {
                            Some(b)
                        }
                        (Some(a @ (Ty::Option(_) | Ty::Enum(_) | Ty::Struct(_))), _) => Some(a),
                        (_, Some(b @ (Ty::Option(_) | Ty::Enum(_) | Ty::Struct(_)))) => Some(b),
                        (Some(a), _) => Some(a),
                        (_, Some(b)) => Some(b),
                        _ => None,
                    }
                };
                let eff = expected.or(inferred_exp.as_ref());
                let t = self.emit_expr(then_br, scope, eff);
                let e = self.emit_expr(else_br, scope, eff);
                if self.opts.optimize && t == e {
                    // Inlining a chain of identical arms otherwise doubles the
                    // instruction count at every call. The guard still runs
                    // exactly once and must have type Bool even if it fails.
                    let mut guard = String::from("_if_guard");
                    while t.contains(&guard) {
                        guard.push('_');
                    }
                    return format!("{{ let {guard}: Bool = {c}; {t} }}");
                }
                format!("if {c} {{ {t} }} else {{ {e} }}")
            }
            ExprKind::Case { arms, other } => {
                // A local CASE has no expected type at the let binding.
                // A later sentinel arm determines the wrapper for all arms.
                let inferred = expected
                    .is_none()
                    .then(|| self.guess_expr_ty(expr, scope))
                    .flatten()
                    .filter(Self::optional_branch);
                let expected = expected.or(inferred.as_ref());
                let mut out = String::new();
                for (i, (g, v)) in arms.iter().enumerate() {
                    let gs = group_condition(self.emit_expr(g, scope, Some(&Ty::Bool)));
                    let vs = self.emit_expr(v, scope, expected);
                    if i == 0 {
                        out.push_str(&format!("if {gs} {{ {vs} }}"));
                    } else {
                        out.push_str(&format!(" else if {gs} {{ {vs} }}"));
                    }
                }
                if let Some(o) = other {
                    let os = self.emit_expr(o, scope, expected);
                    out.push_str(&format!(" else {{ {os} }}"));
                } else if let Some((_, last_v)) = arms.last() {
                    // TLA+ CASE without OTHER is an evaluation error if no arm holds.
                    // Guard the fallback with an unsatisfiable `choose` so runtime matches TLC!
                    let vs = self.emit_expr(last_v, scope, expected);
                    out.push_str(&format!(
                        " else {{ if (choose _case_none: Bool {{ false }}) {{ {vs} }} else {{ {vs} }} }}"
                    ));
                }
                out
            }
            ExprKind::Let { defs, body } => {
                // TLA+ `LET` is lazy (call-by-name): skip unused local definitions so dead
                // bindings (e.g. `LET X == CASE FALSE -> ... IN 1`) are not evaluated eagerly,
                // and inline `CHOOSE`-bearing bindings when `body` branches on `IF` (e.g.
                // `ChildNodeFor` in btree with `maxKey == Max(keys)` / `closestKey == CHOOSE ...`).
                let body_has_if = expr_contains_if(body);
                let mut lazy_map: HashMap<String, Expr> = HashMap::new();
                // Follow only the first operand, never an unselected branch.
                // A binding read there is already demanded. Sharing it avoids
                // duplicating a whole recursive call tree in each branch.
                let mut required = HashSet::new();
                if body_has_if {
                    let mut first = first_value_read(body);
                    for ld in defs.iter().rev() {
                        if ld.params.is_empty() && first == Some(ld.name.as_str()) {
                            required.insert(ld.name.as_str());
                            first = first_value_read(&ld.body);
                        }
                    }
                }
                let mut eff_defs = Vec::new();
                for ld in defs {
                    if ld.params.is_empty() {
                        let mut refs = HashSet::new();
                        free_idents(&ld.body, &mut refs);
                        let depends_on_lazy = refs.iter().any(|r| lazy_map.contains_key(r));
                        // Binding a state alias to its current value would lose
                        // the identity needed by primes, including under ENABLED.
                        let state_alias = matches!(&ld.body.kind, ExprKind::Ident(n) if self.var_set.contains(n.as_str()));
                        // An untyped empty set acquires its element type at each use.
                        // In particular it can be the domain of an empty function.
                        let empty_literal =
                            matches!(&ld.body.kind, ExprKind::SetLit(xs) if xs.is_empty());
                        let symbolic_product = self.integer_product(&ld.body, scope).is_some();
                        if state_alias
                            || symbolic_product
                            || empty_literal
                            || depends_on_lazy
                            || (body_has_if && self.expr_may_choose(&ld.body, 0))
                        {
                            let subst_rhs = if lazy_map.is_empty() {
                                ld.body.clone()
                            } else {
                                subst_expr(&ld.body, &lazy_map)
                            };
                            if !state_alias
                                && !empty_literal
                                && !symbolic_product
                                && required.contains(ld.name.as_str())
                            {
                                let mut binding = ld.clone();
                                binding.body = subst_rhs;
                                eff_defs.push(std::borrow::Cow::Owned(binding));
                            } else {
                                lazy_map.insert(ld.name.clone(), subst_rhs);
                            }
                            continue;
                        }
                        eff_defs.push(std::borrow::Cow::Borrowed(ld));
                    }
                }
                let eff_body_owned;
                let eff_body: &Expr = if lazy_map.is_empty() {
                    body
                } else {
                    eff_body_owned = subst_expr(body, &lazy_map);
                    &eff_body_owned
                };
                let mut live = HashSet::new();
                free_idents(eff_body, &mut live);
                let mut keep = vec![false; eff_defs.len()];
                for (i, ld) in eff_defs.iter().enumerate().rev() {
                    if live.contains(&ld.name) {
                        keep[i] = true;
                        free_idents(&ld.body, &mut live);
                    }
                }
                let mut inner = scope.clone();
                let mut stmts = Vec::new();
                for (ld, is_live) in eff_defs.iter().zip(keep) {
                    if is_live {
                        let sp = fresh_local_name(&ld.name, &inner);
                        let val = self.emit_local_value(ld, expr, &mut inner, None);
                        inner.bind_let(ld, sp.clone());
                        stmts.push(format!("let {sp} = {val};"));
                    }
                }
                let tail = self.emit_expr(eff_body, &inner, expected);
                if stmts.is_empty() { tail } else { format!("{{ {} {tail} }}", stmts.join(" ")) }
            }
            ExprKind::SetLit(items) => {
                let inferred_enum: Option<Ty> = if expected.is_none()
                    && !items.is_empty()
                    && items.iter().all(|it| matches!(it.kind, ExprKind::Str(_)))
                {
                    let strs: Vec<&str> = items
                        .iter()
                        .filter_map(|it| match &it.kind {
                            ExprKind::Str(s) => Some(s.as_str()),
                            _ => None,
                        })
                        .collect();
                    let matching: Vec<(&String, usize)> = self
                        .env
                        .enums
                        .iter()
                        .filter(|(_, ed)| {
                            strs.iter().all(|s| ed.variants.iter().any(|(ts, _)| ts == s))
                        })
                        .map(|(en, ed)| (en, ed.variants.len()))
                        .collect();
                    if matching.len() == 1 {
                        Some(Ty::Enum(matching[0].0.clone()))
                    } else if let Some(&min_len) = matching.iter().map(|(_, l)| l).min() {
                        let smallest: Vec<&String> = matching
                            .iter()
                            .filter(|(_, l)| *l == min_len)
                            .map(|(en, _)| *en)
                            .collect();
                        if smallest.len() == 1 { Some(Ty::Enum(smallest[0].clone())) } else { None }
                    } else {
                        None
                    }
                } else {
                    None
                };
                let elem_exp = match expected {
                    Some(Ty::Set(e)) => Some(e.as_ref()),
                    _ => inferred_enum.as_ref(),
                };
                let parts: Vec<String> =
                    items.iter().map(|it| self.emit_expr(it, scope, elem_exp)).collect();
                format!("{{{}}}", parts.join(", "))
            }
            ExprKind::SetFilter { bound, filter } => {
                self.emit_set_filter(bound, filter, scope, expected)
            }
            ExprKind::SetMap { expr: body, bounds } => {
                // The result takes its element type from its use. No bound
                // value exists to type (or evaluate) the mapped expression.
                if self.empty_binder(bounds) {
                    return "{}".into();
                }
                // Optimization: `{ s[i] : i \in DOMAIN s }` -> `s.elements()` when `s: Seq<_>`!
                if self.opts.optimize
                    && bounds.len() == 1
                    && bounds[0].pats.len() == 1
                    && let BoundPat::Ident(iv) = &bounds[0].pats[0]
                    && let ExprKind::Prefix(PrefixOp::Domain, seq_e) = &bounds[0].domain.kind
                    && let ExprKind::FuncApply { base, args } = &body.kind
                    && args.len() == 1
                    && matches!(&args[0].kind, ExprKind::Ident(x) if x == iv)
                    && matches!(self.guess_expr_ty(seq_e, scope), Some(Ty::Seq(_) | Ty::Option(_)))
                {
                    let ss = self.emit_expr(base, scope, None);
                    let ss = match self.guess_expr_ty(seq_e, scope) {
                        Some(Ty::Option(inner)) if matches!(inner.as_ref(), Ty::Seq(_)) => {
                            self.unwrap_option_raw(&ss, &inner)
                        }
                        _ => ss,
                    };
                    return format!("{}.elements()", wrap_recv(&ss, base));
                }
                let mut inner = scope.clone();
                let bs = self.emit_binders_into(bounds, scope, &mut inner);
                let elem_exp = match expected {
                    Some(Ty::Set(e)) => Some(e.as_ref()),
                    _ => None,
                };
                // A sentinel-collapsed body (`{t.node : t \in running}` with
                // `node: Option<Node>`) is unwrapped once by the set-level
                // coercion, which knows the source set's Option type. Emit
                // the body at that Option type so the two do not stack.
                if let Some(e) = elem_exp
                    && !matches!(e, Ty::Option(_))
                    && let Some(Ty::Option(opt_inner)) = self.guess_expr_ty(body, &inner)
                    && opt_inner.as_ref() == e
                {
                    let opt = Ty::Option(opt_inner);
                    let b = self.emit_expr(body, &inner, Some(&opt));
                    return format!("{{ {b} for {bs} }}");
                }
                let b = self.emit_expr(body, &inner, elem_exp);
                format!("{{ {b} for {bs} }}")
            }
            ExprKind::FuncLit { bounds, body } => {
                if let Some(ty) = expected
                    && let Some(value) = self.fixed_function(bounds, body, ty)
                {
                    return self.emit_expr(&value, scope, expected);
                }
                // An empty domain has no value to compute, so TLC never
                // evaluates the body: `[x \in {} |-> 1 \div 0]` is `<<>>`.
                if self.empty_binder(bounds) && expected.is_some() {
                    let empty = Expr::new(ExprKind::TupleLit(Vec::new()), body.span);
                    return self.emit_expr(&empty, scope, expected);
                }
                // Keep the declared domain. Replacing this comprehension with
                // f.update(k, v) can insert k or retain keys that are outside it.
                let v_exp = match expected {
                    Some(Ty::Map(_, v)) => Some(v.as_ref()),
                    _ => None,
                };
                // If `Seq<T>` is expected for `[i \in 1..N |-> body(i)]` (e.g. CheckpointCoordination's
                // `BlankLog`, `WriteLog`, `MergeLogs`), unroll small known constants `0..=8` directly
                // into a flat sequence literal, otherwise lower to `_seq_from_k(N, fn(i: Int) { body(i) })`!
                if let Some(Ty::Seq(et)) = expected
                    && bounds.len() == 1
                    && bounds[0].pats.len() == 1
                    && let BoundPat::Ident(iv) = &bounds[0].pats[0]
                    && let Some(hi_s) = self.try_seq_upper_bound(&bounds[0].domain, scope)
                {
                    let elem_ty_str = et.render();
                    let mut inner = scope.clone();
                    let sp_i = fresh_local_name(iv, &inner);
                    inner.locals.insert(iv.clone(), sp_i.clone());
                    inner.local_tys.insert(iv.clone(), Ty::Int);
                    let mut val_s = self.emit_expr(body, &inner, Some(et.as_ref()));
                    if val_s == "None" && matches!(et.as_ref(), Ty::Option(_)) {
                        val_s = format!("{{ let _none: {elem_ty_str} = None; _none }}");
                    }
                    let const_n: Option<i64> = hi_s.parse::<i64>().ok().or_else(|| {
                        let cname = if let ExprKind::Infix(InfixOp::Range, _, hi) =
                            &bounds[0].domain.kind
                            && let ExprKind::Ident(cn) = &hi.kind
                        {
                            Some(cn.as_str())
                        } else {
                            None
                        };
                        self.cfg
                            .constants
                            .iter()
                            .find(|c| {
                                cname.is_some_and(|n| c.name == n)
                                    || to_snake(&c.name).to_ascii_uppercase() == hi_s
                                    || c.name == hi_s
                            })
                            .and_then(|c| match &c.kind {
                                crate::cfg::AssignKind::Value(crate::cfg::CfgVal::Int(k)) => {
                                    Some(*k)
                                }
                                _ => None,
                            })
                    });
                    if let Some(n) = const_n
                        && (0..=8).contains(&n)
                    {
                        if n == 0 {
                            return "[]".into();
                        }
                        let elems: Vec<String> = (1..=n)
                            .map(|k| format!("{{ let {sp_i}: Int = {k}; {val_s} }}"))
                            .collect();
                        return format!("[{}]", elems.join(", "));
                    }
                    let idx = self.seq_from_helpers.len();
                    let helper = self
                        .seq_from_helpers
                        .entry(elem_ty_str.clone())
                        .or_insert_with(|| format!("_seq_from_{idx}"))
                        .clone();
                    return format!("{helper}({hi_s}, fn({sp_i}: Int) {{ {val_s} }})");
                }
                let mut inner = scope.clone();
                let mut bs = self.emit_binders_into(bounds, scope, &mut inner);
                let keys: Vec<String> = bounds
                    .iter()
                    .flat_map(|b| b.pats.iter())
                    .map(|p| match p {
                        BoundPat::Ident(n) => {
                            inner.locals.get(n).cloned().unwrap_or_else(|| to_snake(n))
                        }
                        BoundPat::Tuple(ns) => {
                            let xs: Vec<_> = ns
                                .iter()
                                .map(|n| {
                                    inner.locals.get(n).cloned().unwrap_or_else(|| to_snake(n))
                                })
                                .collect();
                            format!("({})", xs.join(", "))
                        }
                    })
                    .collect();
                // A map shared with a sentinel lookup may have Option<K>
                // keys. Lift the concrete domain while keeping the source
                // binder's type K inside the body.
                if let Some(Ty::Map(kt, _)) = expected
                    && let Ty::Option(base) = kt.as_ref()
                    && let [bound] = bounds.as_slice()
                    && let [BoundPat::Ident(n)] = bound.pats.as_slice()
                    && inner.local_tys.get(n) == Some(base.as_ref())
                {
                    let key = &keys[0];
                    bs = format!("{key} in {{ Some({key}) for {bs} }}");
                    let missing = missing_field_value(base);
                    inner.locals.insert(
                        n.clone(),
                        format!("(match {key} {{ Some(_v) => _v, None => ({missing}) }})"),
                    );
                }
                let key_s = if keys.len() == 1 {
                    keys[0].clone()
                } else {
                    format!("({})", keys.join(", "))
                };
                let mut val_s = self.emit_expr(body, &inner, v_exp);
                if val_s == "None"
                    && let Some(opt_ty @ Ty::Option(opt_in)) = v_exp
                    && !matches!(opt_in.as_ref(), Ty::Unknown(_) | Ty::Var(_))
                {
                    val_s = format!("{{ let _none: {} = None; _none }}", opt_ty.render());
                }
                format!("{{ {key_s} -> {val_s} for {bs} }}")
            }
            ExprKind::FuncSet { domain, codomain } => {
                // A function over 1..N used as a sequence has exactly N entries.
                // A nonpositive N produces the singleton containing the empty sequence.
                if let Some(Ty::Set(inner)) = expected
                    && let Ty::Seq(et) = inner.as_ref()
                    && let ExprKind::Infix(InfixOp::Range, dlo, dhi) = &domain.kind
                    && matches!(dlo.kind, ExprKind::Int(1))
                {
                    let eff_et = if matches!(et.as_ref(), Ty::Unknown(_) | Ty::Var(_)) {
                        match self.guess_expr_ty(codomain, scope) {
                            Some(Ty::Set(ce)) => (*ce).clone(),
                            _ => (**et).clone(),
                        }
                    } else {
                        (**et).clone()
                    };
                    let elem_ty_str = eff_et.render();
                    let idx = self.seqs_exact_helpers.len();
                    let helper = self
                        .seqs_exact_helpers
                        .entry(elem_ty_str)
                        .or_insert_with(|| format!("_seqs_exact_{idx}"))
                        .clone();
                    let s_str = self.emit_set_value(codomain, scope);
                    let hi_s = self.emit_expr(dhi, scope, Some(&Ty::Int));
                    return format!("{helper}({s_str}, {hi_s})");
                }
                let d = self.emit_set_value(domain, scope);
                let val_set_ty = match expected {
                    Some(Ty::Set(inner)) => match inner.as_ref() {
                        Ty::Map(_, v) => Some(Ty::Set(v.clone())),
                        _ => None,
                    },
                    Some(Ty::Map(_, v)) => Some(Ty::Set(v.clone())),
                    _ => None,
                };
                let c = if let Some(ref vst) = val_set_ty {
                    self.emit_expr(codomain, scope, Some(vst))
                } else {
                    self.emit_set_value(codomain, scope)
                };
                format!("maps({d}, {c})")
            }
            ExprKind::FuncApply { base, args } => {
                if let Some(value) = self.literal_product_lookup(base, args) {
                    let emitted = self.emit_expr(&value, scope, expected);
                    return group_compound(&value, emitted);
                }
                // Building a set of scalar literals does not require TLC to
                // compare its members. An ignored UNION of literal sets need
                // not enumerate an infinite operand either. Keep the regular
                // path when any other component can fail or has side effects.
                if self.env.cfg_overrides.is_empty()
                    && let Some(selected) = project_total_tuple_item(base, args)
                {
                    let value = self.emit_expr(selected, scope, expected);
                    return group_compound(selected, value);
                }
                // `st[s + 1][k]` with constant k: the outer index selects a
                // component, and only some components have element k.
                if let ExprKind::FuncApply { base: inner, args: inner_args } = &base.kind
                    && let [karg] = args.as_slice()
                    && let ExprKind::Int(k) = karg.kind
                    && k >= 1
                    && inner_args.len() == 1
                    && let Some(Ty::Tuple(comps)) = self.guess_expr_ty(inner, scope)
                    && !comps.is_empty()
                    && !comps.iter().all(|t| t == &comps[0])
                {
                    return self.emit_projected_tuple_index(
                        inner,
                        &inner_args[0],
                        &comps,
                        k,
                        scope,
                    );
                }
                if let ExprKind::Ident(name) = &base.kind
                    && args.len() == 1
                    && self.is_applied_nat_function(name)
                {
                    let arg = self.emit_expr(&args[0], scope, Some(&Ty::Int));
                    let sp = self.op_names.get(name).cloned().unwrap_or_else(|| to_snake(name));
                    let call = if self.env.ops.get(name).is_some_and(|s| s.uses_state)
                        && scope.in_state_method
                    {
                        format!("self.{sp}({arg})")
                    } else {
                        format!("{sp}({arg})")
                    };
                    return call;
                }
                let projection = lazy_projection(base, args);
                let b_raw = self.emit_expr(projection.as_ref().unwrap_or(base), scope, None);
                let mut b_raw = b_raw;
                let mut b_ty = self.guess_expr_ty(base, scope);
                // Indexing a sentinel-collapsed `Option<Map<...>>` (a map that
                // may be absent): the absent case has no keys, so unwrap the
                // option before indexing it.
                if let Some(Ty::Option(inner)) = &b_ty
                    && matches!(
                        inner.as_ref(),
                        Ty::Map(..) | Ty::Seq(_) | Ty::Tuple(_) | Ty::Struct(_)
                    )
                {
                    b_raw = self.unwrap_option_raw(&b_raw, inner);
                    b_ty = Some((**inner).clone());
                }
                let b_str = wrap_recv(&b_raw, base);
                if let Some(Ty::Sum(sum)) = &b_ty
                    && let [arg] = args.as_slice()
                    && let ExprKind::Int(n) = arg.kind
                    && n > 0
                    && let Some(field) = self.tuple_sum_field(sum, (n - 1) as usize)
                    && let Some(arms) = self.tuple_sum_arms(sum, |items| {
                        let index = (n - 1) as usize;
                        Some(if index < items.len() {
                            format!("val.{index}")
                        } else {
                            missing_field_value(&field)
                        })
                    })
                {
                    return format!("(match {b_raw} {{ {arms} }})");
                }
                if args.len() == 1
                    && let ExprKind::Str(field) = &args[0].kind
                    && (matches!(b_ty, Some(Ty::Struct(_) | Ty::TaggedEnum(_)))
                        || matches!(base.kind, ExprKind::RecordLit(_)))
                {
                    return format!("{b_str}.{}", to_snake(field));
                }
                if let Some(Ty::Struct(name)) = &b_ty
                    && let [arg] = args.as_slice()
                    && let Some(sd) = self.env.structs.get(name)
                    && let Some(ty) = sd.projected_type()
                {
                    let rec = fresh_local_name("_record", scope);
                    let key = fresh_local_name("_field", scope);
                    let key_expr = self.emit_expr(arg, scope, Some(&Ty::Str));
                    let mut body = missing_field_value(&ty);
                    for (k, t) in sd.fields.iter().rev() {
                        let access = format!("{rec}.{}", to_snake(k));
                        let value = if let Ty::Tuple(ts) = t
                            && matches!(ty, Ty::Seq(_))
                        {
                            let entries =
                                (0..ts.len()).map(|i| format!("{access}.{i}")).collect::<Vec<_>>();
                            format!("[{}]", entries.join(", "))
                        } else {
                            access
                        };
                        body = format!("if {key} == {k:?} {{ {value} }} else {{ {body} }}");
                    }
                    return format!("{{ let {rec} = {b_raw}; let {key} = {key_expr}; {body} }}");
                }
                // Emission knows the shape of a tuple literal even when
                // a component's type is unknown. Singletons use sequences.
                let literal = match &base.kind {
                    ExprKind::Postfix(PostfixOp::Prime, inner) => &inner.kind,
                    kind => kind,
                };
                if let ExprKind::TupleLit(items) = literal
                    && items.len() > 1
                    && let [arg] = args.as_slice()
                    && let ExprKind::Int(index) = arg.kind
                    && index > 0
                    && index as usize <= items.len()
                {
                    return format!("{b_str}.{}", index - 1);
                }
                if args.len() == 1
                    && (matches!(b_ty, Some(Ty::Seq(_)))
                        || matches!(literal, ExprKind::TupleLit(xs) if xs.len() == 1))
                {
                    // TLA+ sequences are 1-indexed; Spock sequences are 0-indexed!
                    let idx = self.emit_seq_index(&args[0], scope);
                    return format!("{b_str}[{idx}]");
                }
                if let Some(Ty::Tuple(ts)) = &b_ty
                    && args.len() == 1
                {
                    if let ExprKind::Int(n) = args[0].kind
                        && n >= 1
                    {
                        return format!("{b_str}.{}", n - 1);
                    }
                    if !ts.is_empty() && ts.iter().all(|t| t == &ts[0]) {
                        let idx = self.emit_seq_index(&args[0], scope);
                        let tmp = fresh_local_name("_tup", scope);
                        let elems: Vec<String> =
                            (0..ts.len()).map(|i| format!("{tmp}.{i}")).collect();
                        return format!("{{ let {tmp} = {b_raw}; [{}][{idx}] }}", elems.join(", "));
                    }
                    if let ExprKind::FuncApply { base: inner, args: inner_args } = &base.kind
                        && let [karg] = args.as_slice()
                        && let ExprKind::Int(k) = karg.kind
                        && k >= 1
                        && inner_args.len() == 1
                        && let Some(Ty::Tuple(comps)) = self.guess_expr_ty(inner, scope)
                    {
                        return self.emit_projected_tuple_index(
                            inner,
                            &inner_args[0],
                            &comps,
                            k,
                            scope,
                        );
                    }
                    return self.emit_dynamic_tuple_index(base, &args[0], ts, scope);
                }
                if let Some(Ty::Option(inner)) = &b_ty
                    && let Ty::Tuple(ts) = inner.as_ref()
                    && args.len() == 1
                    && let ExprKind::Int(n) = args[0].kind
                    && n >= 1
                {
                    let idx = (n - 1) as usize;
                    if inner.is_finite_type(self.env) {
                        return format!(
                            "(match {b_raw} {{ Some(_opt_v) => _opt_v.{idx}, None => (choose _opt_v: {} {{ false }}).{idx} }})",
                            inner.render(),
                        );
                    }
                    let def_s =
                        ts.get(idx).map(|t| self.emit_default_val(t)).unwrap_or_else(|| "0".into());
                    return format!(
                        "(match {b_raw} {{ Some(_opt_v) => _opt_v.{idx}, None => ({def_s}) }})"
                    );
                }
                if let Some(Ty::Option(inner)) = &b_ty
                    && let Ty::Sum(sn) = inner.as_ref()
                    && args.len() == 1
                    && let ExprKind::Int(n) = args[0].kind
                    && n >= 1
                    && let Some(sd) = self.env.sums.get(sn)
                {
                    let idx = (n - 1) as usize;
                    let mut arms: Vec<String> = Vec::new();
                    let mut res_ty: Option<Ty> = None;
                    for (ctor, vty) in &sd.variants {
                        let fq = self.env.format_ctor(sn, ctor);
                        match vty {
                            Ty::Tuple(ts) if idx < ts.len() => {
                                if res_ty.is_none() {
                                    res_ty = Some(ts[idx].clone());
                                }
                                arms.push(format!("Some({fq} {{ val }}) => val.{idx}"));
                            }
                            Ty::Seq(et) if idx == 0 => {
                                if res_ty.is_none() {
                                    res_ty = Some((**et).clone());
                                }
                                arms.push(format!("Some({fq} {{ val }}) => val[0]"));
                            }
                            _ => {}
                        }
                    }
                    if !arms.is_empty() {
                        let def_s = res_ty
                            .as_ref()
                            .map(|t| self.emit_default_val(t))
                            .unwrap_or_else(|| "0".into());
                        arms.push(format!("_ => ({def_s})"));
                        return format!("(match {b_raw} {{ {} }})", arms.join(", "));
                    }
                }
                let key_exp: Option<Ty> = match &b_ty {
                    Some(Ty::Map(k, _)) => Some((**k).clone()),
                    _ => None,
                };
                let a_strs: Vec<String> = if args.len() == 1 {
                    vec![self.emit_expr(&args[0], scope, key_exp.as_ref())]
                } else {
                    args.iter()
                        .enumerate()
                        .map(|(i, a)| {
                            let exp_i = match &key_exp {
                                Some(Ty::Tuple(ts)) => ts.get(i),
                                _ => None,
                            };
                            self.emit_expr(a, scope, exp_i)
                        })
                        .collect()
                };
                let key = if a_strs.len() == 1 {
                    a_strs[0].clone()
                } else {
                    format!("({})", a_strs.join(", "))
                };
                format!("{b_str}[{key}]")
            }
            ExprKind::RecordLit(fields) => self.emit_record_lit(fields, scope, expected),
            ExprKind::RecordSet(fields) => {
                let fkeys: BTreeSet<&str> = fields.iter().map(|(k, _)| k.as_str()).collect();
                // Several tags: one variant's set for each, unless a struct with these fields can
                // hold them all, which the struct case below writes as it is.
                let as_enum = matches!(
                    expected,
                    Some(Ty::Set(inner)) if matches!(inner.as_ref(), Ty::TaggedEnum(_))
                );
                let has_struct = self.env.structs.values().any(|sd| {
                    sd.fields.iter().map(|(k, _)| k.as_str()).collect::<BTreeSet<_>>() == fkeys
                });
                if (as_enum || !has_struct)
                    && let Some(arms) = self.split_record_set_by_tag(expr, fields)
                {
                    let sets: Vec<String> =
                        arms.iter().map(|arm| self.emit_expr_inner(arm, scope, expected)).collect();
                    return format!("({})", sets.join(" | "));
                }
                // Check if this RecordSet matches a single variant of a `TaggedEnum`
                // (e.g. `TerminationMessage == [type : {TerminationMessageType}, pid : SlushLoopProcess]`).
                for te in self.env.tagged_enums.values() {
                    if let Some((_, fdom)) = fields.iter().find(|(k, _)| k == &te.tag_field)
                        && let ExprKind::SetLit(items) = &fdom.kind
                        && items.len() == 1
                    {
                        let tag_opt = match &items[0].kind {
                            ExprKind::Str(s) => Some(s.as_str()),
                            ExprKind::Ident(n) => self.env.str_const_ops.get(n).map(String::as_str),
                            _ => None,
                        };
                        if let Some(tag) = tag_opt
                            && let Some(variant) = te.variants.iter().find(|v| {
                                v.tla_tag == tag
                                    && v.fields.len() + 1 == fkeys.len()
                                    && v.fields.iter().all(|(fk, _)| fkeys.contains(fk.as_str()))
                            })
                        {
                            let ctor = self.env.format_ctor(&te.name, &variant.ctor_name);
                            let mut binders = Vec::new();
                            let mut finits = Vec::new();
                            for (fk, vdom) in fields {
                                if fk == &te.tag_field {
                                    continue;
                                }
                                let sp_f = to_snake(fk);
                                let fty =
                                    variant.fields.iter().find(|(k, _)| k == fk).map(|(_, t)| t);
                                if let ExprKind::SetLit(vitems) = &vdom.kind
                                    && vitems.len() == 1
                                {
                                    let val_s = self.emit_expr(&vitems[0], scope, fty);
                                    finits.push(format!("{sp_f}: {val_s}"));
                                } else {
                                    let ds = self.emit_set_value(vdom, scope);
                                    binders.push(format!("{sp_f} in {ds}"));
                                    finits.push(sp_f);
                                }
                            }
                            let ctor_expr = if finits.is_empty() {
                                ctor
                            } else {
                                format!("{ctor} {{ {} }}", finits.join(", "))
                            };
                            return if binders.is_empty() {
                                format!("{{{ctor_expr}}}")
                            } else {
                                format!("{{{ctor_expr} for {}}}", binders.join(", "))
                            };
                        }
                    }
                }
                // Find the struct definition whose field names match `fields`.
                let sname = match expected {
                    Some(Ty::Set(inner)) => match inner.as_ref() {
                        Ty::Struct(sn) => Some(sn.clone()),
                        _ => None,
                    },
                    _ => None,
                }
                .or_else(|| {
                    self.env.structs.iter().find_map(|(sn, sd)| {
                        let sk: BTreeSet<&str> =
                            sd.fields.iter().map(|(k, _)| k.as_str()).collect();
                        (sk == fkeys).then(|| sn.clone())
                    })
                });
                if let Some(sn) = sname {
                    let sd_fields = self.env.structs.get(&sn).map(|sd| sd.fields.clone());
                    let mut binders = Vec::new();
                    let mut finits = Vec::new();
                    for (fk, fdom) in fields {
                        let sp_f = to_snake(fk);
                        if let ExprKind::SetLit(items) = &fdom.kind
                            && items.len() == 1
                        {
                            let fty = sd_fields
                                .as_ref()
                                .and_then(|fs| fs.iter().find(|(k, _)| k == fk).map(|(_, t)| t));
                            let vs = match fty {
                                Some(ft) => self.typed_field_value(&items[0], scope, ft),
                                None => self.emit_expr(&items[0], scope, None),
                            };
                            finits.push(format!("{sp_f}: {vs}"));
                        } else {
                            let fty = sd_fields
                                .as_ref()
                                .and_then(|fs| fs.iter().find(|(k, _)| k == fk).map(|(_, t)| t));
                            // A field typed as a sum picks its variant from the
                            // field's type. Emit the domain in that context so a
                            // model value shared by two sums (`global` in both
                            // `replicas` and `slot`) gets this field's tag.
                            let ds = match fty {
                                Some(ft)
                                    if matches!(ft, Ty::Seq(_))
                                        && matches!(fdom.kind, ExprKind::FuncSet { .. }) =>
                                {
                                    self.emit_expr(
                                        fdom,
                                        scope,
                                        Some(&Ty::Set(Box::new(ft.clone()))),
                                    )
                                }
                                // A union such as `Slot \cup {global}` needs the
                                // field's own sum type to tag its model value;
                                // the same value can belong to another sum.
                                Some(ft @ Ty::Sum(_))
                                    if matches!(fdom.kind, ExprKind::Infix(InfixOp::Cup, ..)) =>
                                {
                                    self.emit_expr(
                                        fdom,
                                        scope,
                                        Some(&Ty::Set(Box::new(ft.clone()))),
                                    )
                                }
                                _ => self.emit_set_value(fdom, scope),
                            };
                            binders.push(format!("{sp_f} in {ds}"));
                            if let Some(Ty::Sum(sum_n)) = fty
                                && let Some(Ty::Set(dom_et)) = self.guess_expr_ty(fdom, scope)
                                && !matches!(dom_et.as_ref(), Ty::Sum(_))
                                && let Some((ctor, _)) = self.env.find_sum_variant(sum_n, &dom_et)
                            {
                                let fq = self.env.format_ctor(sum_n, &ctor);
                                finits.push(format!("{sp_f}: {fq} {{ val: {sp_f} }}"));
                            } else {
                                finits.push(sp_f);
                            }
                        }
                    }
                    let mut elem_expr = format!("{sn} {{ {} }}", finits.join(", "));
                    if let Some(Ty::Set(exp_in)) = expected
                        && let Ty::Sum(sum_n) = exp_in.as_ref()
                        && let Some((ctor, _)) =
                            self.env.find_sum_variant(sum_n, &Ty::Struct(sn.clone()))
                    {
                        let fq = self.env.format_ctor(sum_n, &ctor);
                        elem_expr = format!("{fq} {{ val: {elem_expr} }}");
                    }
                    if binders.is_empty() {
                        format!("{{ {elem_expr} }}")
                    } else {
                        format!("{{ {elem_expr} for {} }}", binders.join(", "))
                    }
                } else {
                    // Never `{}`: that typechecks, and its members would silently be gone.
                    let names: Vec<&str> = fields.iter().map(|(k, _)| k.as_str()).collect();
                    self.unresolved_expr(format!(
                        "cannot translate the record set with fields {}",
                        names.join(", ")
                    ))
                }
            }
            ExprKind::FieldAccess(base, field) => {
                // Check destructured tagged-enum fields first!
                if let ExprKind::Ident(n) = &base.kind
                    && let Some(fmap) = scope.destructured_fields.get(n)
                    && let Some(local) = fmap.get(field)
                {
                    return local.clone();
                }
                let mut b = self.emit_expr(base, scope, None);
                // A record literal used as a match subject needs a boundary
                // between its constructor and the subsequent match arms.
                if matches!(base.kind, ExprKind::RecordLit(_)) {
                    b = format!("({b})");
                }
                let mut bty = self.guess_expr_ty(base, scope);
                // TLA+ r.foo abbreviates r["foo"], including when r was
                // constructed as a function over a set of string keys.
                if let Some(Ty::Map(key, _)) = &bty
                    && matches!(**key, Ty::Str | Ty::Enum(_))
                {
                    let name = Expr::new(ExprKind::Str(field.clone()), expr.span);
                    let index = self.emit_expr(&name, scope, Some(key));
                    return format!("{}[{index}]", wrap_recv(&b, base));
                }
                if let Some(Ty::Option(inner)) = &bty {
                    if let Ty::Struct(stn) = inner.as_ref() {
                        if let Some(sd) = self.env.structs.get(stn)
                            && let Some((_, fty)) = sd.fields.iter().find(|(k, _)| k == field)
                        {
                            // An absent record has no field. Keep the failure
                            // lazy even when the field type cannot be enumerated.
                            let def_s = missing_field_value(fty);
                            return format!(
                                "(match {b} {{ Some(_ov) => _ov.{}, None => ({def_s}) }})",
                                to_snake(field),
                            );
                        }
                        let set_s = self.set_expr_for_type(inner);
                        if !set_s.contains("TODO") {
                            return format!(
                                "(match {b} {{ Some(_opt_v) => _opt_v.{}, None => (choose _opt_v in {set_s} {{ false }}).{} }})",
                                to_snake(field),
                                to_snake(field),
                            );
                        }
                    } else if let Ty::TaggedEnum(tn) = inner.as_ref()
                        && inner.is_finite_type(self.env)
                    {
                        b = format!(
                            "(match {b} {{ Some(_opt_v) => _opt_v, None => (choose _opt_v: {tn} {{ false }}) }})"
                        );
                        bty = Some((**inner).clone());
                    } else if matches!(inner.as_ref(), Ty::Sum(_)) {
                        let missing = missing_field_value(inner);
                        b = format!(
                            "(match {b} {{ Some(_opt_v) => _opt_v, None => ({missing}) }})"
                        );
                        bty = Some((**inner).clone());
                    }
                }
                // Field access on a Sum enum (e.g. `buf[p].op` / `regFile[p][r].op` on `RegValueVal = Request | FreeRegValue`)!
                if let Some(Ty::Sum(sn)) = &bty
                    && let Some(sd) = self.env.sums.get(sn).cloned()
                {
                    let matching: Vec<(String, Ty)> = sd
                        .variants
                        .iter()
                        .filter_map(|(ctor, vt)| match vt {
                            Ty::TaggedEnum(tn) => {
                                let te = self.env.tagged_enums.get(tn)?;
                                if field == &te.tag_field
                                    || te
                                        .variants
                                        .iter()
                                        .any(|v| v.fields.iter().any(|(k, _)| k == field))
                                {
                                    Some((ctor.clone(), vt.clone()))
                                } else {
                                    None
                                }
                            }
                            Ty::Struct(stn) => {
                                let st = self.env.structs.get(stn)?;
                                if st.fields.iter().any(|(k, _)| k == field) {
                                    Some((ctor.clone(), vt.clone()))
                                } else {
                                    None
                                }
                            }
                            _ => None,
                        })
                        .collect();
                    if matching.len() > 1 {
                        // Multiple sum variants own `field`: dispatch every variant cleanly!
                        let sp_f = to_snake(field);
                        // Check if any variant produces a String tag (so enum tags should match String too).
                        let needs_str = matching.iter().any(|(_, vt)| {
                            matches!(vt, Ty::TaggedEnum(tn) if self.env.tagged_enums.get(tn).is_some_and(|te| field == &te.tag_field))
                        });
                        let mut arms = Vec::new();
                        let optional = self.shared_optional_field(sn, field);
                        let mut first_field_ty: Option<Ty> = None;
                        for (ctor, vt) in &matching {
                            let fq = self.env.format_ctor(sn, ctor);
                            match vt {
                                Ty::TaggedEnum(tn) => {
                                    let te = self.env.tagged_enums.get(tn).unwrap();
                                    if field == &te.tag_field {
                                        first_field_ty.get_or_insert(Ty::Str);
                                        let inner_arms: Vec<String> = te
                                            .variants
                                            .iter()
                                            .map(|v| {
                                                let vc =
                                                    self.env.format_ctor(&te.name, &v.ctor_name);
                                                let pat = if v.fields.is_empty() {
                                                    vc
                                                } else {
                                                    format!("{vc} {{ .. }}")
                                                };
                                                format!("{pat} => {:?}", v.tla_tag)
                                            })
                                            .collect();
                                        arms.push(format!(
                                            "{fq} {{ val }} => (match val {{ {} }})",
                                            inner_arms.join(", ")
                                        ));
                                    } else {
                                        let mut inner_arms = Vec::new();
                                        for v in &te.variants {
                                            let vc = self.env.format_ctor(&te.name, &v.ctor_name);
                                            if let Some((_, ft)) =
                                                v.fields.iter().find(|(k, _)| k == field)
                                            {
                                                first_field_ty.get_or_insert_with(|| ft.clone());
                                                inner_arms.push(format!(
                                                    "{vc} {{ {sp_f}, .. }} => {sp_f}"
                                                ));
                                            }
                                        }
                                        arms.push(format!(
                                            "{fq} {{ val }} => (match val {{ {} }})",
                                            inner_arms.join(", ")
                                        ));
                                    }
                                }
                                Ty::Struct(stn) => {
                                    let st = self.env.structs.get(stn).unwrap();
                                    let ft =
                                        st.fields.iter().find(|(k, _)| k == field).map(|(_, t)| t);
                                    if let Some(sum) =
                                        self.env.sum_fields.get(sn).and_then(|fs| fs.get(field))
                                        && let Some(ft) = ft
                                        && let Some((ctor, _)) = self.env.find_sum_variant(sum, ft)
                                    {
                                        let wrap = self.env.format_ctor(sum, &ctor);
                                        first_field_ty.get_or_insert_with(|| Ty::Sum(sum.clone()));
                                        arms.push(format!(
                                            "{fq} {{ val }} => {wrap} {{ val: val.{sp_f} }}"
                                        ));
                                    } else if needs_str
                                        && let Some(Ty::Enum(en)) = ft
                                        && let Some(ed) = self.env.enums.get(en)
                                    {
                                        first_field_ty.get_or_insert(Ty::Str);
                                        let inner_arms: Vec<String> = ed
                                            .variants
                                            .iter()
                                            .map(|(raw, vn)| {
                                                format!(
                                                    "{} => {raw:?}",
                                                    self.env.format_ctor(en, vn)
                                                )
                                            })
                                            .collect();
                                        arms.push(format!(
                                            "{fq} {{ val }} => (match val.{sp_f} {{ {} }})",
                                            inner_arms.join(", ")
                                        ));
                                    } else if let Some(ty) = &optional
                                        && !matches!(ft, Some(Ty::Option(_)))
                                    {
                                        first_field_ty.get_or_insert_with(|| ty.clone());
                                        arms.push(format!("{fq} {{ val }} => Some(val.{sp_f})"));
                                    } else {
                                        if let Some(t) = ft {
                                            first_field_ty.get_or_insert_with(|| t.clone());
                                        }
                                        arms.push(format!("{fq} {{ val }} => val.{sp_f}"));
                                    }
                                }
                                _ => {}
                            }
                        }
                        if matching.len() < sd.variants.len()
                            && let Some(ft) = first_field_ty
                        {
                            arms.push(format!("_ => {}", missing_field_value(&ft)));
                        }
                        return format!("(match {b} {{ {} }})", arms.join(", "));
                    }
                    if let Some((ctor, inner_ty)) = matching.into_iter().next() {
                        let fq = self.env.format_ctor(sn, &ctor);
                        if let Ty::Struct(stn) = &inner_ty
                            && let Some(st) = self.env.structs.get(stn)
                            && let Some((_, fty)) = st.fields.iter().find(|(k, _)| k == field)
                        {
                            let sp_f = to_snake(field);
                            let def_s = missing_field_value(fty);
                            return format!(
                                "(match {b} {{ {fq} {{ val }} => val.{sp_f}, _ => ({def_s}) }})"
                            );
                        }
                        b = format!(
                            "(match {b} {{ {fq} {{ val }} => val, _ => choose _d: {} {{ false }} }})",
                            inner_ty.render()
                        );
                        bty = Some(inner_ty);
                    }
                }
                // Field access on a TaggedEnum value (e.g. `YoYo`'s `msg.sndr`, `msg.val`, `msg.reply`)!
                if let Some(Ty::TaggedEnum(tn)) = &bty
                    && let Some(te) = self.env.tagged_enums.get(tn)
                {
                    let sp_f = to_snake(field);
                    if field == &te.tag_field {
                        // Return the tag string/enum via match over variants; only emit enum
                        // constructors when ALL variants resolve to the SAME enum (and expected != Str)!
                        let uniform_enum: Option<String> = if matches!(expected, Some(Ty::Str)) {
                            None
                        } else {
                            let resolved: Vec<Option<(String, String)>> = te
                                .variants
                                .iter()
                                .map(|v| self.env.resolve_enum_lit(&v.tla_tag, expected))
                                .collect();
                            if let Some(Some((first_en, _))) = resolved.first()
                                && resolved
                                    .iter()
                                    .all(|r| matches!(r, Some((en, _)) if en == first_en))
                            {
                                Some(first_en.clone())
                            } else {
                                None
                            }
                        };
                        let arms: Vec<String> = te
                            .variants
                            .iter()
                            .map(|v| {
                                let ctor = self.env.format_ctor(&te.name, &v.ctor_name);
                                let pat = if v.fields.is_empty() {
                                    ctor
                                } else {
                                    format!("{ctor} {{ .. }}")
                                };
                                let tv = if let Some(ref en) = uniform_enum
                                    && let Some((_, vn)) = self
                                        .env
                                        .resolve_enum_lit(&v.tla_tag, Some(&Ty::Enum(en.clone())))
                                {
                                    self.env.format_ctor(en, &vn)
                                } else {
                                    format!("{:?}", v.tla_tag)
                                };
                                format!("{pat} => {tv}")
                            })
                            .collect();
                        return format!("(match {b} {{ {} }})", arms.join(", "));
                    }
                    if let Some(ty) = te.shared_optional_field(field) {
                        let arms = te
                            .variants
                            .iter()
                            .map(|v| {
                                let ctor = self.env.format_ctor(&te.name, &v.ctor_name);
                                if let Some((_, slot)) =
                                    v.fields.iter().find(|(name, _)| name == field)
                                {
                                    let value = if slot == ty {
                                        sp_f.clone()
                                    } else {
                                        format!("Some({sp_f})")
                                    };
                                    format!("{ctor} {{ {sp_f}, .. }} => {value}")
                                } else {
                                    let pattern = if v.fields.is_empty() {
                                        ctor
                                    } else {
                                        format!("{ctor} {{ .. }}")
                                    };
                                    format!("{pattern} => ({})", missing_field_value(ty))
                                }
                            })
                            .collect::<Vec<_>>();
                        return format!("(match {b} {{ {} }})", arms.join(", "));
                    }
                    let all_have =
                        te.variants.iter().all(|v| v.fields.iter().any(|(k, _)| k == field));
                    if all_have {
                        let arms: Vec<String> = te
                            .variants
                            .iter()
                            .map(|v| {
                                let ctor = self.env.format_ctor(&te.name, &v.ctor_name);
                                format!("{ctor} {{ {sp_f}, .. }} => {sp_f}")
                            })
                            .collect();
                        return format!("(match {b} {{ {} }})", arms.join(", "));
                    }
                    let field_tys: Vec<&Ty> = te
                        .variants
                        .iter()
                        .filter_map(|v| v.fields.iter().find(|(k, _)| k == field).map(|(_, t)| t))
                        .collect();
                    // A concrete response can omit a field read only in
                    // another action branch. Preserve the demanded error,
                    // including construction of the response itself.
                    if field_tys.is_empty()
                        && let Some(ty) = expected
                    {
                        let absent = missing_field_value(ty);
                        return format!("({{ let _record = {b}; {absent} }})");
                    }
                    let best_fty = field_tys
                        .iter()
                        .copied()
                        .find(|t| matches!(t, Ty::Sum(_)))
                        .or_else(|| field_tys.first().copied());
                    if let Some(fty) = best_fty {
                        let lift_field = |vft: &Ty| -> String {
                            if let Ty::Sum(sn) = fty
                                && vft != fty
                                && let Some((sc, _)) = self.env.find_sum_variant(sn, vft)
                            {
                                let fq = self.env.format_ctor(sn, &sc);
                                format!("{fq} {{ val: {sp_f} }}")
                            } else {
                                sp_f.clone()
                            }
                        };
                        if matches!(
                            fty,
                            Ty::Option(_)
                                | Ty::Int
                                | Ty::Nat
                                | Ty::Bool
                                | Ty::Map(_, _)
                                | Ty::Seq(_)
                                | Ty::Set(_)
                                | Ty::Tuple(_)
                                | Ty::Struct(_)
                                | Ty::TaggedEnum(_)
                                | Ty::Str
                        ) || (matches!(fty, Ty::Sum(_)) && !fty.is_finite_type(self.env))
                        {
                            // A different variant does not supply a default
                            // value. Fail only when that field is evaluated.
                            let default_val = missing_field_value(fty);
                            let mut arms: Vec<String> = te
                                .variants
                                .iter()
                                .filter_map(|v| {
                                    let (_, vft) = v.fields.iter().find(|(k, _)| k == field)?;
                                    let ctor = self.env.format_ctor(&te.name, &v.ctor_name);
                                    Some(format!("{ctor} {{ {sp_f}, .. }} => {}", lift_field(vft)))
                                })
                                .collect();
                            arms.push(format!("_ => ({default_val})"));
                            return format!("(match {b} {{ {} }})", arms.join(", "));
                        }
                        if fty.is_finite_type(self.env) {
                            // If caller explicitly expects a concrete member of a `Ty::Sum` field
                            // (e.g. `expected = Values` on `m.value: ValueVal` in FastPaxos),
                            // choose `_fv` directly at `exp_ty` and wrap `_fv` on Sum variants!
                            let (choose_ty, target_sum_ctor): (&Ty, Option<(String, String)>) =
                                if let (Ty::Sum(sn), Some(raw_exp)) = (fty, expected)
                                    && let exp_ty = match raw_exp {
                                        Ty::Option(inn) => inn.as_ref(),
                                        other => other,
                                    }
                                    && exp_ty != fty
                                    && exp_ty.is_finite_type(self.env)
                                    && let Some((sc, _)) = self.env.find_sum_variant(sn, exp_ty)
                                {
                                    (exp_ty, Some((sn.clone(), sc)))
                                } else {
                                    (fty, None)
                                };
                            let mut arms: Vec<String> = te
                                .variants
                                .iter()
                                .filter_map(|v| {
                                    let (_, vft) = v.fields.iter().find(|(k, _)| k == field)?;
                                    let ctor = self.env.format_ctor(&te.name, &v.ctor_name);
                                    if let Some((ref sn, ref sc)) = target_sum_ctor {
                                        if vft == fty {
                                            let fq = self.env.format_ctor(sn, sc);
                                            Some(format!(
                                                "{ctor} {{ {sp_f}, .. }} => {sp_f} == {fq} {{ val: _fv }}"
                                            ))
                                        } else if vft == choose_ty {
                                            Some(format!("{ctor} {{ {sp_f}, .. }} => {sp_f} == _fv"))
                                        } else {
                                            Some(format!("{ctor} {{ .. }} => false"))
                                        }
                                    } else {
                                        Some(format!(
                                            "{ctor} {{ {sp_f}, .. }} => {} == _fv",
                                            lift_field(vft)
                                        ))
                                    }
                                })
                                .collect();
                            arms.push("_ => false".into());
                            return format!(
                                "(choose _fv: {} {{ match {b} {{ {} }} }})",
                                choose_ty.render(),
                                arms.join(", ")
                            );
                        }
                    }
                }
                if let Some(Ty::Tuple(ts)) = &bty
                    && ts.len() == 2
                    && ts.iter().all(|t| matches!(t, Ty::Int | Ty::Nat))
                {
                    if field == "num" {
                        return format!("{b}.0");
                    }
                    if field == "den" {
                        return format!("{b}.1");
                    }
                }
                format!("{b}.{}", to_snake(field))
            }
            ExprKind::TupleLit(items) => {
                if items.is_empty() {
                    if let Some(Ty::Option(inner)) = expected {
                        // A configured model value such as Nil is distinct
                        // from an empty sequence (or empty function).
                        if matches!(inner.as_ref(), Ty::Seq(_) | Ty::Map(..))
                            && !self.env.sentinels.keys().any(|name| {
                                self.defs.get(name.as_str()).is_some_and(|d|
                                    matches!(&d.body.kind, ExprKind::TupleLit(items) if items.is_empty()))
                            })
                        {
                            return self.emit_expr(expr, scope, Some(inner));
                        }
                        return "None".into();
                    }
                    if let Some(Ty::Map(kt, vt)) = expected {
                        let default_v = match vt.as_ref() {
                            Ty::Int | Ty::Nat | Ty::Range { .. } | Ty::Alias(_) => "0".to_string(),
                            Ty::Bool => "false".to_string(),
                            Ty::Str => "\"\"".to_string(),
                            // `None` needs its option type at the empty map's
                            // value position, as hudi's `EmptyFileEntries`.
                            Ty::Option(inner)
                                if !matches!(inner.as_ref(), Ty::Unknown(_) | Ty::Var(_)) =>
                            {
                                format!("{{ let _none: {} = None; _none }}", vt.render())
                            }
                            // The body of a map over no keys is unreachable.
                            // Its value type need not be enumerable.
                            _ => missing_field_value(vt),
                        };
                        return format!(
                            "{{ let _ek: Set<{}> = {{}}; {{ _k -> {default_v} for _k in _ek }} }}",
                            kt.render()
                        );
                    }
                    return "[]".into();
                }
                if let Some(Ty::Map(_, vty)) = expected {
                    let entries: Vec<String> = items
                        .iter()
                        .enumerate()
                        .map(|(i, it)| {
                            let vs = self.emit_expr(it, scope, Some(vty.as_ref()));
                            format!("{} -> {vs}", i + 1)
                        })
                        .collect();
                    return format!("{{{}}}", entries.join(", "));
                }
                if items.len() == 1 || matches!(expected, Some(Ty::Seq(_))) {
                    let elem_ty = match expected {
                        Some(Ty::Seq(t)) => Some(t.as_ref()),
                        _ => None,
                    };
                    let ps: Vec<String> =
                        items.iter().map(|it| self.emit_expr(it, scope, elem_ty)).collect();
                    return format!("[{}]", ps.join(", "));
                }
                let ps: Vec<String> = items
                    .iter()
                    .enumerate()
                    .map(|(i, it)| {
                        let exp_i = match expected {
                            Some(Ty::Tuple(ts)) => ts.get(i),
                            _ => None,
                        };
                        let s = self.emit_expr(it, scope, exp_i);
                        if s == "None"
                            && let Some(Ty::Option(inner)) = exp_i
                            && !matches!(inner.as_ref(), Ty::Unknown(_))
                        {
                            format!("{{ let _none: Option<{}> = None; _none }}", inner.render())
                        } else {
                            s
                        }
                    })
                    .collect();
                format!("({})", ps.join(", "))
            }
            ExprKind::Except { base, updates } => self.emit_except(base, updates, scope, expected),
            ExprKind::ModuleRef { prefix, op } => self.emit_module_ref(prefix, op, scope, expected),
            // A literal action subscript is unchanged under any successor,
            // including a partial witness inside ENABLED. The action must
            // still be evaluated first, since it can fail when demanded.
            ExprKind::Stutter { no_stutter, action, vars }
                if scope.in_state_method
                    && !scope.in_step_prop
                    && matches!(
                        vars.kind,
                        ExprKind::Bool(_) | ExprKind::Int(_) | ExprKind::Str(_)
                    ) =>
            {
                let value = self.emit_expr(action, scope, Some(&Ty::Bool));
                if *no_stutter {
                    format!("(({value}) && false)")
                } else {
                    format!("(({value}) || true)")
                }
            }
            // Inside a predicate on a complete successor, [A]_v and
            // <<A>>_v use short-circuit Boolean semantics, not new choices.
            ExprKind::Stutter { no_stutter, action, vars }
                if scope.in_state_method
                    && !scope.in_step_prop
                    && self.var_set.iter().all(|v| scope.primed_locals.contains_key(*v))
                    && let Some(test) = self.frame_test(vars, *no_stutter) =>
            {
                let action = self.inline_step_action(action, 8);
                let op = if *no_stutter { InfixOp::And } else { InfixOp::Or };
                let value = self.emit_infix(&op, &action, &test, scope, Some(&Ty::Bool));
                format!("({value})")
            }
            ExprKind::Unsupported(txt) => {
                self.unresolved_expr(format!("unsupported TLA+ expression {txt}"))
            }
            _ => self.unresolved_expr("unsupported TLA+ expression".into()),
        }
    }

    // The CLI can write a partial translation even when migration fails.
    // Leave a hole in that file so checking it cannot prove a placeholder.
    fn unresolved_expr(&mut self, message: String) -> String {
        self.unsupported_errors.push(message);
        "/* TODO(migrate) */ _unresolved_tla_expression()".into()
    }

    // A finite record type can admit more values than its TLA+ domain.
    // In particular, fields sharing an enum may permit different subsets.
    fn can_enumerate_named_type(&self, name: &str, ty: &Ty) -> bool {
        ty.is_finite_type(self.env)
            && self
                .record_domain(name)
                .is_none_or(|domain| self.set_expr_exact_match_ty(domain, ty, None, 0))
    }

    // The field type may not capture a finite set such as SUBSET {1} or
    // {"read", "write"}. Enumerate the domain in the original definition.
    fn record_domain(&self, name: &str) -> Option<&'a Expr> {
        let ty = self.env.set_def_types.get(name)?;
        let def = *self.defs.get(name)?;
        match ty {
            Ty::Struct(_) if matches!(def.body.kind, ExprKind::RecordSet(_)) => Some(&def.body),
            // A tagged enum can include more values than the union. Use
            // the actual record sets when the type cannot enumerate them.
            Ty::TaggedEnum(_)
                if def.params.is_empty()
                    && !def.is_recursive
                    && self.resolve_record_set_arms(&def.body).is_some()
                    && !self.set_expr_exact_match_ty(&def.body, ty, None, 0) =>
            {
                Some(&def.body)
            }
            _ => None,
        }
    }

    fn emit_named_domain(&mut self, name: &str, ty: &Ty, scope: &Scope) -> String {
        if let Some(expr) = self.record_domain(name) {
            let set = self.emit_expr(expr, scope, Some(&Ty::Set(Box::new(ty.clone()))));
            if matches!(expr.kind, ExprKind::Infix(..)) { format!("({set})") } else { set }
        } else {
            self.set_expr_for_type(ty)
        }
    }

    fn emit_ident(&mut self, name: &str, scope: &Scope) -> String {
        if name == "EmptyBag" {
            return "{}".into();
        }
        if let Some(l) = scope.locals.get(name) {
            return l.clone();
        }
        if let Some(local) = scope.state_var_locals.get(name) {
            return local.clone();
        }
        if self.env.sentinels.contains_key(name) {
            return "None".into();
        }
        if let Some(ci) = self.env.consts.get(name) {
            return ci.spock_name.clone();
        }
        if self.var_set.contains(name) {
            if let Some(sv) = self.split_vars.get(name).cloned() {
                // A read of the complete message set cannot union distinct
                // bucket structs or discard payload-free constructors.
                self.needs_unsplit_layout = true;
                return self.emit_split_var_value(&sv, scope);
            }
            if scope.in_init && !scope.in_state_method {
                // A read through a helper must fail only if evaluated. An
                // empty typed choice also preserves lazy IF and boolean guards.
                let ty = self.env.vars.get(name).map(Ty::render).unwrap_or_else(|| "Int".into());
                return format!(
                    "({{ let _unbound: Set<{ty}> = {{}}; choose _missing in _unbound {{ false }} }})"
                );
            }
            let f = &self.var_names[name];
            return if scope.in_state_method { format!("self.{f}") } else { f.clone() };
        }
        // A configured model value can share the spelling of a state
        // variable. Follow the lexical lookup order used by infer_expr.
        if self.env.atom_members.contains_key(name) {
            return self.env.atom_name(name).to_owned();
        }
        if let Some(d) = self.defs.get(name)
            && d.params.is_empty()
            && !self.env.cfg_overrides.contains_key(name)
            && self.shifted_nat_bound(&d.body, None).is_some()
        {
            return self.unresolved_expr("enumerating Nat requires a finite override".into());
        }
        if let Some(ty) = self.env.set_def_types.get(name) {
            return self.emit_named_domain(name, ty, scope);
        }
        if let Some(cname) = self.const_hoisted_ops.get(name) {
            return cname.clone();
        }
        if let Some(sig) = self.env.ops.get(name)
            && let Some(sp) = self.op_names.get(name)
        {
            // If referencing an elided TypeOK inside another invariant (e.g. `Inv == TypeOK /\ ...`),
            // substitute `true` since State types already enforce it!
            if !self.opts.keep_typeok
                && is_type_invariant_name(name)
                && self.defs.get(name).is_some_and(|d| self.is_typeok_fully_covered(d))
            {
                return "true".into();
            }
            return if sig.uses_state && scope.in_state_method {
                format!("self.{sp}()")
            } else if sig.params.is_empty() {
                format!("{sp}()")
            } else {
                sp.clone()
            };
        }
        // DyadicRationals zero-arg constants `Zero` / `One` & TLCExt `Trace` when not defined in module.
        if name == "Zero" {
            return "(0, 1)".into();
        }
        if name == "One" {
            return "(1, 1)".into();
        }
        if name == "Trace" {
            return "[]".into();
        }
        // Parameterized `Alias(n-1)!Op` stores the argument as raw text, so
        // the identifier is `n-1` rather than an infix expression.
        if let Some(recovered) = recover_raw_instance_arg(name) {
            return self.emit_expr(&recovered, scope, None);
        }
        to_snake(name)
    }

    fn configured_nat(&self) -> bool {
        self.env.nat_override.is_some() || self.cfg.constants.iter().any(|c| c.name == "Nat")
    }

    // A finite replacement need not be a range. Test the actual set,
    // including its holes, even inside a record or subset predicate.
    fn nat_membership(&mut self, value: &str) -> String {
        if !self.configured_nat() {
            return format!("({value} >= 0)");
        }
        if let Some(set) = self.finite_nat_set() {
            return format!("({value} in {set})");
        }
        self.unresolved_expr("unsupported Nat override in membership".into())
    }

    // A configured `Nat <- 0..N` or `Nat = {0, 1, 2}` is a finite set.
    // An unbounded Nat stays a hole: inventing `0..N` would hide states.
    fn finite_nat_set(&self) -> Option<String> {
        if let Some(ov) = &self.env.nat_override {
            return Some(self.set_expr_for_type(ov));
        }
        let assign = self.cfg.constants.iter().find(|c| c.name == "Nat" && c.module.is_none())?;
        use crate::cfg::{AssignKind, CfgVal};
        let nums = match &assign.kind {
            AssignKind::Value(CfgVal::Set(items)) => items
                .iter()
                .map(|item| match item {
                    CfgVal::Int(n) => Some(n.to_string()),
                    _ => None,
                })
                .collect::<Option<Vec<_>>>()?,
            AssignKind::Override(target) => {
                let def = self.defs.get(target.as_str())?;
                let ExprKind::SetLit(items) = &def.body.kind else { return None };
                if !def.params.is_empty() || self.env.cfg_overrides.contains_key(target) {
                    return None;
                }
                items
                    .iter()
                    .map(|item| match item.kind {
                        ExprKind::Int(n) => Some(n.to_string()),
                        _ => None,
                    })
                    .collect::<Option<Vec<_>>>()?
            }
            _ => return None,
        };
        (!nums.is_empty()).then(|| format!("{{{}}}", nums.join(", ")))
    }

    fn is_applied_nat_function(&self, name: &str) -> bool {
        if self.configured_nat() {
            return false;
        }
        let Some(def) = self.defs.get(name) else { return false };
        let ExprKind::FuncLit { bounds, .. } = &def.body.kind else { return false };
        let [bound] = bounds.as_slice() else { return false };
        if bound.pats.len() != 1
            || !matches!(bound.domain.kind, ExprKind::NatSet | ExprKind::IntSet)
        {
            return false;
        }
        self.only_applied_as_function(name)
    }

    fn only_applied_as_function(&self, name: &str) -> bool {
        fn bounds_ok(bounds: &[crate::ast::QuantBound], name: &str) -> bool {
            bounds.iter().all(|bound| walk(&bound.domain, name))
        }
        fn walk(expr: &Expr, name: &str) -> bool {
            match &expr.kind {
                ExprKind::FuncApply { base, args } if matches!(&base.kind, ExprKind::Ident(n) if n == name) => {
                    args.iter().all(|arg| walk(arg, name))
                }
                ExprKind::Ident(n) if n == name => false,
                ExprKind::Bool(_)
                | ExprKind::Int(_)
                | ExprKind::Str(_)
                | ExprKind::NatSet
                | ExprKind::IntSet
                | ExprKind::BoolSet
                | ExprKind::StrSet
                | ExprKind::PrevFuncVal
                | ExprKind::Unsupported(_) => true,
                ExprKind::Ident(_) => true,
                ExprKind::Apply { callee, args } | ExprKind::FuncApply { base: callee, args } => {
                    walk(callee, name) && args.iter().all(|arg| walk(arg, name))
                }
                ExprKind::ModuleRef { op, .. } => walk(op, name),
                ExprKind::Prefix(_, inner)
                | ExprKind::Postfix(_, inner)
                | ExprKind::FieldAccess(inner, _) => walk(inner, name),
                ExprKind::Infix(_, lhs, rhs) => walk(lhs, name) && walk(rhs, name),
                ExprKind::ConjList(xs)
                | ExprKind::DisjList(xs)
                | ExprKind::SetLit(xs)
                | ExprKind::TupleLit(xs) => xs.iter().all(|x| walk(x, name)),
                ExprKind::Quant { bounds, body, .. } => bounds_ok(bounds, name) && walk(body, name),
                ExprKind::UnboundedQuant { body, .. } | ExprKind::TemporalQuant { body, .. } => {
                    walk(body, name)
                }
                ExprKind::Choose { domain, body, .. } => {
                    domain.as_ref().is_none_or(|d| walk(d, name)) && walk(body, name)
                }
                ExprKind::If { cond, then_br, else_br } => {
                    walk(cond, name) && walk(then_br, name) && walk(else_br, name)
                }
                ExprKind::Case { arms, other } => {
                    arms.iter().all(|(g, v)| walk(g, name) && walk(v, name))
                        && other.as_ref().is_none_or(|o| walk(o, name))
                }
                ExprKind::Let { defs, body } => {
                    defs.iter().all(|d| walk(&d.body, name)) && walk(body, name)
                }
                ExprKind::SetFilter { bound, filter } => {
                    walk(&bound.domain, name) && walk(filter, name)
                }
                ExprKind::SetMap { expr, bounds } | ExprKind::FuncLit { bounds, body: expr } => {
                    bounds_ok(bounds, name) && walk(expr, name)
                }
                ExprKind::FuncSet { domain, codomain } => {
                    walk(domain, name) && walk(codomain, name)
                }
                ExprKind::RecordLit(fields) | ExprKind::RecordSet(fields) => {
                    fields.iter().all(|(_, v)| walk(v, name))
                }
                ExprKind::Except { base, updates } => {
                    walk(base, name)
                        && updates.iter().all(|u| {
                            walk(&u.value, name)
                                && u.path.iter().all(|step| match step {
                                    crate::ast::ExceptStep::Index(xs) => {
                                        xs.iter().all(|x| walk(x, name))
                                    }
                                    crate::ast::ExceptStep::Field(_) => true,
                                })
                        })
                }
                ExprKind::Fairness { vars, action, .. }
                | ExprKind::Stutter { vars, action, .. } => walk(vars, name) && walk(action, name),
                ExprKind::Lambda { body, .. } => walk(body, name),
            }
        }
        self.module.defs.iter().all(|d| d.name == name || walk(&d.body, name))
            && self.module.assumes.iter().all(|a| walk(&a.expr, name))
    }

    fn emit_applied_nat_function(
        &mut self,
        def: &OpDef,
        sig: &crate::infer::OpSig,
        is_method: bool,
        out: &mut String,
    ) -> bool {
        if !self.is_applied_nat_function(&def.name) {
            return false;
        }
        let ExprKind::FuncLit { bounds, body } = &def.body.kind else { return false };
        let BoundPat::Ident(param) = &bounds[0].pats[0] else { return false };
        let fname = self.op_names[&def.name].clone();
        let mut scope = Scope::new(is_method);
        let mut params = Vec::new();
        if is_method {
            params.push("self".to_string());
        }
        for (pname, pty) in &sig.params {
            let sp = fresh_local_name(pname, &scope);
            scope.locals.insert(pname.clone(), sp.clone());
            scope.local_tys.insert(pname.clone(), pty.clone());
            params.push(format!("{sp}: {}", pty.render()));
        }
        let sp = fresh_local_name(param, &scope);
        scope.locals.insert(param.clone(), sp.clone());
        scope.local_tys.insert(param.clone(), Ty::Int);
        params.push(format!("{sp}: Int"));
        let ret = match &sig.ret {
            Ty::Map(_, value) => value.render(),
            other if !matches!(other, Ty::Unknown(_) | Ty::Var(_)) => other.render(),
            _ => "Int".to_string(),
        };
        // Lifting an infinite function into a method must retain the
        // application domain, even if its body never uses the argument.
        // Demand the check here so an unselected caller branch stays lazy.
        let rendered = self.emit_expr(body, &scope, Some(&Ty::Int));
        let rendered = if matches!(bounds[0].domain.kind, ExprKind::NatSet) {
            let guard = fresh_local_name("_checked_nat_key", &scope);
            format!("let {guard} = {sp} >= 0 || (choose _key in {{false}} {{ false }}); {rendered}")
        } else {
            rendered
        };
        let indent = if is_method { "    " } else { "" };
        out.push_str(&format!(
            "{indent}fn {fname}({}) -> {ret} {{\n{indent}    {rendered}\n{indent}}}\n\n",
            params.join(", ")
        ));
        true
    }

    fn atom_excluded_from(&self, lhs: &Expr, rhs: &Expr, scope: &Scope) -> bool {
        let Some(Ty::Atom(_)) = self.guess_expr_ty(lhs, scope) else { return false };
        fn number_or_string(expr: &Expr) -> bool {
            match &expr.kind {
                ExprKind::NatSet | ExprKind::IntSet | ExprKind::StrSet => true,
                ExprKind::SetFilter { bound, .. } => number_or_string(&bound.domain),
                _ => false,
            }
        }
        number_or_string(rhs)
    }

    fn emit_module_ref(
        &mut self,
        prefix: &[String],
        op: &Expr,
        scope: &Scope,
        expected: Option<&Ty>,
    ) -> String {
        let defs_owned = self.defs_owned();
        if let Some(sub) = crate::infer::resolve_subexpr_ref(prefix, op, &defs_owned) {
            return self.emit_expr(sub, scope, expected);
        }
        let (callee, args) = match &op.kind {
            ExprKind::Apply { callee, args } => (callee.as_ref(), args.as_slice()),
            ExprKind::Ident(_) => (op, &[][..]),
            _ => {
                return self.unresolved_expr(format!(
                    "unresolved module reference {}!<expression>",
                    prefix.join("!")
                ));
            }
        };
        let ExprKind::Ident(name) = &callee.kind else {
            return self.unresolved_expr(format!(
                "unresolved module reference {}!<expression>",
                prefix.join("!")
            ));
        };
        let qualified = format!("{}_{name}", prefix.join("_"));
        if self.defs.contains_key(qualified.as_str()) {
            let rewritten = Expr::new(ExprKind::Ident(qualified), callee.span);
            return if args.is_empty() {
                self.emit_expr(&rewritten, scope, expected)
            } else {
                self.emit_apply(&rewritten, args, scope, expected)
            };
        }
        // `LET T == INSTANCE TLC IN T!PrintT(msg)` is TLC's operator, not a
        // user definition. The instance alias does not change PrintT.
        if matches!(
            name.as_str(),
            "PrintT" | "Print" | "Assert" | "ToString" | "TLCGet" | "TLCSet" | "RandomElement"
        ) {
            return if args.is_empty() {
                self.emit_expr(callee, scope, expected)
            } else {
                self.emit_apply(callee, args, scope, expected)
            };
        }
        self.unresolved_expr(format!("unresolved module reference {}!{name}", prefix.join("!")))
    }

    fn guess_fold_acc_ty(
        &self,
        op: &Expr,
        base: &Expr,
        set: &Expr,
        scope: &Scope,
        expected: Option<&Ty>,
    ) -> Option<Ty> {
        let empty_tuple_base = matches!(&base.kind, ExprKind::TupleLit(xs) if xs.is_empty());
        let base_ty = if empty_tuple_base { None } else { self.guess_expr_ty(base, scope) };
        if let Some(ty) = base_ty {
            return Some(ty);
        }
        if let Some(ty) = expected {
            return Some(ty.clone());
        }
        let from_op = match &op.kind {
            ExprKind::Lambda { params, body } if params.len() == 2 => {
                let mut probe = scope.clone();
                probe.local_tys.remove(&params[0]);
                if let Some(Ty::Set(elem)) = self.guess_expr_ty(set, scope) {
                    probe.local_tys.insert(params[1].clone(), *elem);
                } else {
                    probe.local_tys.remove(&params[1]);
                }
                self.guess_expr_ty(body, &probe)
            }
            ExprKind::Ident(name) => {
                let eff = self.env.cfg_overrides.get(name).unwrap_or(name);
                self.env.ops.get(eff).map(|sig| sig.ret.clone())
            }
            _ => None,
        };
        from_op.or_else(|| empty_tuple_base.then(|| Ty::Seq(Box::new(Ty::Int))))
    }

    // Folds!MapThenFoldSet applies the supplied chooser at every step
    // and reduces on the right. Mapping to a set first would erase equal
    // values, and substituting an arbitrary CHOOSE could change the order.
    fn emit_integer_map_fold(&mut self, args: &[Expr], scope: &Scope) -> Option<String> {
        let [op, base, map, pick, domain] = args else {
            return None;
        };
        let ExprKind::Lambda { params, body } = &op.kind else {
            return None;
        };
        let [a, b] = params.as_slice() else {
            return None;
        };
        let ExprKind::Infix(bin, left, right) = &body.kind else {
            return None;
        };
        // Only strict binary reductions can demand both operands here.
        if !matches!(&left.kind, ExprKind::Ident(n) if n == a)
            || !matches!(&right.kind, ExprKind::Ident(n) if n == b)
        {
            return None;
        }
        let symbol = match bin {
            InfixOp::Add => "+",
            InfixOp::Sub => "-",
            InfixOp::Mul => "*",
            _ => return None,
        };
        let Ty::Set(t) = self.guess_expr_ty(domain, scope)? else {
            return None;
        };
        let elem = t.render();
        let mut lambda = |expr: &Expr, input: Ty, output: &Ty| -> Option<String> {
            let ExprKind::Lambda { params, body } = &expr.kind else {
                return None;
            };
            let [p] = params.as_slice() else {
                return None;
            };
            let mut inner = scope.clone();
            let local = fresh_local_name(p, scope);
            inner.locals.insert(p.clone(), local.clone());
            inner.local_tys.insert(p.clone(), input.clone());
            let value = self.emit_expr(body, &inner, Some(output));
            Some(format!("fn({local}: {}) {{ {value} }}", input.render()))
        };
        let mapper = lambda(map, (*t).clone(), &Ty::Int)?;
        let chooser = lambda(pick, Ty::Set(t.clone()), &t)?;
        let initial = self.emit_expr(base, scope, Some(&Ty::Int));
        let set = self.emit_set_value(domain, scope);
        let mut name = format!("_map_fold_{}", self.extra_helpers.len());
        while self.op_names.values().any(|n| n == &name) {
            name.push('_');
        }
        let code = format!(
            "fn {name}(s: Set<{elem}>, base: Int, project: fn({elem}) -> Int, pick: fn(Set<{elem}>) -> {elem}) -> Int {{\n\
            if s.is_empty() {{ base }} else {{\n\
                let x = pick(s);\n\
                if x in s {{ project(x) {symbol} {name}(s - {{x}}, base, project, pick) }} \
                else {{ choose _invalid in {{0}} {{ false }} }}\n\
            }}\n}}"
        );
        self.extra_helpers.push((name.clone(), code));
        Some(format!("{name}({set}, {initial}, {mapper}, {chooser})"))
    }

    fn emit_fold(
        &mut self,
        op: &Expr,
        base: &Expr,
        set: &Expr,
        scope: &Scope,
        expected: Option<&Ty>,
        ordered: bool,
    ) -> String {
        let direction = if ordered { FoldDirection::Left } else { FoldDirection::Set };
        self.emit_directional_fold(op, base, set, scope, expected, direction)
    }

    // `FoldLeft(op, base, seq)` calls `op(acc, elem)` from the first element on;
    // `FoldRight(op, seq, base)` calls `op(elem, acc)` from the last one on.
    // `FoldSet`/`ApaFoldSet` fold a set with `op(acc, elem)` in any order.
    fn emit_directional_fold(
        &mut self,
        op: &Expr,
        base: &Expr,
        set: &Expr,
        scope: &Scope,
        expected: Option<&Ty>,
        direction: FoldDirection,
    ) -> String {
        let right = direction == FoldDirection::Right;
        let ordered = direction != FoldDirection::Set;
        let acc_ty = self.guess_fold_acc_ty(op, base, set, scope, expected).unwrap_or(Ty::Int);
        let (elem_ty, range_function) = if ordered {
            match self.sequence_type(set, scope).or_else(|| self.guess_expr_ty(set, scope)) {
                Some(Ty::Seq(elem)) => (*elem, false),
                Some(Ty::Tuple(items)) if !items.is_empty() => (items[0].clone(), false),
                _ => match self.range_function_element(set, scope) {
                    // `[i \in 2..n |-> f(i)]` is a function on a range of keys, so
                    // reading it in key order is a sequence of length n - 1.
                    Some(elem) => (elem, true),
                    None => {
                        return self.unresolved_expr("ordered fold requires a sequence".into());
                    }
                },
            }
        } else {
            match self.guess_expr_ty(set, scope) {
                Some(Ty::Set(elem)) => (*elem, false),
                _ => (Ty::Int, false),
            }
        };
        let mut needs_state = false;
        // Captured outer locals: (param_name, outer_spock_expr, param_ty)
        let mut captures: Vec<(String, String, Ty)> = Vec::new();
        let step = match &op.kind {
            ExprKind::Lambda { params, body } if params.len() == 2 => {
                let mut refs = HashSet::new();
                free_idents(body, &mut refs);
                refs.remove(&params[0]);
                refs.remove(&params[1]);
                let mut sorted_refs: Vec<String> = refs.into_iter().collect();
                sorted_refs.sort();
                let mut cap_tla_names: Vec<(String, String, Ty)> = Vec::new();
                for name in &sorted_refs {
                    if let Some(outer_sp) =
                        scope.locals.get(name).or_else(|| scope.temporal_vars.get(name))
                    {
                        let cap_ty = scope
                            .local_tys
                            .get(name)
                            .cloned()
                            .or_else(|| self.env.vars.get(name).cloned())
                            .unwrap_or(Ty::Int);
                        let pname = format!("_cap_{}", cap_tla_names.len());
                        cap_tla_names.push((name.clone(), pname.clone(), cap_ty.clone()));
                        captures.push((pname, outer_sp.clone(), cap_ty));
                    } else if scope.in_state_method {
                        let eff = self.env.cfg_overrides.get(name).unwrap_or(name);
                        if self.var_set.contains(name.as_str())
                            || self.split_vars.contains_key(name.as_str())
                            || self.env.ops.get(eff).is_some_and(|sig| sig.uses_state)
                        {
                            needs_state = true;
                        }
                    }
                }
                let (acc_param, elem_param) =
                    if right { (&params[1], &params[0]) } else { (&params[0], &params[1]) };
                let mut inner = Scope::new(needs_state);
                inner.locals.insert(acc_param.clone(), "_acc".into());
                inner.local_tys.insert(acc_param.clone(), acc_ty.clone());
                inner.locals.insert(elem_param.clone(), "_elem".into());
                inner.local_tys.insert(elem_param.clone(), elem_ty.clone());
                for (tla_name, pname, cap_ty) in cap_tla_names {
                    inner.locals.insert(tla_name.clone(), pname);
                    inner.local_tys.insert(tla_name, cap_ty);
                }
                self.emit_expr(body, &inner, Some(&acc_ty))
            }
            ExprKind::Ident(name) => {
                let eff = self.env.cfg_overrides.get(name).unwrap_or(name);
                let sp = self.op_names.get(eff).cloned().unwrap_or_else(|| to_snake(eff));
                let args = if right { "_elem, _acc" } else { "_acc, _elem" };
                if scope.in_state_method && self.env.ops.get(eff).is_some_and(|sig| sig.uses_state)
                {
                    needs_state = true;
                    format!("self.{sp}({args})")
                } else {
                    format!("{sp}({args})")
                }
            }
            _ => {
                return self
                    .unresolved_expr("fold operator must be a lambda or an operator name".into());
            }
        };
        let base_s = self.emit_expr(base, scope, Some(&acc_ty));
        let (source, kind, build) = match direction {
            FoldDirection::Set => (self.emit_set_value(set, scope), "Set", "set"),
            FoldDirection::Left => (
                if range_function {
                    self.emit_range_function_sequence(set, &elem_ty, scope)
                } else {
                    self.emit_expr(set, scope, Some(&Ty::Seq(Box::new(elem_ty.clone()))))
                },
                "Seq",
                "left",
            ),
            FoldDirection::Right => (
                if range_function {
                    self.emit_range_function_sequence(set, &elem_ty, scope)
                } else {
                    self.emit_expr(set, scope, Some(&Ty::Seq(Box::new(elem_ty.clone()))))
                },
                "Seq",
                "right",
            ),
        };
        let hname =
            format!("_fold_{build}_{}", self.extra_helpers.len() + self.state_extra_helpers.len());
        let acc = acc_ty.render();
        let elem = elem_ty.render();
        let mut param_list = Vec::new();
        if needs_state {
            param_list.push("self".to_string());
        }
        for (pname, _, pty) in &captures {
            param_list.push(format!("{pname}: {}", pty.render()));
        }
        param_list.push(format!("_s: {kind}<{elem}>"));
        if ordered {
            param_list.push("_i: Int".to_owned());
        }
        param_list.push(format!("_acc: {acc}"));
        let mut rec_args: Vec<String> = captures.iter().map(|(p, _, _)| p.clone()).collect();
        let (done, pick) = if ordered {
            rec_args.push("_s".into());
            rec_args.push(if right { "_i - 1".into() } else { "_i + 1".into() });
            if right { ("_i < 0", "_s[_i]") } else { ("_i >= _s.len()", "_s[_i]") }
        } else {
            rec_args.push("_s - {_elem}".to_string());
            ("_s.is_empty()", "choose _x in _s { true }")
        };
        rec_args.push(step);
        let mut call_args: Vec<String> =
            captures.iter().map(|(_, outer, _)| outer.clone()).collect();
        call_args.push(source.clone());
        if ordered {
            call_args.push(if right {
                format!("{}.len() - 1", wrap_recv(&source, set))
            } else {
                "0".into()
            });
        }
        call_args.push(base_s);
        let (indent, rec_prefix, call_prefix) =
            if needs_state { ("    ", "self.", "self.") } else { ("", "", "") };
        let code = format!(
            "{indent}fn {hname}({}) -> {acc} {{\n{indent}    if {done} {{ _acc }} else {{\n{indent}        let _elem = {pick};\n{indent}        {rec_prefix}{hname}({})\n{indent}    }}\n{indent}}}",
            param_list.join(", "),
            rec_args.join(", "),
        );
        if needs_state {
            self.state_extra_helpers.push((hname.clone(), code));
        } else {
            self.extra_helpers.push((hname.clone(), code));
        }
        format!("{call_prefix}{hname}({})", call_args.join(", "))
    }

    // A constant `KeyEntries = {"k1","k2"}` is typed `Set<EnumVal>` after
    // string-set merging, while a tuple override still says `Set<KeyEntries>`.
    fn missing_const_element_aliases(&self) -> Vec<(String, String)> {
        let mut referenced = HashSet::new();
        for ci in self.env.consts.values() {
            collect_type_names(&ci.ty, &mut referenced);
        }
        for ty in self.env.vars.values() {
            collect_type_names(ty, &mut referenced);
        }
        for sig in self.env.ops.values() {
            collect_type_names(&sig.ret, &mut referenced);
            for (_, ty) in &sig.params {
                collect_type_names(ty, &mut referenced);
            }
        }
        for sd in self.env.structs.values() {
            for (_, ty) in &sd.fields {
                collect_type_names(ty, &mut referenced);
            }
        }
        let mut declared = HashSet::new();
        declared.extend(self.env.aliases.keys().cloned());
        declared.extend(self.env.enums.keys().cloned());
        declared.extend(self.env.structs.keys().cloned());
        declared.extend(self.env.sums.keys().cloned());
        declared.extend(self.env.tagged_enums.keys().cloned());
        declared.extend(self.env.atom_types.values().map(|at| at.spock_name.clone()));
        let mut out = Vec::new();
        for name in referenced {
            if declared.contains(&name) {
                continue;
            }
            let Some(target) = self.const_element_type_named(&name) else { continue };
            if declared.contains(&target) {
                out.push((name, target));
            }
        }
        out.sort();
        out
    }

    fn const_element_type_named(&self, name: &str) -> Option<String> {
        let ci = self.env.consts.values().find(|ci| {
            ci.tla_name == name || to_pascal(&ci.tla_name) == name || ci.spock_name == name
        })?;
        let Ty::Set(elem) = &ci.ty else { return None };
        match elem.as_ref() {
            Ty::Enum(n) | Ty::Alias(n) | Ty::Atom(n) | Ty::Sum(n) | Ty::TaggedEnum(n) => {
                Some(n.clone())
            }
            _ => None,
        }
    }

    // `I!B(Next)` where `B(d) == ENABLED d` is an action only because the
    // argument is. Inline those wrappers so ENABLED sees the action.
    fn inline_enabled_wrappers(&self, expr: &Expr, depth: usize) -> Expr {
        if depth > 12 {
            return expr.clone();
        }
        let expr = match &expr.kind {
            ExprKind::Apply { callee, args } => {
                if let ExprKind::Ident(name) = &callee.kind
                    && let Some(def) = self.defs.get(name.as_str())
                    && !def.is_recursive
                    && def.params.len() == args.len()
                    && def.params.iter().all(|p| p.arity == 0)
                    && self.hides_enabled(name, &mut HashSet::new())
                {
                    let args: Vec<Expr> = args
                        .iter()
                        .map(|arg| self.inline_enabled_wrappers(arg, depth + 1))
                        .collect();
                    let bindings =
                        def.params.iter().zip(args).map(|(p, arg)| (p.name.clone(), arg)).collect();
                    self.inline_enabled_wrappers(&subst_expr(&def.body, &bindings), depth + 1)
                } else {
                    expr.clone()
                }
            }
            ExprKind::Ident(name)
                if self.defs.get(name.as_str()).is_some_and(|d| {
                    d.params.is_empty()
                        && !d.is_recursive
                        && self.hides_enabled(name, &mut HashSet::new())
                }) =>
            {
                self.inline_enabled_wrappers(&self.defs[name.as_str()].body, depth + 1)
            }
            _ => expr.clone(),
        };
        match &expr.kind {
            ExprKind::Prefix(op, inner) => Expr::new(
                ExprKind::Prefix(*op, Box::new(self.inline_enabled_wrappers(inner, depth))),
                expr.span,
            ),
            ExprKind::Infix(op, lhs, rhs) => Expr::new(
                ExprKind::Infix(
                    op.clone(),
                    Box::new(self.inline_enabled_wrappers(lhs, depth)),
                    Box::new(self.inline_enabled_wrappers(rhs, depth)),
                ),
                expr.span,
            ),
            ExprKind::Apply { callee, args } => Expr::new(
                ExprKind::Apply {
                    callee: Box::new(self.inline_enabled_wrappers(callee, depth)),
                    args: args.iter().map(|arg| self.inline_enabled_wrappers(arg, depth)).collect(),
                },
                expr.span,
            ),
            ExprKind::ConjList(xs) => Expr::new(
                ExprKind::ConjList(
                    xs.iter().map(|x| self.inline_enabled_wrappers(x, depth)).collect(),
                ),
                expr.span,
            ),
            ExprKind::DisjList(xs) => Expr::new(
                ExprKind::DisjList(
                    xs.iter().map(|x| self.inline_enabled_wrappers(x, depth)).collect(),
                ),
                expr.span,
            ),
            _ => expr,
        }
    }

    fn hides_enabled(&self, name: &str, seen: &mut HashSet<String>) -> bool {
        if !seen.insert(name.to_string()) {
            return false;
        }
        let Some(def) = self.defs.get(name) else { return false };
        fn walk(expr: &Expr, emitter: &Emitter<'_>, seen: &mut HashSet<String>) -> bool {
            match &expr.kind {
                ExprKind::Prefix(PrefixOp::Enabled, _) => true,
                ExprKind::Ident(n) => {
                    emitter.defs.contains_key(n.as_str()) && emitter.hides_enabled(n, seen)
                }
                ExprKind::Apply { callee, args } => {
                    walk(callee, emitter, seen) || args.iter().any(|arg| walk(arg, emitter, seen))
                }
                ExprKind::Prefix(_, inner) | ExprKind::Postfix(_, inner) => {
                    walk(inner, emitter, seen)
                }
                ExprKind::Infix(_, lhs, rhs) => {
                    walk(lhs, emitter, seen) || walk(rhs, emitter, seen)
                }
                ExprKind::ConjList(xs) | ExprKind::DisjList(xs) => {
                    xs.iter().any(|x| walk(x, emitter, seen))
                }
                _ => false,
            }
        }
        walk(&def.body, self, seen)
    }

    /// Render a Spock set expression for a TLA+ domain/set expression (converting type names
    /// like `RM` or `Node` into valid Spock set expressions `{ x for x: RM }` / `0..N`).
    fn emit_set_value(&mut self, expr: &Expr, scope: &Scope) -> String {
        if let Some(Ty::Option(inner)) = self.guess_expr_ty(expr, scope)
            && let Ty::Sum(sn) = inner.as_ref()
            && let Some(sd) = self.env.sums.get(sn)
            && let Some((ctor, _)) = sd.variants.iter().find(|(_, vt)| matches!(vt, Ty::Set(_)))
        {
            let fq = self.env.format_ctor(sn, ctor);
            let raw = self.emit_expr(expr, scope, None);
            return format!("(match {raw} {{ Some({fq} {{ val }}) => val, _ => ({{}}) }})");
        }
        match &expr.kind {
            ExprKind::Ident(n) => {
                if let Some(ty) = self.env.set_def_types.get(n) {
                    return self.emit_named_domain(n, ty, scope);
                }
                self.emit_expr(expr, scope, None)
            }
            _ => self.emit_expr(expr, scope, None),
        }
    }

    fn set_expr_for_type(&self, ty: &Ty) -> String {
        match ty {
            Ty::Bool => "{true, false}".into(),
            Ty::Range { lo, hi, inclusive } => {
                if *inclusive {
                    format!("{lo}..={hi}")
                } else {
                    format!("{lo}..{hi}")
                }
            }
            Ty::Alias(a) => {
                if let Some(inner) = self.env.aliases.get(a) {
                    self.set_expr_for_type(inner)
                } else {
                    format!("{{ x for x: {a} }}")
                }
            }
            Ty::Enum(en) => {
                if let Some(ed) = self.env.enums.get(en) {
                    let vs: Vec<String> =
                        ed.variants.iter().map(|(_, v)| self.env.format_ctor(en, v)).collect();
                    format!("{{{}}}", vs.join(", "))
                } else {
                    format!("{{ x for x: {en} }}")
                }
            }
            Ty::Sum(sn) => {
                if let Some(sd) = self.env.sums.get(sn) {
                    let parts: Vec<String> = sd
                        .variants
                        .iter()
                        .map(|(ctor, vt)| {
                            let fq = self.env.format_ctor(sn, ctor);
                            let dom = self.set_expr_for_type(vt);
                            format!("{{{fq} {{ val: _v }} for _v in {dom}}}")
                        })
                        .collect();
                    format!("({})", parts.join(" | "))
                } else {
                    format!("{{ x for x: {sn} }}")
                }
            }
            Ty::Map(k, v) => {
                format!("maps({}, {})", self.set_expr_for_type(k), self.set_expr_for_type(v))
            }
            Ty::Atom(a) => format!("{{ x for x: {a} }}"),
            Ty::Struct(sn) => {
                if let Some(sd) = self.env.structs.get(sn) {
                    let fnames: Vec<String> = sd.fields.iter().map(|(f, _)| to_snake(f)).collect();
                    let binders: Vec<String> = sd
                        .fields
                        .iter()
                        .map(|(f, ft)| {
                            let sf = to_snake(f);
                            if ft.is_finite_type(self.env) && !matches!(ft, Ty::Range { .. }) {
                                format!("{sf}: {}", ft.render())
                            } else {
                                format!("{sf} in {}", self.set_expr_for_type(ft))
                            }
                        })
                        .collect();
                    format!("{{ {sn} {{ {} }} for {} }}", fnames.join(", "), binders.join(", "))
                } else {
                    unwritten_set(sn)
                }
            }
            Ty::TaggedEnum(tn) => {
                if let Some(te) = self.env.tagged_enums.get(tn) {
                    let mut arms = Vec::new();
                    for v in &te.variants {
                        let ctor = self.env.format_ctor(&te.name, &v.ctor_name);
                        if v.fields.is_empty() {
                            arms.push(format!("{{{ctor}}}"));
                        } else {
                            let fnames: Vec<String> =
                                v.fields.iter().map(|(f, _)| to_snake(f)).collect();
                            let binders: Vec<String> = v
                                .fields
                                .iter()
                                .map(|(f, ft)| {
                                    let sf = to_snake(f);
                                    if ft.is_finite_type(self.env)
                                        && !matches!(ft, Ty::Range { .. })
                                    {
                                        format!("{sf}: {}", ft.render())
                                    } else {
                                        format!("{sf} in {}", self.set_expr_for_type(ft))
                                    }
                                })
                                .collect();
                            arms.push(format!(
                                "{{ {ctor} {{ {} }} for {} }}",
                                fnames.join(", "),
                                binders.join(", ")
                            ));
                        }
                    }
                    if arms.is_empty() {
                        unwritten_set(tn)
                    } else if arms.len() == 1 {
                        arms.remove(0)
                    } else {
                        format!("({})", arms.join(" | "))
                    }
                } else {
                    unwritten_set(tn)
                }
            }
            Ty::Set(inner) => {
                let inner_s = self.set_expr_for_type(inner);
                if inner_s.contains("TODO") {
                    unwritten_set(&format!("Set<{}>", inner.render()))
                } else {
                    format!("({inner_s}).subsets()")
                }
            }
            Ty::Nat => self.finite_nat_set().unwrap_or_else(|| unwritten_set("Nat")),
            other => unwritten_set(&other.render()),
        }
    }

    // The parser also tags user-defined names such as Nat as number sets.
    // Only a standard module can justify folding those names as infinite.
    fn builtin_domain(&self, name: &str) -> bool {
        !self.defs.contains_key(name)
            && !self.env.vars.contains_key(name)
            && !self.env.consts.contains_key(name)
            && (name == "STRING"
                || self.module.extends.iter().any(|m| {
                    matches!(name, "Nat" | "Int") && matches!(m.as_str(), "Integers" | "Reals")
                        || (name == "Nat" && m == "Naturals")
                }))
    }

    // TLC can decide a product is empty using one empty factor. Comparing
    // a *nonempty* product to {} can still force an infinite factor.
    fn comparable_to_empty(&self, set: &Expr) -> bool {
        match &set.kind {
            ExprKind::SetLit(_) | ExprKind::BoolSet => true,
            ExprKind::Infix(InfixOp::CartProd | InfixOp::GroupedCartProd, a, b) => {
                self.comparable_to_empty(a) && self.comparable_to_empty(b)
            }
            ExprKind::RecordSet(fields) => fields.iter().all(|(_, v)| self.comparable_to_empty(v)),
            ExprKind::FuncSet { domain, codomain } => {
                self.known_empty_set(domain) == Some(true)
                    || (self.comparable_to_empty(domain) && self.comparable_to_empty(codomain))
            }
            _ => false,
        }
    }

    /// A known answer also means evaluating the domain cannot raise an
    /// error. Never discard a demanded factor such as {1 \div x}.
    fn known_empty_set(&self, set: &Expr) -> Option<bool> {
        match &set.kind {
            ExprKind::SetLit(xs) => {
                // Comparing unlike elements while normalizing a set can fail.
                // A singleton tuple needs no cross-element comparison.
                let scalar = |x: &Expr| {
                    matches!(x.kind, ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::Str(_))
                };
                let Some(first) = xs.first() else {
                    return Some(true);
                };
                let homogeneous = scalar(first)
                    && xs.iter().all(|x| {
                        std::mem::discriminant(&x.kind) == std::mem::discriminant(&first.kind)
                    });
                let tuple = xs.len() == 1
                    && matches!(&first.kind,
                    ExprKind::TupleLit(items) if items.iter().all(scalar));
                (homogeneous || tuple).then_some(false)
            }
            ExprKind::BoolSet => Some(false),
            ExprKind::NatSet | ExprKind::IntSet | ExprKind::StrSet => {
                let name = match set.kind {
                    ExprKind::NatSet => "Nat",
                    ExprKind::IntSet => "Int",
                    _ => "STRING",
                };
                (self.builtin_domain(name) && !self.cfg.constants.iter().any(|c| c.name == name))
                    .then_some(false)
            }
            ExprKind::Infix(InfixOp::CartProd | InfixOp::GroupedCartProd, a, b) => {
                let left = self.known_empty_set(a)?;
                let right = self.known_empty_set(b)?;
                Some(left || right)
            }
            ExprKind::RecordSet(fields) => {
                let mut empty = false;
                for (_, domain) in fields {
                    empty |= self.known_empty_set(domain)?;
                }
                Some(empty)
            }
            ExprKind::FuncSet { domain, codomain } => {
                // The empty function is the unique function on an empty domain.
                let no_keys = self.known_empty_set(domain)?;
                let no_values = self.known_empty_set(codomain)?;
                Some(!no_keys && no_values)
            }
            ExprKind::SetFilter { bound, .. } if self.known_empty_set(&bound.domain)? => Some(true),
            ExprKind::SetMap { bounds, .. } if self.empty_binder(bounds) => Some(true),
            ExprKind::Prefix(PrefixOp::Union, domain) if self.known_empty_set(domain)? => {
                Some(true)
            }
            _ => None,
        }
    }

    fn empty_binder(&self, bounds: &[QuantBound]) -> bool {
        matches!(bounds, [b] if self.known_empty_set(&b.domain) == Some(true))
    }

    // The empty tuple and the function with empty domain are identical.
    // Compare these values and their singleton sets without assigning a
    // fictitious element type or demanding the body of an empty function.
    fn same_empty_value(&self, lhs: &Expr, rhs: &Expr) -> bool {
        let empty_fn = |e: &Expr| match &e.kind {
            ExprKind::TupleLit(xs) => xs.is_empty(),
            ExprKind::FuncLit { bounds, .. } => self.empty_binder(bounds),
            ExprKind::Infix(InfixOp::Concat, a, b) => {
                [a, b].iter().all(|t| matches!(&t.kind, ExprKind::TupleLit(xs) if xs.is_empty()))
            }
            _ => false,
        };
        let singleton_fn = |e: &Expr| match &e.kind {
            ExprKind::SetLit(xs) => matches!(xs.as_slice(), [x] if empty_fn(x)),
            ExprKind::FuncSet { domain, codomain } => {
                self.known_empty_set(domain) == Some(true)
                    && self.known_empty_set(codomain).is_some()
            }
            _ => false,
        };
        let singleton_set = |e: &Expr| match &e.kind {
            ExprKind::SetLit(xs) => {
                matches!(xs.as_slice(), [x] if self.known_empty_set(x) == Some(true))
            }
            ExprKind::Prefix(PrefixOp::Powerset, arg) => self.known_empty_set(arg) == Some(true),
            _ => false,
        };
        (empty_fn(lhs) && empty_fn(rhs))
            || (singleton_fn(lhs) && singleton_fn(rhs))
            || (singleton_set(lhs) && singleton_set(rhs))
    }

    fn seq_domain<'b>(&self, expr: &'b Expr, scope: &Scope) -> Option<&'b Expr> {
        if let ExprKind::Apply { callee, args } = &expr.kind
            && matches!(&callee.kind, ExprKind::Ident(n) if n == "Seq")
            && let [domain] = args.as_slice()
            && self.is_builtin_call("Seq")
            && !scope.locals.contains_key("Seq")
        {
            Some(domain)
        } else {
            None
        }
    }

    // Applying an infinite table to a concrete point only demands
    // that point. Do not substitute a negative Nat or a partial argument.
    fn literal_product_lookup(&self, base: &Expr, args: &[Expr]) -> Option<Expr> {
        let ExprKind::FuncLit { bounds, body } = &base.kind else { return None };
        let [bound] = bounds.as_slice() else { return None };
        let [BoundPat::Ident(name)] = bound.pats.as_slice() else { return None };
        let mut factors = Vec::new();
        flatten_cart_prod(&bound.domain, &mut factors);
        let coords = match args {
            [Expr { kind: ExprKind::TupleLit(items), .. }] => items.as_slice(),
            _ => args,
        };
        if coords.len() < 2 || factors.len() != coords.len() {
            return None;
        }
        for (factor, coord) in factors.iter().zip(coords) {
            if !literal_number(coord) || self.known_empty_set(factor) != Some(false) {
                return None;
            }
            match &factor.kind {
                ExprKind::IntSet => (),
                ExprKind::NatSet if matches!(coord.kind,ExprKind::Int(n) if n>=0) => (),
                _ => return None,
            }
        }
        let point = Expr::new(ExprKind::TupleLit(coords.to_vec()), base.span);
        Some(subst_expr(body, &HashMap::from([(name.clone(), point)])))
    }

    // A product with Int as a factor cannot be enumerated. Retain the
    // product at its use site when each factor is a total integer domain.
    fn integer_product<'b>(&self, expr: &'b Expr, scope: &Scope) -> Option<Vec<&'b Expr>> {
        let ExprKind::Infix(InfixOp::CartProd | InfixOp::GroupedCartProd, a, b) = &expr.kind else {
            return None;
        };
        let mut parts = Vec::new();
        flatten_cart_prod(a, &mut parts);
        flatten_cart_prod(b, &mut parts);
        let integers =
            |e: &Expr| matches!(e.kind, ExprKind::IntSet) && self.known_empty_set(e) == Some(false);
        let total = |p: &&Expr| {
            integers(p)
                || literal_integer_set(p)
                || self.seq_domain(p, scope).is_some_and(integers)
                || matches!(&p.kind, ExprKind::FuncSet { domain, codomain }
                    if literal_integer_set(domain) && literal_integer_set(codomain))
        };
        if !parts.iter().any(|p| integers(p)) || !parts.iter().all(total) {
            return None;
        }
        Some(parts)
    }

    fn emit_infix(
        &mut self,
        op: &InfixOp,
        lhs: &Expr,
        rhs: &Expr,
        scope: &Scope,
        expected: Option<&Ty>,
    ) -> String {
        // A configured string can be tested against a named domain stored
        // as an enum. Compare the original literals, including their case,
        // so an unrecognized value still fails the source assumption.
        if matches!(op, InfixOp::In | InfixOp::NotIn)
            && let ExprKind::Ident(name) = &rhs.kind
            && !scope.locals.contains_key(name)
            && matches!(self.env.set_def_types.get(name), Some(Ty::Enum(_)))
            && let Some(def) = self.defs.get(name.as_str())
            && def.params.is_empty()
            && let ExprKind::SetLit(items) = &def.body.kind
            && items.iter().all(|v| matches!(v.kind, ExprKind::Str(_)))
            && matches!(self.guess_expr_ty(lhs, scope), Some(Ty::Str))
        {
            let value = self.emit_expr(lhs, scope, Some(&Ty::Str));
            let strings = items
                .iter()
                .map(|v| self.emit_expr(v, scope, Some(&Ty::Str)))
                .collect::<Vec<_>>()
                .join(", ");
            let check = format!("(({value}) in {{{strings}}})");
            return if matches!(op, InfixOp::NotIn) { format!("!{check}") } else { check };
        }
        // Intersect a one-based function space with a Cartesian
        // product by testing the tuples, rather than building maps.
        if matches!(op, InfixOp::Cap) {
            for (family, product) in [(lhs, rhs), (rhs, lhs)] {
                if let ExprKind::FuncSet { domain, codomain } = &family.kind
                    && let ExprKind::Infix(InfixOp::Range, lo, _) = &domain.kind
                    && matches!(lo.kind, ExprKind::Int(1))
                    && let Some(n) = crate::membership::literal_range_len(domain)
                    && let ExprKind::Infix(InfixOp::CartProd | InfixOp::GroupedCartProd, a, b) =
                        &product.kind
                    && literal_integer_set(codomain)
                {
                    let mut factors = Vec::new();
                    flatten_cart_prod(a, &mut factors);
                    flatten_cart_prod(b, &mut factors);
                    if n as usize == factors.len() && factors.iter().all(|f| literal_integer_set(f))
                    {
                        let candidate = fresh_local_name("_tuple", scope);
                        let entries = self.emit_set_value(product, scope);
                        let values = self.emit_set_value(codomain, scope);
                        let tests = (0..n)
                            .map(|i| format!("({candidate}.{i} in {values})"))
                            .collect::<Vec<_>>();
                        return format!(
                            "{{ {candidate} for {candidate} in {entries} if {} }}",
                            tests.join(" && ")
                        );
                    }
                }
            }
        }
        // Scalar entries selected by an integer key need not have one
        // common map type. Reuse the fixed tuple layout on either side.
        if matches!(op, InfixOp::Eq | InfixOp::Neq) {
            for (function, tuple, reverse) in [(lhs, rhs, false), (rhs, lhs, true)] {
                if let ExprKind::FuncLit { bounds, body } = &function.kind
                    && matches!(tuple.kind, ExprKind::TupleLit(_))
                    && let Some(ty) = self.domain_operand_ty(tuple, scope)
                    && let Some(fixed) = self.fixed_function(bounds, body, &ty)
                    && let ExprKind::TupleLit(entries) = &fixed.kind
                    && entries.iter().all(|v| {
                        literal_number(v) || matches!(v.kind, ExprKind::Bool(_) | ExprKind::Str(_))
                    })
                {
                    let (a, b) = if reverse { (tuple, &fixed) } else { (&fixed, tuple) };
                    return self.emit_infix(op, a, b, scope, expected);
                }
            }
        }
        // Each literal on both sides is total. Only then can component
        // checks short circuit without hiding construction errors.
        if matches!(op, InfixOp::In | InfixOp::NotIn)
            && let ExprKind::TupleLit(items) = &lhs.kind
            && let Some(factors) = self.integer_product(rhs, scope)
            && items.len() == factors.len()
            && items.iter().all(|item| {
                literal_number(item)
                    || matches!(&item.kind, ExprKind::TupleLit(xs) if xs.iter().all(literal_number))
            })
        {
            let tests = items
                .iter()
                .zip(factors)
                .map(|(item, factor)| {
                    let test = self.emit_infix(&InfixOp::In, item, factor, scope, Some(&Ty::Bool));
                    format!("({test})")
                })
                .collect::<Vec<_>>();
            let neg = if matches!(op, InfixOp::NotIn) { "!" } else { "" };
            return format!("{neg}({})", tests.join(" && "));
        }
        if let Some(comparison) = self.model_comparison(op, lhs, rhs, scope) {
            return comparison;
        }
        // A nonempty tuple has key 1. No record with string keys can
        // share that domain. Demand both values before deciding equality.
        if !self.env.sums.is_empty()
            && matches!(op, InfixOp::Eq | InfixOp::Neq)
            && let (Some(Ty::Tuple(ts)), Some(Ty::Sum(n))) | (Some(Ty::Sum(n)), Some(Ty::Tuple(ts))) =
                (self.guess_expr_ty(lhs, scope), self.guess_expr_ty(rhs, scope))
            && !ts.is_empty()
            && self.env.record_sum(&n).is_some()
        {
            let left = self.emit_expr(lhs, scope, None);
            let right = self.emit_expr(rhs, scope, None);
            let local = fresh_local_name("_compared", scope);
            let result = matches!(op, InfixOp::Neq);
            return format!("({{ let {local} = ({left}, {right}); {result} }})");
        }
        // Seq(S) = Seq(T) iff S = T. A differing element gives a
        // singleton sequence witness. Compare the domains themselves so
        // that errors in either operand are still demanded.
        if matches!(op, InfixOp::Eq | InfixOp::Neq)
            && let Some(left) = self.seq_domain(lhs, scope)
            && let Some(right) = self.seq_domain(rhs, scope)
        {
            return self.emit_infix(op, left, right, scope, expected);
        }
        if matches!(op, InfixOp::In | InfixOp::NotIn)
            && let ExprKind::RecordLit(fields) = &lhs.kind
            && let Some(check) = self.literal_record_membership(fields, rhs, scope)
        {
            return if matches!(op, InfixOp::NotIn) { format!("!({check})") } else { check };
        }
        // Evaluate concrete Seq domains once, after the sequence, even
        // when it has no elements. Keep intervals as a pair of bounds.
        if matches!(op, InfixOp::In | InfixOp::NotIn)
            && let Some(domain) = self.seq_domain(rhs, scope)
            && matches!(domain.kind, ExprKind::SetLit(_) | ExprKind::Infix(InfixOp::Range, _, _))
            && self.known_empty_set(domain).is_none()
            && (matches!(lhs.kind, ExprKind::TupleLit(_))
                || matches!(self.guess_expr_ty(lhs, scope), Some(Ty::Seq(_))))
        {
            let args = fresh_local_name("_seq_args", scope);
            let item = fresh_local_name("_elem", scope);
            let (value, contains) = if let ExprKind::Infix(InfixOp::Range, lo, hi) = &domain.kind {
                let lo = self.emit_expr(lo, scope, Some(&Ty::Int));
                let hi = self.emit_expr(hi, scope, Some(&Ty::Int));
                let bounds = fresh_local_name("_bounds", scope);
                (
                    format!("{{ let {bounds}: (Int, Int) = ({lo}, {hi}); {bounds} }}"),
                    format!("{args}.1.0 <= {item} && {item} <= {args}.1.1"),
                )
            } else {
                (self.emit_set_value(domain, scope), format!("{item} in {args}.1"))
            };
            let check = if matches!(&lhs.kind, ExprKind::TupleLit(items) if items.is_empty()) {
                format!("(({value}, true).1)")
            } else {
                let hint = Ty::Seq(Box::new(Ty::Unknown("elem".into())));
                let seq = self.emit_expr(lhs, scope, Some(&hint));
                format!(
                    "({{ let {args} = ({seq}, {value}); all {item} in {args}.0.elements() {{ {contains} }} }})"
                )
            };
            return if matches!(op, InfixOp::NotIn) { format!("!{check}") } else { check };
        }
        // A tuple literal in Seq(S) has sequence context. Test its elements
        // structurally, without trying to enumerate an infinite S such as Nat.
        if matches!(op, InfixOp::In | InfixOp::NotIn)
            && let ExprKind::TupleLit(items) = &lhs.kind
            && let Some(domain) = self.seq_domain(rhs, scope)
            && (self.known_empty_set(domain).is_some()
                || matches!(&domain.kind, ExprKind::SetFilter { bound, .. } if self.integer_filter(bound)))
        {
            let Some(first) = items.first() else {
                return matches!(op, InfixOp::In).to_string();
            };
            let elem = self.guess_expr_ty(first, scope);
            let seq = Ty::Seq(Box::new(elem.unwrap_or_else(|| Ty::Unknown("elem".into()))));
            let l = self.emit_expr(lhs, scope, Some(&seq));
            let check = self.emit_typed_membership_with_recv(&l, &l, Some(&seq), rhs, scope, 0);
            return if matches!(op, InfixOp::NotIn) { format!("!({check})") } else { check };
        }
        // TLC reports equality across distinct scalar families only if the
        // comparison is evaluated. Limit this to literals and concrete state
        // fields, never a guessed function return or a model value.
        if matches!(op, InfixOp::Eq | InfixOp::Neq) {
            let scalar = |expr: &Expr| match &expr.kind {
                ExprKind::Int(_) => Some(Ty::Int),
                ExprKind::Bool(_) => Some(Ty::Bool),
                ExprKind::Str(_) => Some(Ty::Str),
                ExprKind::Ident(n) if !scope.locals.contains_key(n) => match self.env.vars.get(n) {
                    Some(Ty::Int | Ty::Nat) => Some(Ty::Int),
                    Some(Ty::Bool) => Some(Ty::Bool),
                    Some(Ty::Str) => Some(Ty::Str),
                    _ => None,
                },
                _ => None,
            };
            if let (Some(a), Some(b)) = (scalar(lhs), scalar(rhs))
                && a != b
            {
                return "(choose _incomparable in {false} { false })".to_owned();
            }
        }
        // Spock orders strings, while the imported integer operators only
        // accept numbers. Keep the error under the original demand guard.
        if matches!(op, InfixOp::Lt | InfixOp::Le | InfixOp::Gt | InfixOp::Ge)
            && [lhs, rhs].iter().any(|e| {
                matches!(e.kind, ExprKind::Str(_) | ExprKind::Bool(_))
                    || matches!(self.guess_expr_ty(e, scope), Some(Ty::Str | Ty::Bool))
            })
        {
            let left = self.emit_expr(lhs, scope, None);
            let right = self.emit_expr(rhs, scope, None);
            return format!(
                "{{ let _args = ({left}, {right}); choose _integer_args in {{false}} {{ false }} }}"
            );
        }
        // Resolve empty products and function spaces before constructing
        // their factors. A factor such as Int cannot be enumerated.
        match op {
            InfixOp::Eq | InfixOp::Neq => {
                if let (Some(left), Some(right)) =
                    (self.known_empty_set(lhs), self.known_empty_set(rhs))
                    && (left || right)
                {
                    if (!left && !self.comparable_to_empty(lhs))
                        || (!right && !self.comparable_to_empty(rhs))
                    {
                        return self.unresolved_expr(
                            "TLC cannot compare this symbolic set with {}".into(),
                        );
                    }
                    return ((left == right) == matches!(op, InfixOp::Eq)).to_string();
                }
                // [S -> {}] has a member precisely when S is empty.
                // Compare S itself so a partial domain is still demanded.
                for (space, empty) in [(lhs, rhs), (rhs, lhs)] {
                    if let ExprKind::FuncSet { domain, codomain } = &space.kind
                        && self.known_empty_set(codomain) == Some(true)
                        && matches!(&empty.kind, ExprKind::SetLit(xs) if xs.is_empty())
                    {
                        let opposite =
                            if matches!(op, InfixOp::Eq) { InfixOp::Neq } else { InfixOp::Eq };
                        return self.emit_infix(&opposite, domain, empty, scope, expected);
                    }
                }
                if self.same_empty_value(lhs, rhs) {
                    return matches!(op, InfixOp::Eq).to_string();
                }
            }
            InfixOp::SubsetEq
                if self.known_empty_set(lhs) == Some(true)
                    && self.known_empty_set(rhs).is_some() =>
            {
                return "true".into();
            }
            InfixOp::Cup
                if self.known_empty_set(lhs) == Some(true)
                    && self.known_empty_set(rhs).is_some() =>
            {
                return self.emit_expr(rhs, scope, expected);
            }
            InfixOp::Cup
                if self.known_empty_set(rhs) == Some(true)
                    && self.known_empty_set(lhs).is_some() =>
            {
                return self.emit_expr(lhs, scope, expected);
            }
            _ => {}
        }

        // Optimization: `S = {}` / `s = <<>>` -> `S.is_empty()`, `S # {}` / `s # <<>>` -> `!S.is_empty()`
        // AND `{x \in S : P} # {}` -> `exists x in S { P }`!
        if self.opts.optimize && matches!(op, InfixOp::Eq | InfixOp::Neq) {
            let is_neq = matches!(op, InfixOp::Neq);
            // Compare inclusive integer intervals without allocating either set.
            // Reversed bounds all denote the same empty set. Bind the four
            // endpoints together so even a late partial expression is demanded.
            if let (ExprKind::Infix(InfixOp::Range, a, b), ExprKind::Infix(InfixOp::Range, c, d)) =
                (&lhs.kind, &rhs.kind)
            {
                let [a, b, c, d] = [a, b, c, d].map(|e| self.emit_expr(e, scope, Some(&Ty::Int)));
                let t = fresh_local_name("_bounds", scope);
                let neg = if is_neq { "!" } else { "" };
                return format!(
                    "{neg}({{ let {t}: (Int, Int, Int, Int) = ({a}, {b}, {c}, {d}); \
                     ({t}.0 == {t}.2 && {t}.1 == {t}.3) || ({t}.0 > {t}.1 && {t}.2 > {t}.3) }})"
                );
            }

            let is_empty_lit = |e: &Expr| matches!(&e.kind, ExprKind::SetLit(xs) | ExprKind::TupleLit(xs) if xs.is_empty());
            let empty_side = if is_empty_lit(rhs) {
                Some(lhs)
            } else if is_empty_lit(lhs) {
                Some(rhs)
            } else {
                None
            };
            if let Some(other) = empty_side {
                // A split set is empty exactly when every payload bucket
                // is empty and no payload-free tag is present.
                if let ExprKind::Ident(name) = &other.kind
                    && scope.in_state_method
                    && !scope.locals.contains_key(name)
                    && (matches!(&lhs.kind, ExprKind::SetLit(xs) if xs.is_empty())
                        || matches!(&rhs.kind, ExprKind::SetLit(xs) if xs.is_empty()))
                    && let Some(split) = self.split_vars.get(name)
                {
                    let checks = split
                        .tags
                        .values()
                        .map(|b| {
                            if b.struct_name.is_some() {
                                format!("self.{}.is_empty()", b.field_name)
                            } else {
                                format!("!self.{}", b.field_name)
                            }
                        })
                        .collect::<Vec<_>>();
                    let neg = if is_neq { "!" } else { "" };
                    return format!("{neg}({})", checks.join(" && "));
                }
                // Disjoint atom-type intersection `(AtomA \cap AtomB) = {}` -> statically `true`!
                if let ExprKind::Infix(InfixOp::Cap, a, b) = &other.kind
                    && let (Some(Ty::Set(ta)), Some(Ty::Set(tb))) =
                        (self.guess_expr_ty(a, scope), self.guess_expr_ty(b, scope))
                    && matches!((ta.as_ref(), tb.as_ref()), (Ty::Atom(x), Ty::Atom(y)) if x != y)
                {
                    return if is_neq { "false".into() } else { "true".into() };
                }
                if let ExprKind::SetFilter { bound, filter } = &other.kind {
                    let mut inner = scope.clone();
                    let bs = self.emit_binders_into(std::slice::from_ref(bound), scope, &mut inner);
                    let f = self.emit_expr(filter, &inner, Some(&Ty::Bool));
                    return if is_neq {
                        format!("exists {bs} {{ {f} }}")
                    } else {
                        format!("!exists {bs} {{ {f} }}")
                    };
                }
                if let Some(Ty::Option(inner)) = self.guess_expr_ty(other, scope) {
                    let is_empty_set = matches!(&lhs.kind, ExprKind::SetLit(xs) if xs.is_empty())
                        || matches!(&rhs.kind, ExprKind::SetLit(xs) if xs.is_empty());
                    if is_empty_set
                        && let Ty::Sum(sn) = inner.as_ref()
                        && let Some((ctor, _)) = self.env.sums.get(sn).and_then(|sd| {
                            sd.variants.iter().find(|(_, vt)| matches!(vt, Ty::Set(_)))
                        })
                    {
                        let fq = self.env.format_ctor(sn, ctor);
                        let os = self.emit_expr(other, scope, None);
                        return if is_neq {
                            format!("{os} != Some({fq} {{ val: {{}} }})")
                        } else {
                            format!("{os} == Some({fq} {{ val: {{}} }})")
                        };
                    }
                    let os = self.emit_expr(other, scope, None);
                    if matches!(
                        (is_empty_set, inner.as_ref()),
                        (true, Ty::Set(_)) | (false, Ty::Seq(_) | Ty::Map(..))
                    ) {
                        let empty = if is_empty_lit(rhs) { rhs } else { lhs };
                        let value = self.emit_expr(empty, scope, Some(&Ty::Option(inner)));
                        let cmp = if is_neq { "!=" } else { "==" };
                        return format!("{os} {cmp} {value}");
                    }
                    return if is_neq { format!("{os} != None") } else { format!("{os} == None") };
                }
                let os = self.emit_set_value(other, scope);
                let base_call = format!("{}.is_empty()", wrap_recv(&os, other));
                return if is_neq { format!("!{base_call}") } else { base_call };
            }
        }

        // Idiomatic Spock: `tmPrepared = RM` (set variable == finite Atom/Enum type) ->
        // `all rm: RM { rm in self.tm_prepared }`!
        if matches!(op, InfixOp::Eq)
            && let ExprKind::Ident(tn) = &rhs.kind
            && let Some(ty) = self.env.set_def_types.get(tn)
            && self.can_enumerate_named_type(tn, ty)
            && let Some(Ty::Set(lhs_elem)) = self.guess_expr_ty(lhs, scope)
            // Only when the set cannot hold values outside the named type.
            // A sentinel-collapsed `Set<Option<T>>` (e.g. `{t.node : t \in
            // running}` with an unassigned task) has extras, so the subset
            // idiom would wrongly accept it.
            && !matches!(lhs_elem.as_ref(), Ty::Option(_) | Ty::Unknown(_))
        {
            let ls = self.emit_expr(lhs, scope, None);
            let bv = to_snake(tn);
            return format!("all {bv}: {} {{ {bv} in {ls} }}", ty.render());
        }

        // Tag-set split membership: `[type |-> "2a", bal |-> b, val |-> v] \in msgs`
        if matches!(op, InfixOp::In | InfixOp::NotIn)
            && let ExprKind::Ident(v) = &rhs.kind
            && let Some(sv) = self.split_vars.get(v).cloned()
            && let ExprKind::RecordLit(fields) = &lhs.kind
            && let Some((_, tag_e)) = fields.iter().find(|(k, _)| k == &sv.tag_field)
            && let ExprKind::Str(tag) = &tag_e.kind
            && let Some(bucket) = sv.tags.get(tag)
        {
            let neg = if matches!(op, InfixOp::NotIn) { "!" } else { "" };
            if let Some(sname) = &bucket.struct_name {
                let mut fstrs = Vec::new();
                for (bf, bty) in &bucket.fields {
                    if let Some((_, fval)) = fields.iter().find(|(k, _)| k == bf) {
                        let sp_f = to_snake(bf);
                        let fv = self.emit_expr(fval, scope, Some(bty));
                        fstrs.push(if fv == sp_f { sp_f } else { format!("{sp_f}: {fv}") });
                    }
                }
                return format!(
                    "{neg}({sname} {{ {} }} in self.{})",
                    fstrs.join(", "),
                    bucket.field_name
                );
            } else {
                return format!("{neg}self.{}", bucket.field_name);
            }
        }

        // Optimization: `x \in {"a", "b"}` (small literal set, <= 3 items) -> `x == A || x == B`!
        if self.opts.optimize
            && matches!(op, InfixOp::In | InfixOp::NotIn)
            && let ExprKind::SetLit(items) = &rhs.kind
            && !items.is_empty()
            && items.len() <= 3
            && items.iter().all(|it| {
                matches!(it.kind, ExprKind::Str(_) | ExprKind::Int(_) | ExprKind::Bool(_))
            })
        {
            let lty = self.guess_expr_ty(lhs, scope);
            let ls = self.emit_expr(lhs, scope, lty.as_ref());
            let clauses: Vec<String> = items
                .iter()
                .map(|it| format!("{ls} == {}", self.emit_expr(it, scope, lty.as_ref())))
                .collect();
            let joined = clauses.join(" || ");
            return if matches!(op, InfixOp::NotIn) {
                format!("!({joined})")
            } else if clauses.len() > 1 {
                format!("({joined})")
            } else {
                joined
            };
        }

        // Membership `x \in S` where `x` has type `Ty::Sum(sn)` and `S` has element type matching
        // a variant of `sn` (e.g. `p_state.location \in Floor`, `buf[p] \in MReq`, `buf[p] \in Val`):
        if matches!(op, InfixOp::In | InfixOp::NotIn) {
            // Sentinel membership against non-Option set union (e.g. `ASSUME NIL \notin Vals \cup Ops \cup {MISSING}`):
            // `None` is statically disjoint from every non-Option set!
            if let ExprKind::Ident(sn) = &lhs.kind
                && self.env.sentinels.contains_key(sn)
                && !matches!(
                    self.guess_expr_ty(rhs, scope),
                    Some(Ty::Set(el)) if matches!(el.as_ref(), Ty::Option(_))
                )
            {
                let mut r_ids = HashSet::new();
                free_idents(rhs, &mut r_ids);
                if !r_ids.contains(sn) {
                    return if matches!(op, InfixOp::NotIn) {
                        "true".into()
                    } else {
                        "false".into()
                    };
                }
            }
            let lty = self.guess_expr_ty(lhs, scope);
            let rty = self.guess_expr_ty(rhs, scope);
            let sum_name_opt = match &lty {
                Some(Ty::Sum(sn)) => Some((sn.clone(), false)),
                Some(Ty::Option(inner)) => match inner.as_ref() {
                    Ty::Sum(sn) => Some((sn.clone(), true)),
                    _ => None,
                },
                _ => None,
            };
            if let Some((sn, is_opt)) = sum_name_opt {
                // A set literal's guessed element type can come from its first
                // item alone. For mixed variants retain the complete literal,
                // including evaluation of the other elements.
                if !is_opt
                    && let ExprKind::SetLit(items) = &rhs.kind
                    && let Some(Ty::Set(et)) = &rty
                    && self.env.find_sum_variant(&sn, et).is_some()
                    && items.iter().any(|it| {
                        self.guess_expr_ty(it, scope).is_some_and(|other| {
                            !self.same_value_family(&other, et)
                                && self.env.find_sum_variant(&sn, &other).is_some()
                        })
                    })
                {
                    let l = self.emit_expr(lhs, scope, None);
                    let r = self.emit_expr(rhs, scope, Some(&Ty::Set(Box::new(Ty::Sum(sn)))));
                    return if matches!(op, InfixOp::NotIn) {
                        format!("!({l} in {r})")
                    } else {
                        format!("({l} in {r})")
                    };
                }
                if let Some(Ty::Set(et)) = &rty
                    && !matches!(et.as_ref(), Ty::Sum(_) | Ty::Option(_))
                    && let Some((ctor, _)) = self.env.find_sum_variant(&sn, et)
                {
                    let l = self.emit_expr(lhs, scope, None);
                    if is_opt && l == "None" {
                        return if matches!(op, InfixOp::NotIn) {
                            "true".into()
                        } else {
                            "false".into()
                        };
                    }
                    let r = self.emit_set_value(rhs, scope);
                    let fq = self.env.format_ctor(&sn, &ctor);
                    let check = if is_opt {
                        format!("(match {l} {{ Some({fq} {{ val }}) => val in {r}, _ => false }})")
                    } else {
                        format!("(match {l} {{ {fq} {{ val }} => val in {r}, _ => false }})")
                    };
                    return if matches!(op, InfixOp::NotIn) { format!("!{check}") } else { check };
                }
                if let Some(lt) = &lty
                    && matches!(rhs.kind, ExprKind::Infix(InfixOp::Cup, _, _))
                {
                    if let Some(check) = self.try_emit_structural_membership(lhs, rhs, scope, 0) {
                        return if matches!(op, InfixOp::NotIn) {
                            format!("!({check})")
                        } else {
                            check
                        };
                    }
                    let l = self.emit_expr(lhs, scope, None);
                    let r = self.emit_expr(rhs, scope, Some(&Ty::Set(Box::new(lt.clone()))));
                    return if matches!(op, InfixOp::NotIn) {
                        format!("!({l} in {r})")
                    } else {
                        format!("({l} in {r})")
                    };
                }
            }
            // Disjoint concrete types in membership (`"missing" \notin Vals`, `Nil \notin WRITES`,
            // `AtomA \notin Set<AtomB>`): only fold explicit literal / sentinel / constant
            // membership — never silently fold arbitrary variable/field expressions whose inferred
            // types disagree (e.g. a string sentinel in a record field vs `Set<Users>`), so the
            // Spock typechecker surfaces the mismatch instead of rewriting guards to `false`/`true`.
            if let (Some(lt), Some(Ty::Set(rt))) = (&lty, &rty) {
                let disjoint = matches!(
                    (lt, rt.as_ref()),
                    (Ty::Atom(a), Ty::Atom(b)) if a != b && matches!(&lhs.kind, ExprKind::Ident(_))
                ) || matches!(
                    (lt, rt.as_ref()),
                    (Ty::Str, Ty::Atom(_)) if matches!(&lhs.kind, ExprKind::Str(_))
                ) || matches!(
                    (lt, rt.as_ref()),
                    (Ty::Atom(_), Ty::Str)
                        if matches!(&rhs.kind, ExprKind::SetLit(xs) if !xs.is_empty() && xs.iter().all(|x| matches!(x.kind, ExprKind::Str(_))))
                ) || matches!(
                    (lt, rt.as_ref()),
                    (Ty::Option(_), Ty::Atom(_)) if matches!(&lhs.kind, ExprKind::Ident(n) if self.env.sentinels.contains_key(n))
                );
                if disjoint {
                    return if matches!(op, InfixOp::NotIn) {
                        "true".into()
                    } else {
                        "false".into()
                    };
                }
            }
            // Fast O(n^2) multiset equality for `s \in PermsOf(t)` instead of enumerating all n! perms!
            if let ExprKind::Apply { callee, args } = &rhs.kind
                && args.len() == 1
                && let ExprKind::Ident(pn) = &callee.kind
                && pn == "PermsOf"
                && self.defs.contains_key("Automorphisms")
            {
                let ls = self.emit_expr(lhs, scope, None);
                let rs = self.emit_expr(&args[0], scope, None);
                let check = format!(
                    "({ls}.len() == {rs}.len() && all _pv in ({ls}.elements() | {rs}.elements()) {{ {{ _pi for _pi in 0..{ls}.len() if {ls}[_pi] == _pv }}.len() == {{ _pi for _pi in 0..{rs}.len() if {rs}[_pi] == _pv }}.len() }})"
                );
                return if matches!(op, InfixOp::NotIn) { format!("!{check}") } else { check };
            }
        }

        // Membership still demands the left operand. In particular, a
        // division error or a nonnumeric value cannot turn into TRUE.
        // A model value is not a number or a string. TLC decides
        // `a \in Nat` and `a \in STRING` without enumerating those sets.
        if matches!(op, InfixOp::In | InfixOp::NotIn) && self.atom_excluded_from(lhs, rhs, scope) {
            let value = self.emit_expr(lhs, scope, None);
            let answer = if matches!(op, InfixOp::In) { "false" } else { "true" };
            return format!("{{ let _excluded = {value}; {answer} }}");
        }
        if matches!(op, InfixOp::In | InfixOp::NotIn) && matches!(rhs.kind, ExprKind::IntSet) {
            let value = self.emit_expr(lhs, scope, Some(&Ty::Int));
            let v = fresh_local_name("_int_value", scope);
            let test = format!("{{ let {v} = {value}; {v} >= 0 || {v} < 0 }}");
            return if matches!(op, InfixOp::NotIn) { format!("!({test})") } else { test };
        }
        // A sum tested against Nat (`replicas \in Nat` with
        // `replicas: ReplicasVal = VInt | model value`) must not project the
        // other variants to a demanded Int: they simply are not members.
        if matches!(op, InfixOp::In | InfixOp::NotIn)
            && matches!(&rhs.kind, ExprKind::NatSet)
            && self.builtin_domain("Nat")
            && !self.configured_nat()
            && let Some(Ty::Sum(sn)) = self.guess_expr_ty(lhs, scope)
            && let Some(sd) = self.env.sums.get(&sn).cloned()
        {
            let int_variants: Vec<_> = sd
                .variants
                .iter()
                .filter(|(_, vt)| vt.is_int_like())
                .collect();
            if int_variants.len() == 1 && int_variants.len() < sd.variants.len() {
                let (ctor, _) = int_variants[0];
                let fq = self.env.format_ctor(&sn, ctor);
                let value = self.emit_expr(lhs, scope, None);
                let present = self.nat_membership("_sv");
                let check = format!(
                    "(match {value} {{ {fq} {{ val: _sv }} => {present}, _ => false }})"
                );
                return if matches!(op, InfixOp::NotIn) {
                    format!("!{check}")
                } else {
                    check
                };
            }
        }
        if matches!(op, InfixOp::In | InfixOp::NotIn)
            && self.builtin_domain("Nat")
            && !self.configured_nat()
        {
            let cmp = if matches!(op, InfixOp::In) { ">=" } else { "<" };
            if matches!(rhs.kind, ExprKind::NatSet) {
                let value = self.emit_expr(lhs, scope, Some(&Ty::Int));
                return format!("{value} {cmp} 0");
            }
            if let Some(lower) = self.shifted_nat_bound(rhs, Some(scope)) {
                let value = self.emit_expr(lhs, scope, Some(&Ty::Int));
                return format!("({value}) {cmp} {lower}");
            }
            if let ExprKind::Infix(InfixOp::SetMinus, base, sub) = &rhs.kind
                && matches!(base.kind, ExprKind::NatSet)
            {
                let value = self.emit_expr(lhs, scope, Some(&Ty::Int));
                // Both operands are demanded even for a negative candidate.
                let removed = self.emit_set_value(sub, scope);
                let pair = fresh_local_name("_nat_diff", scope);
                let check = format!(
                    "({{ let {pair} = ({value}, {removed}); {pair}.0 >= 0 && !({pair}.0 in {pair}.1) }})"
                );
                return if matches!(op, InfixOp::NotIn) { format!("!{check}") } else { check };
            }
        }

        // Construct the candidate and every finite factor before checking
        // any component. A false first component cannot hide a bad factor.
        if matches!(op, InfixOp::In | InfixOp::NotIn)
            && matches!(rhs.kind, ExprKind::Infix(InfixOp::CartProd, _, _))
            && !self.configured_nat()
            && self.builtin_domain("Nat")
            && let Some(Ty::Tuple(types)) = self.guess_expr_ty(lhs, scope)
        {
            let mut factors = Vec::new();
            flatten_cart_prod(rhs, &mut factors);
            if types.len() == factors.len()
                && factors.iter().any(|f| matches!(f.kind, ExprKind::NatSet))
            {
                let name = fresh_local_name("_product", scope);
                let candidate = if factors.iter().all(|f| matches!(f.kind, ExprKind::NatSet)) {
                    name.clone()
                } else {
                    format!("{name}.0")
                };
                let mut values = vec![self.emit_expr(lhs, scope, Some(&Ty::Tuple(types)))];
                let mut tests = Vec::new();
                for (i, factor) in factors.iter().enumerate() {
                    let part = format!("{candidate}.{i}");
                    if matches!(factor.kind, ExprKind::NatSet) {
                        tests.push(format!("{part} >= 0"));
                    } else {
                        tests.push(format!("{part} in {name}.{}", values.len()));
                        values.push(self.emit_set_value(factor, scope));
                    }
                }
                let neg = if matches!(op, InfixOp::NotIn) { "!" } else { "" };
                let tuple = if values.len() == 1 {
                    values.remove(0)
                } else {
                    format!("({})", values.join(", "))
                };
                return format!("{neg}({{ let {name} = {tuple}; {} }})", tests.join(" && "));
            }
        }

        // Cartesian product: `A \X B` -> `{ (a, b) for a in A, b in B }`!
        if matches!(op, InfixOp::CartProd | InfixOp::GroupedCartProd) {
            let mut factors = Vec::new();
            flatten_cart_prod(lhs, &mut factors);
            flatten_cart_prod(rhs, &mut factors);
            let tuple_exp: Option<&[Ty]> = match expected {
                Some(Ty::Set(inner)) => match inner.as_ref() {
                    Ty::Tuple(ts) if ts.len() == factors.len() => Some(ts.as_slice()),
                    _ => None,
                },
                _ => None,
            };
            let mut binders = Vec::new();
            let mut vars = Vec::new();
            for (idx, f) in factors.iter().enumerate() {
                let v = format!("c{idx}");
                let ds = self.emit_set_value(f, scope);
                binders.push(format!("{v} in {ds}"));
                let factor_is_opt = matches!(
                    self.guess_expr_ty(f, scope),
                    Some(Ty::Set(inner)) if matches!(inner.as_ref(), Ty::Option(_))
                );
                if let Some(ts) = tuple_exp
                    && matches!(ts.get(idx), Some(Ty::Option(_)))
                    && !factor_is_opt
                {
                    vars.push(format!("Some({v})"));
                } else {
                    vars.push(v);
                }
            }
            if matches!(expected, Some(Ty::Set(el)) if matches!(el.as_ref(), Ty::Seq(_))) {
                return format!("{{ [{}] for {} }}", vars.join(", "), binders.join(", "));
            }
            return format!("{{ ({}) for {} }}", vars.join(", "), binders.join(", "));
        }

        // Range: `0 .. N - 1` -> `0..N`, `0 .. N` -> `0..=N`
        if matches!(op, InfixOp::Range) {
            let l = self.emit_expr(lhs, scope, Some(&Ty::Int));
            if self.opts.optimize
                && let ExprKind::Infix(InfixOp::Sub, base, one) = &rhs.kind
                && matches!(one.kind, ExprKind::Int(1))
            {
                let h = self.emit_expr(base, scope, Some(&Ty::Int));
                return format!("{l}..{h}");
            }
            let r = self.emit_expr(rhs, scope, Some(&Ty::Int));
            return format!("{l}..={r}");
        }

        // Disjoint Atom types compared for equality/inequality (e.g. `cur_ptr == Other` where
        // `cur_ptr: Option<NODE>` and `Other: NODEExtra`) -> statically false / true!
        if matches!(op, InfixOp::Eq | InfixOp::Neq) {
            fn atom_of(t: &Option<Ty>) -> Option<&str> {
                match t {
                    Some(Ty::Atom(a)) => Some(a.as_str()),
                    Some(Ty::Option(inn)) => match inn.as_ref() {
                        Ty::Atom(a) => Some(a.as_str()),
                        _ => None,
                    },
                    _ => None,
                }
            }
            let lt = self.guess_expr_ty(lhs, scope);
            let rt = self.guess_expr_ty(rhs, scope);
            if let (Some(la), Some(ra)) = (atom_of(&lt), atom_of(&rt))
                && la != ra
            {
                // Disjoint payloads can share one sentinel. Its inferred
                // payload type depends on which union was visited first.
                if matches!(lt, Some(Ty::Option(_))) && matches!(rt, Some(Ty::Option(_))) {
                    if self.env.sentinels.len() != 1 {
                        return self.unresolved_expr(
                            "ambiguous sentinel identity across different atom domains".into(),
                        );
                    }
                    let sym = if matches!(op, InfixOp::Neq) { "!=" } else { "==" };
                    for (sentinel, value) in [(lhs, rhs), (rhs, lhs)] {
                        if matches!(&sentinel.kind, ExprKind::Ident(n) if self.env.sentinels.contains_key(n) && !scope.locals.contains_key(n))
                        {
                            let v = self.emit_expr(value, scope, None);
                            return format!("({v}) {sym} None");
                        }
                    }
                    // Demand both operands even when the first is present.
                    let l = self.emit_expr(lhs, scope, lt.as_ref());
                    let r = self.emit_expr(rhs, scope, rt.as_ref());
                    let pair = fresh_local_name("_values", scope);
                    let join = if matches!(op, InfixOp::Neq) { "||" } else { "&&" };
                    return format!(
                        "{{ let {pair} = ({l}, {r}); {pair}.0 {sym} None {join} {pair}.1 {sym} None }}"
                    );
                }
                return if matches!(op, InfixOp::Neq) { "true".into() } else { "false".into() };
            }
        }

        // `A \cap B = {}` when `A` and `B` are distinct Atom types -> statically disjoint (`true`)!
        if matches!(op, InfixOp::Eq)
            && matches!(&rhs.kind, ExprKind::SetLit(xs) if xs.is_empty())
            && let ExprKind::Infix(InfixOp::Cap, a, b) = &lhs.kind
            && let (Some(Ty::Set(ta)), Some(Ty::Set(tb))) =
                (self.guess_expr_ty(a, scope), self.guess_expr_ty(b, scope))
            && matches!((ta.as_ref(), tb.as_ref()), (Ty::Atom(x), Ty::Atom(y)) if x != y)
        {
            return "true".into();
        }

        // Equality / inequality on TaggedEnum tag field: `msg.phase == "down"` ->
        // `match msg { MessagesDown { .. } => true, _ => false }`!
        if matches!(op, InfixOp::Eq | InfixOp::Neq) {
            let mut check_te_tag = |fa: &Expr, val: &Expr| -> Option<String> {
                if let ExprKind::FieldAccess(base, field) = &fa.kind
                    && let ExprKind::Str(tag) = &val.kind
                    && let Some(Ty::TaggedEnum(tn)) = self.guess_expr_ty(base, scope)
                    && let Some(te) = self.env.tagged_enums.get(&tn)
                    && field == &te.tag_field
                {
                    let b_str = group_condition(self.emit_expr(base, scope, None));
                    let mut arms: Vec<String> = te
                        .variants
                        .iter()
                        .filter(|v| &v.tla_tag == tag)
                        .map(|v| {
                            let ctor = self.env.format_ctor(&te.name, &v.ctor_name);
                            if v.fields.is_empty() {
                                format!("{ctor} => true")
                            } else {
                                format!("{ctor} {{ .. }} => true")
                            }
                        })
                        .collect();
                    if !arms.is_empty() {
                        arms.push("_ => false".into());
                        let m = format!("match {b_str} {{ {} }}", arms.join(", "));
                        return Some(if matches!(op, InfixOp::Neq) {
                            format!("!({m})")
                        } else {
                            m
                        });
                    }
                }
                None
            };
            if let Some(s) = check_te_tag(lhs, rhs).or_else(|| check_te_tag(rhs, lhs)) {
                return s;
            }
        }

        // Standalone disjoint model-value constant vs sentinel or unrelated Atom/Option<Atom>
        // (e.g. `Other # NoNode` -> `true`, `cur_ptr' = Other` where `cur_ptr: Option<NODE>` -> `false`)!
        if matches!(op, InfixOp::Neq | InfixOp::Eq) {
            let is_disjoint_mv = |a: &Expr, b: &Expr| -> bool {
                let ExprKind::Ident(ma) = &a.kind else {
                    return false;
                };
                if !self.env.consts.get(ma).is_some_and(|ci| self.is_bare_mv_const(ci)) {
                    return false;
                }
                if matches!(&b.kind, ExprKind::Ident(sb) if self.env.sentinels.contains_key(sb)) {
                    return true;
                }
                match self.guess_expr_ty(b, scope) {
                    Some(Ty::Atom(_)) => true,
                    Some(Ty::Option(inner)) if matches!(inner.as_ref(), Ty::Atom(_)) => true,
                    _ => false,
                }
            };
            if is_disjoint_mv(lhs, rhs) || is_disjoint_mv(rhs, lhs) {
                return if matches!(op, InfixOp::Neq) { "true".into() } else { "false".into() };
            }
        }

        // Disjoint atom-type set intersection `(AtomA \cap AtomB) = {}` -> `true` (distinct atom
        // types are statically disjoint in Spock!).
        if matches!(op, InfixOp::Eq | InfixOp::Neq) {
            let is_disjoint_cap_empty = |cap_e: &Expr, empty_e: &Expr| -> bool {
                matches!(&empty_e.kind, ExprKind::SetLit(xs) if xs.is_empty())
                    && match &cap_e.kind {
                        ExprKind::Infix(InfixOp::Cap, a, b) => matches!(
                            (self.guess_expr_ty(a, scope), self.guess_expr_ty(b, scope)),
                            (Some(Ty::Set(ta)), Some(Ty::Set(tb)))
                                if matches!((ta.as_ref(), tb.as_ref()), (Ty::Atom(x), Ty::Atom(y)) if x != y)
                        ),
                        _ => false,
                    }
            };
            if is_disjoint_cap_empty(lhs, rhs) || is_disjoint_cap_empty(rhs, lhs) {
                return if matches!(op, InfixOp::Eq) { "true".into() } else { "false".into() };
            }
        }

        // Equality / inequality: propagate enum, Str, or Option expected type across `=` / `#`!
        if matches!(op, InfixOp::Eq | InfixOp::Neq) {
            let lty = self.guess_expr_ty(lhs, scope);
            let rty = self.guess_expr_ty(rhs, scope);
            // `Set<Tuple>` == `Set<Tuple>` where some tuple slots differ only by `T` vs `Option<T>`:
            // lift the narrower tuple slots with `Some(_tp.i)`.
            if let (Some(Ty::Set(le)), Some(Ty::Set(re))) = (&lty, &rty)
                && let (Ty::Tuple(lts), Ty::Tuple(rts)) = (le.as_ref(), re.as_ref())
                && lts.len() == rts.len()
                && lts != rts
                && lts.iter().zip(rts).all(|(a, b)| {
                    a == b
                        || (a.is_int_like() && b.is_int_like())
                        || matches!(a, Ty::Option(x) if x.as_ref() == b || (x.is_int_like() && (b.is_int_like() || matches!(b, Ty::Unknown(_)))))
                        || matches!(b, Ty::Option(x) if x.as_ref() == a || (x.is_int_like() && (a.is_int_like() || matches!(a, Ty::Unknown(_)))))
                })
            {
                let lift_side = |s: String, my_ts: &[Ty], other_ts: &[Ty]| -> String {
                    let needs_lift = my_ts
                        .iter()
                        .zip(other_ts)
                        .any(|(m, o)| !matches!(m, Ty::Option(_)) && matches!(o, Ty::Option(_)));
                    if !needs_lift {
                        return s;
                    }
                    let elems: Vec<String> = my_ts
                        .iter()
                        .zip(other_ts)
                        .enumerate()
                        .map(|(i, (m, o))| {
                            if !matches!(m, Ty::Option(_)) && matches!(o, Ty::Option(_)) {
                                format!("Some(_tp.{i})")
                            } else {
                                format!("_tp.{i}")
                            }
                        })
                        .collect();
                    format!("{{ ({}) for _tp in ({s}) }}", elems.join(", "))
                };
                let ls = lift_side(self.emit_expr(lhs, scope, None), lts, rts);
                let rs = lift_side(self.emit_expr(rhs, scope, None), rts, lts);
                let sym = if matches!(op, InfixOp::Eq) { "==" } else { "!=" };
                return format!("{ls} {sym} {rs}");
            }
            let unified = match (&lty, &rty) {
                (Some(Ty::Struct(_)), Some(Ty::Map(k, _)))
                    if matches!(**k, Ty::Str | Ty::Enum(_)) =>
                {
                    rty.clone()
                }
                _ if matches!(rhs.kind, ExprKind::TupleLit(_))
                    && one_based_function(lhs).is_some() =>
                {
                    self.sequence_type(lhs, scope)
                }
                _ if matches!(lhs.kind, ExprKind::TupleLit(_))
                    && one_based_function(rhs).is_some() =>
                {
                    self.sequence_type(rhs, scope)
                }
                // Tuples are functions on 1..n. Render their one-based
                // keys explicitly when comparing to a map, including an
                // unordered or sparse domain. Never infer keys from length.
                (_, Some(Ty::Map(k, _)))
                    if k.is_int_like() && matches!(lhs.kind, ExprKind::TupleLit(_)) =>
                {
                    rty.clone()
                }
                (None, _)
                    if matches!(lhs.kind, ExprKind::FuncLit { .. })
                        && matches!(&rhs.kind, ExprKind::TupleLit(items) if !items.is_empty()) =>
                {
                    Some(Ty::Map(Box::new(Ty::Int), Box::new(Ty::Unknown("value".into()))))
                }
                (_, None)
                    if matches!(rhs.kind, ExprKind::FuncLit { .. })
                        && matches!(&lhs.kind, ExprKind::TupleLit(items) if !items.is_empty()) =>
                {
                    Some(Ty::Map(Box::new(Ty::Int), Box::new(Ty::Unknown("value".into()))))
                }
                (Some(Ty::Tuple(_)), Some(Ty::Seq(_)))
                    if matches!(lhs.kind, ExprKind::TupleLit(_)) =>
                {
                    rty.clone()
                }
                (Some(Ty::Option(_)), _) => lty.clone(),
                (_, Some(Ty::Option(_))) => rty.clone(),
                (Some(Ty::Str), _) if matches!(rhs.kind, ExprKind::Str(_)) => Some(Ty::Str),
                (_, Some(Ty::Str)) if matches!(lhs.kind, ExprKind::Str(_)) => Some(Ty::Str),
                // Only a one-based function has the domain of a sequence.
                // A sparse map of integers cannot be reindexed by its length.
                (_, Some(Ty::Seq(_)))
                    if one_based_function(match &lhs.kind {
                        ExprKind::Postfix(PostfixOp::Prime, inner) => inner,
                        _ => lhs,
                    })
                    .is_some() =>
                {
                    rty.clone()
                }
                (Some(Ty::Enum(_)), _) => lty.clone(),
                (_, Some(Ty::Enum(_))) => rty.clone(),
                (Some(t), _) => Some(t.clone()),
                (_, Some(t)) => Some(t.clone()),
                _ => None,
            };
            let ls = self.emit_equality_operand(lhs, scope, unified.as_ref());
            let rs = self.emit_equality_operand(rhs, scope, unified.as_ref());
            let needs_eq_p = |e: &Expr| {
                is_comparison_expr(e)
                    || matches!(
                        &e.kind,
                        ExprKind::If { .. }
                            | ExprKind::Case { .. }
                            | ExprKind::Quant { .. }
                            | ExprKind::Infix(
                                InfixOp::And | InfixOp::Or | InfixOp::Implies | InfixOp::Iff,
                                _,
                                _
                            )
                    )
            };
            let ls = if needs_eq_p(lhs) { format!("({ls})") } else { ls };
            let rs = if needs_eq_p(rhs) { format!("({rs})") } else { rs };
            let sym = if matches!(op, InfixOp::Eq) { "==" } else { "!=" };
            return format!("{ls} {sym} {rs}");
        }

        // Subset tests demand the set even when all members are integers.
        if matches!(op, InfixOp::SubsetEq) {
            if matches!(rhs.kind, ExprKind::IntSet) {
                let l = self.emit_set_value(lhs, scope);
                return format!("all _x in {l} {{ _x >= 0 || _x < 0 }}");
            }
            if matches!(rhs.kind, ExprKind::NatSet) && !self.configured_nat() {
                let l = self.emit_set_value(lhs, scope);
                return format!("all _x in {l} {{ _x >= 0 }}");
            }
        }

        // `S \cup {None}` / `{None} \cup S` -> `({Some(_v) for _v in S} | {None})`!
        if matches!(op, InfixOp::Cup) {
            let is_sentinel_set = |e: &Expr| -> bool {
                matches!(&e.kind, ExprKind::SetLit(xs) if xs.len() == 1 && matches!(&xs[0].kind, ExprKind::Ident(n) if self.env.sentinels.contains_key(n)))
            };
            let inner_set_exp: Option<Ty> = match expected {
                Some(Ty::Set(inner)) => match inner.as_ref() {
                    Ty::Option(sum_inner) if matches!(sum_inner.as_ref(), Ty::Sum(_)) => {
                        Some(Ty::Set(sum_inner.clone()))
                    }
                    _ => None,
                },
                _ => None,
            };
            if is_sentinel_set(rhs)
                && !matches!(self.guess_expr_ty(lhs, scope), Some(Ty::Set(inner)) if matches!(inner.as_ref(), Ty::Option(_)))
            {
                let l = if let Some(exp) = &inner_set_exp {
                    self.emit_expr(lhs, scope, Some(exp))
                } else {
                    self.emit_set_value(lhs, scope)
                };
                return format!("({{ Some(_v) for _v in {l} }} | {{None}})");
            }
            if is_sentinel_set(lhs)
                && !matches!(self.guess_expr_ty(rhs, scope), Some(Ty::Set(inner)) if matches!(inner.as_ref(), Ty::Option(_)))
            {
                let r = if let Some(exp) = &inner_set_exp {
                    self.emit_expr(rhs, scope, Some(exp))
                } else {
                    self.emit_set_value(rhs, scope)
                };
                return format!("({{None}} | {{ Some(_v) for _v in {r} }})");
            }
        }

        if matches!(op, InfixOp::Cup) {
            let sum_target: Option<(String, bool)> = match expected {
                Some(Ty::Set(inner)) => match inner.as_ref() {
                    Ty::Sum(sn) => Some((sn.clone(), false)),
                    Ty::Option(opt_in) => match opt_in.as_ref() {
                        Ty::Sum(sn) => Some((sn.clone(), true)),
                        _ => None,
                    },
                    _ => None,
                },
                _ => {
                    let lt = self.guess_expr_ty(lhs, scope);
                    let rt = self.guess_expr_ty(rhs, scope);
                    if let (Some(Ty::Set(le)), Some(Ty::Set(re))) = (lt, rt)
                        && le != re
                        && !(le.is_int_like() && re.is_int_like())
                    {
                        self.env.sums.keys().find_map(|sn| {
                            (self.env.find_sum_variant(sn, &le).is_some()
                                && self.env.find_sum_variant(sn, &re).is_some())
                            .then(|| (sn.clone(), false))
                        })
                    } else {
                        None
                    }
                }
            };
            if let Some((sn, is_opt)) = sum_target {
                let mut wrap_arm = |arm: &Expr| -> String {
                    // String literals used alongside a model-value domain can
                    // be promoted to a separate atom type. Supply the sum
                    // context before emitting each literal so it gets its tag.
                    if let ExprKind::SetLit(items) = &arm.kind
                        && !items.is_empty()
                        && items.iter().all(|item| {
                            matches!(&item.kind, ExprKind::Str(s)
                            if self.env.str_atom_members.get(s).is_some_and(|(atom, _)|
                                self.env.find_sum_variant(&sn, &Ty::Atom(atom.clone())).is_some()))
                        })
                    {
                        let set = Ty::Set(Box::new(Ty::Sum(sn.clone())));
                        let s = self.emit_expr(arm, scope, Some(&set));
                        return if is_opt { format!("{{Some(_v) for _v in {s}}}") } else { s };
                    }
                    let s = self.emit_set_value(arm, scope);
                    if let Some(Ty::Set(et)) = self.guess_expr_ty(arm, scope) {
                        if matches!(et.as_ref(), Ty::Sum(s2) if s2 == &sn) {
                            return if is_opt { format!("{{Some(_v) for _v in {s}}}") } else { s };
                        }
                        if let Some((ctor, _)) = self.env.find_sum_variant(&sn, &et) {
                            let fq = self.env.format_ctor(&sn, &ctor);
                            return if is_opt {
                                format!("{{Some({fq} {{ val: _v }}) for _v in {s}}}")
                            } else {
                                format!("{{{fq} {{ val: _v }} for _v in {s}}}")
                            };
                        }
                    }
                    s
                };
                let l = wrap_arm(lhs);
                let r = wrap_arm(rhs);
                return format!("({l} | {r})");
            }
        }

        // Lift a plain operand exactly once. Difference and intersection
        // preserve the left domain, whereas union can introduce absence.
        if matches!(op, InfixOp::Cup | InfixOp::Cap | InfixOp::SetMinus)
            && let (Some(Ty::Set(lt)), Some(Ty::Set(rt))) =
                (self.guess_expr_ty(lhs, scope), self.guess_expr_ty(rhs, scope))
        {
            let lift_left = matches!(rt.as_ref(), Ty::Option(inner) if inner == &lt);
            let lift_right = matches!(lt.as_ref(), Ty::Option(inner) if inner == &rt);
            if lift_left || lift_right {
                let l = self.emit_set_value(lhs, scope);
                let r = self.emit_set_value(rhs, scope);
                let x = fresh_local_name("_item", scope);
                let want_option =
                    matches!(expected, Some(Ty::Set(e)) if matches!(e.as_ref(), Ty::Option(_)));
                if lift_left && !want_option && !matches!(op, InfixOp::Cup) {
                    let pair = fresh_local_name("_sets", scope);
                    let neg = if matches!(op, InfixOp::SetMinus) { "!" } else { "" };
                    return format!(
                        "{{ let {pair} = ({l}, {r}); {{ {x} for {x} in {pair}.0 if {neg}(Some({x}) in {pair}.1) }} }}"
                    );
                }
                let lift = |s: &str| format!("{{ Some({x}) for {x} in ({s}) }}");
                let sym = match op {
                    InfixOp::Cup => "|",
                    InfixOp::Cap => "&",
                    _ => "-",
                };
                return if lift_left {
                    format!("({} {sym} ({r}))", lift(&l))
                } else {
                    format!("(({l}) {sym} {})", lift(&r))
                };
            }
        }

        // `Set<T> \ Set<Option<T>>` (e.g. `NODE \ exclude` in FlashProtocol): filter `Some(_x) in B`
        // so the result stays `Set<T>` (or `Set<Option<T>>` when `expected` wants `Set<Option<_>>`)!
        if matches!(op, InfixOp::SetMinus)
            && let (Some(Ty::Set(lt)), Some(Ty::Set(rt))) =
                (self.guess_expr_ty(lhs, scope), self.guess_expr_ty(rhs, scope))
            && matches!(rt.as_ref(), Ty::Option(_))
            && !matches!(lt.as_ref(), Ty::Option(_))
        {
            let l = self.emit_set_value(lhs, scope);
            let r = self.emit_set_value(rhs, scope);
            let want_opt =
                matches!(expected, Some(Ty::Set(ee)) if matches!(ee.as_ref(), Ty::Option(_)));
            // A sentinel-collapsed set can hold a sum whose variant is the
            // left domain (SwarmKit's `Slot \ VSlotsOf(sid)` with
            // `VSlotsOf: Set<Option<UnionVal2>>`): test the lifted variant and
            // keep the result in the caller's set type.
            if let Ty::Option(inner) = rt.as_ref()
                && let Ty::Sum(sn) = inner.as_ref()
                && let Some((ctor, _)) = self.env.find_sum_variant(sn, lt.as_ref())
            {
                let fq = self.env.format_ctor(sn, &ctor);
                let lifted = format!("Some({fq} {{ val: _x }})");
                let kept = match expected {
                    Some(Ty::Set(ee)) if matches!(ee.as_ref(), Ty::Sum(_)) => {
                        let target = ee.as_ref();
                        if let Ty::Sum(esn) = target
                            && let Some((ect, _)) = self.env.find_sum_variant(esn, lt.as_ref())
                        {
                            let efq = self.env.format_ctor(esn, &ect);
                            format!("{efq} {{ val: _x }}")
                        } else {
                            "_x".to_string()
                        }
                    }
                    Some(Ty::Set(ee)) if matches!(ee.as_ref(), Ty::Option(_)) => lifted.clone(),
                    _ => "_x".to_string(),
                };
                return format!("{{ {kept} for _x in {l} if !({lifted} in {r}) }}");
            }
            return if want_opt {
                format!("{{ Some(_x) for _x in {l} if !(Some(_x) in {r}) }}")
            } else {
                format!("{{ _x for _x in {l} if !(Some(_x) in {r}) }}")
            };
        }

        // `Set<T> <= Set<Option<T>>` (e.g. `Dir.ShrSet \subseteq {req}` in FlashProtocol):
        // check `all _x in lhs { Some(_x) in rhs }`!
        if matches!(op, InfixOp::SubsetEq)
            && let (Some(Ty::Set(lt)), Some(Ty::Set(rt))) =
                (self.guess_expr_ty(lhs, scope), self.guess_expr_ty(rhs, scope))
            && matches!(rt.as_ref(), Ty::Option(_))
            && !matches!(lt.as_ref(), Ty::Option(_))
        {
            let l = self.emit_set_value(lhs, scope);
            let r = self.emit_set_value(rhs, scope);
            return format!("(all _x in {l} {{ Some(_x) in {r} }})");
        }

        // Set operations need set values if an operand is a type name (e.g. `Node \ {0}`).
        if matches!(op, InfixOp::SubsetEq)
            && let Some(check) = self.try_emit_structural_subset(lhs, rhs, scope, 0)
        {
            return check;
        }
        if matches!(op, InfixOp::Cup | InfixOp::Cap | InfixOp::SetMinus | InfixOp::SubsetEq) {
            let set_exp = if matches!(op, InfixOp::SubsetEq) {
                None
            } else {
                expected
                    .filter(|t| matches!(t, Ty::Set(_)))
                    .cloned()
                    .or_else(|| self.guess_expr_ty(lhs, scope).filter(|t| matches!(t, Ty::Set(_))))
                    .or_else(|| self.guess_expr_ty(rhs, scope).filter(|t| matches!(t, Ty::Set(_))))
            };
            // Propagate the sequence context through conditionals and filtered
            // Cartesian products so all operands use the same representation.
            let mut operand = |e: &Expr| {
                let is_fold_set = matches!(
                    &e.kind,
                    ExprKind::Apply { callee, args }
                        if args.len() == 3
                            && matches!(&callee.kind, ExprKind::Ident(n) if n == "FoldSet")
                            && !self.defs.contains_key("FoldSet")
                );
                if let Some(Ty::Set(el)) = &set_exp
                    && (matches!(e.kind, ExprKind::SetLit(_) | ExprKind::SetMap { .. })
                        || is_fold_set
                        || (matches!(el.as_ref(), Ty::Option(_))
                            && matches!(e.kind, ExprKind::SetFilter { .. }))
                        || matches!(el.as_ref(), Ty::Sum(_) | Ty::Seq(_)))
                {
                    self.emit_expr(e, scope, set_exp.as_ref())
                } else {
                    self.emit_set_value(e, scope)
                }
            };
            let l = operand(lhs);
            let r = operand(rhs);
            let sym = match op {
                InfixOp::Cup => "|",
                InfixOp::Cap => "&",
                InfixOp::SetMinus => "-",
                InfixOp::SubsetEq => "<=",
                _ => unreachable!(),
            };
            let needs_set_parens = |e: &Expr, s: &str| -> bool {
                // A leading parenthesis may cover just the first operand, e.g.
                // (A | B) | C. The whole expression must stay under a difference.
                if s.contains("..") && !s.starts_with('{') {
                    return true;
                }
                matches!(
                    &e.kind,
                    ExprKind::Infix(InfixOp::Cup | InfixOp::Cap | InfixOp::SetMinus, _, _)
                )
            };
            let lp = if needs_set_parens(lhs, &l) { format!("({l})") } else { l };
            let rp = if needs_set_parens(rhs, &r) { format!("({r})") } else { r };
            return format!("{lp} {sym} {rp}");
        }

        if matches!(op, InfixOp::In | InfixOp::NotIn) {
            // Sentinel membership against non-Option set union (e.g. `ASSUME NIL \notin Vals \cup Ops \cup {MISSING}`):
            // `None` is statically disjoint from every non-Option set!
            if let ExprKind::Ident(sn) = &lhs.kind
                && self.env.sentinels.contains_key(sn)
                && !matches!(
                    self.guess_expr_ty(rhs, scope),
                    Some(Ty::Set(el)) if matches!(el.as_ref(), Ty::Option(_))
                )
            {
                let mut r_ids = HashSet::new();
                free_idents(rhs, &mut r_ids);
                if !r_ids.contains(sn) {
                    return if matches!(op, InfixOp::NotIn) {
                        "true".into()
                    } else {
                        "false".into()
                    };
                }
            }
            // Static type membership: `m \in Messages` when `m`'s static Spock type strictly
            // enforces every constraint of `Messages` (never fold widened types!).
            if let ExprKind::Ident(tn) = &rhs.kind
                && let Some(set_el_ty) = self.env.set_def_types.get(tn)
                && matches!(
                    set_el_ty,
                    Ty::TaggedEnum(_) | Ty::Struct(_) | Ty::Enum(_) | Ty::Atom(_) | Ty::Sum(_)
                )
                && self.guess_expr_ty(lhs, scope).as_ref() == Some(set_el_ty)
                && self.set_expr_exact_match_ty(rhs, set_el_ty, None, 0)
            {
                return if matches!(op, InfixOp::NotIn) { "false".into() } else { "true".into() };
            }
            // Disjoint Atom membership (e.g. `any \notin Values \cup {none}` where
            // `any: ValuesExtra` and `Values \cup {none}: Set<Option<Values>>`) -> statically disjoint!
            if let Some(Ty::Atom(la)) = self.guess_expr_ty(lhs, scope)
                && let Some(Ty::Set(rhs_el)) = self.guess_expr_ty(rhs, scope)
            {
                let ra = match rhs_el.as_ref() {
                    Ty::Atom(b) => Some(b.as_str()),
                    Ty::Option(inn) => match inn.as_ref() {
                        Ty::Atom(b) => Some(b.as_str()),
                        _ => None,
                    },
                    _ => None,
                };
                if let Some(rb) = ra
                    && la != rb
                {
                    return if matches!(op, InfixOp::NotIn) {
                        "true".into()
                    } else {
                        "false".into()
                    };
                }
            }
            // `None \notin S` / `Other \notin NODE` when LHS is a sentinel or disjoint bare model value
            // and `S` is a non-Option set -> statically disjoint!
            if let ExprKind::Ident(sn) = &lhs.kind
                && (self.env.sentinels.contains_key(sn)
                    || self.env.consts.get(sn).is_some_and(|ci| self.is_bare_mv_const(ci)))
                && let Some(Ty::Set(inner)) = self.guess_expr_ty(rhs, scope)
                && !matches!(inner.as_ref(), Ty::Option(_))
            {
                return if matches!(op, InfixOp::NotIn) { "true".into() } else { "false".into() };
            }
            // `X \in SUBSET Seq(S)` -> `all _s in X { all _e in _s.elements() { _e in S } }`!
            if let ExprKind::Prefix(PrefixOp::Powerset, inner) = &rhs.kind
                && let ExprKind::Apply { callee, args } = &inner.kind
                && matches!(&callee.kind, ExprKind::Ident(n) if n == "Seq")
                && args.len() == 1
                && self.is_builtin_call("Seq")
            {
                let l = self.emit_expr(lhs, scope, None);
                let s_dom = self.emit_set_value(&args[0], scope);
                let check =
                    format!("all _s in {l} {{ all _e in _s.elements() {{ _e in {s_dom} }} }}");
                return if matches!(op, InfixOp::NotIn) { format!("!({check})") } else { check };
            }
            // `x \in ArrayOfAnyLength(S)` where `ArrayOfAnyLength(T) == [elems : Seq(T)]` ->
            // `all _e in x.elems.elements() { _e in S }`!
            if let ExprKind::Apply { callee, args } = &rhs.kind
                && let ExprKind::Ident(fn_n) = &callee.kind
                && let Some(def) = self.defs.get(fn_n.as_str())
                && def.params.len() == args.len()
                && let ExprKind::RecordSet(fs) = &def.body.kind
                && fs.len() == 1
                && let (fk, Expr { kind: ExprKind::Apply { callee: sc, args: sa }, .. }) = &fs[0]
                && matches!(&sc.kind, ExprKind::Ident(n) if n == "Seq")
                && sa.len() == 1
                && self.is_builtin_call("Seq")
            {
                let mut smap = HashMap::new();
                for (p, a) in def.params.iter().zip(args) {
                    smap.insert(p.name.clone(), a.clone());
                }
                let dom_expr = subst_expr(&sa[0], &smap);
                let l = self.emit_expr(lhs, scope, None);
                let s_dom = self.emit_set_value(&dom_expr, scope);
                let sp_f = to_snake(fk);
                let check = format!(
                    "all _e in {}.{sp_f}.elements() {{ _e in {s_dom} }}",
                    wrap_recv(&l, lhs)
                );
                return if matches!(op, InfixOp::NotIn) { format!("!({check})") } else { check };
            }
            // Typed sequences use recursive structural membership below. Enumerating
            // the element domain fails for Seq(Nat) and records containing Nat.
            if let ExprKind::Apply { callee, args } = &rhs.kind
                && args.len() == 1
                && let ExprKind::Ident(sn) = &callee.kind
                && sn == "Seq"
                && self.is_builtin_call("Seq")
                && !matches!(self.guess_expr_ty(lhs, scope), Some(Ty::Seq(_)))
            {
                let mut l = self.emit_expr(lhs, scope, None);
                if let Some(Ty::Option(inner)) = self.guess_expr_ty(lhs, scope)
                    && matches!(inner.as_ref(), Ty::Seq(_) | Ty::Map(..))
                {
                    l = self.unwrap_option_raw(&l, &inner);
                }
                let l_recv = wrap_recv(&l, lhs);
                let s_dom = self.emit_set_value(&args[0], scope);
                let check = format!("(all _e in {l_recv}.elements() {{ _e in {s_dom} }})");
                return if matches!(op, InfixOp::NotIn) { format!("!{check}") } else { check };
            }
            // Optimization: `x \in ZSeq(S)` (or a 0-arg alias like `Corpus == ZSeq(CharacterSet)`):
            // avoid materializing all `|S|^0 + ... + |S|^k` maps on every invariant check!
            {
                let mut cur_rhs = rhs;
                for _ in 0..4 {
                    if let ExprKind::Ident(n) = &cur_rhs.kind
                        && let Some(def) = self.defs.get(n.as_str())
                        && def.params.is_empty()
                    {
                        cur_rhs = &def.body;
                    } else {
                        break;
                    }
                }
                if let ExprKind::Apply { callee, args } = &cur_rhs.kind
                    && args.len() == 1
                    && let ExprKind::Ident(sn) = &callee.kind
                    && sn == "ZSeq"
                    && let Some(zdef) = self.defs.get("ZSeq")
                    && zdef.params.len() == 1
                    && matches!(zdef.body.kind, ExprKind::Prefix(PrefixOp::Union, _))
                {
                    let l = self.emit_expr(lhs, scope, None);
                    let s_dom = self.emit_set_value(&args[0], scope);
                    let len_check = self.nat_membership("_zs.keys().len()");
                    let check = format!(
                        "{{ let _zs = {l}; _zs.keys() == 0.._zs.keys().len() && {len_check} && all _zk in _zs.keys() {{ _zs[_zk] in {s_dom} }} }}"
                    );
                    return if matches!(op, InfixOp::NotIn) {
                        format!("!({check})")
                    } else {
                        check
                    };
                }
            }
            // `x \in Op` or `x \in { y \in D : P(y) }` where `D` is `SUBSET ...`, `[...]`,
            // `UNION ...`, or a structural set-returning call (e.g. `SortedSeqs` over
            // `Seq(Values)` -> `LimitedSeq(Values)` in `MCBinarySearch`, or `DomainPartitions`
            // in Quicksort): inline as `{ let y = x; y in D && P }`!
            let is_inlinable_filter_dom = |dom: &Expr| -> bool {
                matches!(
                    dom.kind,
                    ExprKind::Prefix(PrefixOp::Powerset | PrefixOp::Union, _)
                        | ExprKind::FuncSet { .. }
                ) || matches!(&dom.kind, ExprKind::Apply { callee, args } if {
                    if let ExprKind::Ident(f) = &callee.kind {
                        if f == "Seq" && args.len() == 1 && self.is_builtin_call(f) {
                            true
                        } else {
                            let eff_f = self.env.cfg_overrides.get(f).map(String::as_str).unwrap_or(f);
                            self.defs.get(eff_f).is_some_and(|d| {
                                !d.is_recursive
                                    && d.params.len() == args.len()
                                    && matches!(
                                        &d.body.kind,
                                        ExprKind::Prefix(PrefixOp::Union, inner)
                                            if matches!(&inner.kind, ExprKind::SetMap { .. })
                                    )
                            })
                        }
                    } else {
                        false
                    }
                })
            };
            let set_filter_rhs: Option<(BoundPat, Expr, Expr)> = match &rhs.kind {
                ExprKind::SetFilter { bound, filter }
                    if bound.pats.len() == 1 && is_inlinable_filter_dom(&bound.domain) =>
                {
                    Some((bound.pats[0].clone(), bound.domain.clone(), (**filter).clone()))
                }
                ExprKind::Ident(op_name) => {
                    if let Some(&d) = self.defs.get(op_name.as_str())
                        && d.params.is_empty()
                        && let ExprKind::SetFilter { bound, filter } = &d.body.kind
                        && bound.pats.len() == 1
                        && is_inlinable_filter_dom(&bound.domain)
                    {
                        Some((bound.pats[0].clone(), bound.domain.clone(), (**filter).clone()))
                    } else {
                        None
                    }
                }
                _ => None,
            };
            if let Some((BoundPat::Ident(bv), dom, filt)) = set_filter_rhs {
                let l_str = self.emit_expr(lhs, scope, None);
                let l_ty = self.guess_expr_ty(lhs, scope);
                let mut inner = scope.clone();
                let sp_bv = fresh_local_name(&bv, &inner);
                inner.locals.insert(bv.clone(), sp_bv.clone());
                if let Some(lt) = l_ty {
                    inner.local_tys.insert(bv.clone(), lt);
                }
                let bv_expr = Expr::new(ExprKind::Ident(bv), lhs.span);
                let dom_check =
                    self.emit_infix(&InfixOp::In, &bv_expr, &dom, &inner, Some(&Ty::Bool));
                let filt_check = self.emit_expr(&filt, &inner, Some(&Ty::Bool));
                let check = format!("({{ let {sp_bv} = {l_str}; {dom_check} && ({filt_check}) }})");
                return if matches!(op, InfixOp::NotIn) { format!("!{check}") } else { check };
            }

            // A map and a homogeneous record can be the same function.
            // Construct the entire set rather than discarding record entries
            // as statically disjoint or short-circuiting their evaluation.
            if let ExprKind::SetLit(items) = &rhs.kind
                && let Some(Ty::Map(key, val)) = self.guess_expr_ty(lhs, scope)
                && matches!(*key, Ty::Str | Ty::Enum(_))
                && items
                    .iter()
                    .any(|item| matches!(self.guess_expr_ty(item, scope), Some(Ty::Struct(_))))
            {
                let value = self.emit_expr(lhs, scope, None);
                let ty = Ty::Set(Box::new(Ty::Map(key, val)));
                let set = self.emit_expr(rhs, scope, Some(&ty));
                let neg = if matches!(op, InfixOp::NotIn) { "!" } else { "" };
                return format!("{neg}(({value}) in {set})");
            }
            // Heterogeneous `SetLit` membership (e.g. `{A, B} \in {{A, B}, C, {D, E}}` in SimpleMath):
            // only trigger when the set literal's own items mix incompatible value families (NEVER
            // for homogeneous integer/range/enum sets like `i \in {0, 1, 2, 3}` where `i: 0..=7`),
            // and filter compatible items by value family rather than raw enum discriminant.
            if let ExprKind::SetLit(items) = &rhs.kind
                && items.len() >= 2
                && let Some(lt) = self.guess_expr_ty(lhs, scope)
            {
                let item_tys: Vec<Option<Ty>> =
                    items.iter().map(|it| self.guess_expr_ty(it, scope)).collect();
                let known_items: Vec<&Ty> = item_tys.iter().flatten().collect();
                let items_mixed = known_items.len() >= 2
                    && known_items
                        .iter()
                        .skip(1)
                        .any(|t| !self.same_value_family(known_items[0], t));
                let lhs_incompatible = !known_items.is_empty()
                    && known_items.iter().any(|t| !self.same_value_family(t, &lt));
                if items_mixed || lhs_incompatible {
                    let l_str = self.emit_expr(lhs, scope, None);
                    let mut disj = Vec::new();
                    for (it, it_ty) in items.iter().zip(&item_tys) {
                        if let Some(t) = it_ty
                            && !self.same_value_family(t, &lt)
                        {
                            continue;
                        }
                        let rs = self.emit_expr(it, scope, Some(&lt));
                        disj.push(format!("{l_str} == {rs}"));
                    }
                    let check = if disj.is_empty() {
                        "false".to_string()
                    } else {
                        format!("({})", disj.join(" || "))
                    };
                    return if matches!(op, InfixOp::NotIn) { format!("!{check}") } else { check };
                }
            }

            // A finite map is bijective exactly when its domain and image
            // are the requested sets and their cardinalities agree. Avoid
            // constructing the entire exponential function space.
            if let ExprKind::Apply { callee, args } = &rhs.kind
                && matches!(&callee.kind, ExprKind::Ident(n) if n == "Bijection" && self.is_builtin_call(n))
                && let [source, target] = args.as_slice()
                && self
                    .guess_expr_ty(lhs, scope)
                    .is_some_and(|ty| matches!(ty, Ty::Map(..)) || ty.indexed_element().is_some())
            {
                let f = self.emit_function_table(lhs, scope);
                let domain = self.emit_set_value(source, scope);
                let image = self.emit_set_value(target, scope);
                let p = fresh_local_name("_bijection", scope);
                let k = fresh_local_name("_bk", scope);
                let neg = if matches!(op, InfixOp::NotIn) { "!" } else { "" };
                return format!(
                    "{neg}({{ let {p} = ({f},{domain},{image}); {p}.0.keys() == {p}.1 && {p}.1.len() == {p}.2.len() && {{ {p}.0[{k}] for {k} in {p}.1 }} == {p}.2 }})"
                );
            }
            // Structural membership decomposition for Powerset (including tag-split vars),
            // nested FuncSets, RecordSets, TaggedEnums, Options, Sums, Seqs, and Int/Nat/Bool/Str.
            if let Some(check) = self.try_emit_structural_membership(lhs, rhs, scope, 0) {
                return if matches!(op, InfixOp::NotIn) { format!("!({check})") } else { check };
            }
            // `X \in SUBSET (SUBSET S)` -> `all _e in X { _e <= S }` (avoids 2^|S| powerset)!
            // `X \in SUBSET S` -> `X <= S`!
            if let ExprKind::Prefix(PrefixOp::Powerset, inner) = &rhs.kind {
                let l = self.emit_expr(lhs, scope, None);
                if let ExprKind::Prefix(PrefixOp::Powerset, inner2) = &inner.kind {
                    let s_dom = self.emit_set_value(inner2, scope);
                    let check = format!("(all _e in {l} {{ _e <= {s_dom} }})");
                    return if matches!(op, InfixOp::NotIn) { format!("!{check}") } else { check };
                }
                let s_dom = self.emit_set_value(inner, scope);
                let s_dom = if let Some(Ty::Set(element)) = self.guess_expr_ty(lhs, scope) {
                    self.wrap_subset(inner, scope, Some(&element), s_dom)
                } else {
                    s_dom
                };
                let check = format!("({l} <= {s_dom})");
                return if matches!(op, InfixOp::NotIn) { format!("!{check}") } else { check };
            }
            // Optimization (and avoids K^(2^V) blowup in YoYo TypeOK!):
            // `f \in [K -> SUBSET V]` -> `(f.keys() == K && all _k in K { f[_k] <= V })`!
            // `f \in [K -> V]` -> `(f.keys() == K && all _k in K { f[_k] in V })`!
            if let ExprKind::FuncSet { domain, codomain } = &rhs.kind
                && !matches!(self.guess_expr_ty(lhs, scope), Some(Ty::Seq(_)))
            {
                let l = self.emit_expr(lhs, scope, None);
                let l_recv = wrap_recv(&l, lhs);
                let k_dom = self.emit_set_value(domain, scope);
                let val_check =
                    if let ExprKind::Prefix(PrefixOp::Powerset, v_inner) = &codomain.kind {
                        let v_dom = self.emit_set_value(v_inner, scope);
                        format!("{l_recv}[_k] <= {v_dom}")
                    } else if let ExprKind::Apply { callee: sc, args: sargs } = &codomain.kind
                        && sargs.len() == 1
                        && matches!(&sc.kind, ExprKind::Ident(sn) if sn == "Seq")
                        && self.is_builtin_call("Seq")
                    {
                        let elem_dom = self.emit_set_value(&sargs[0], scope);
                        format!("all _e in {l_recv}[_k].elements() {{ _e in {elem_dom} }}")
                    } else {
                        let v_exp = match self.guess_expr_ty(lhs, scope) {
                            Some(Ty::Map(_, vt)) => Some(Ty::Set(vt)),
                            _ => None,
                        };
                        let v_dom = if let Some(ref ve) = v_exp {
                            self.emit_expr(codomain, scope, Some(ve))
                        } else {
                            self.emit_set_value(codomain, scope)
                        };
                        format!("{l_recv}[_k] in {v_dom}")
                    };
                let check =
                    format!("({l_recv}.keys() == {k_dom} && all _k in {k_dom} {{ {val_check} }})");
                return if matches!(op, InfixOp::NotIn) { format!("!{check}") } else { check };
            }
            // `x \in Seq(S)` -> `all _e in x.elements() { _e in S }` (or map values if `x` is Map)
            if let ExprKind::Apply { callee, args } = &rhs.kind
                && matches!(&callee.kind, ExprKind::Ident(n) if n == "Seq")
                && args.len() == 1
                && self.is_builtin_call("Seq")
            {
                let mut l = self.emit_expr(lhs, scope, None);
                if let Some(Ty::Option(inner)) = self.guess_expr_ty(lhs, scope)
                    && matches!(inner.as_ref(), Ty::Seq(_) | Ty::Map(..))
                {
                    l = self.unwrap_option_raw(&l, &inner);
                }
                let recv = wrap_recv(&l, lhs);
                let s_dom = self.emit_set_value(&args[0], scope);
                let check = if matches!(self.guess_expr_ty(lhs, scope), Some(Ty::Map(_, _))) {
                    format!("all _k in {recv}.keys() {{ {recv}[_k] in {s_dom} }}")
                } else {
                    format!("all _e in {recv}.elements() {{ _e in {s_dom} }}")
                };
                return if matches!(op, InfixOp::NotIn) { format!("!({check})") } else { check };
            }
            let rty = self.guess_expr_ty(rhs, scope);
            let lty = self.guess_expr_ty(lhs, scope);
            // `opt \in Set<T>` (where `opt: Option<T>` and `rhs: Set<T>`): match cleanly so
            // `None \in S` evaluates to `false` instead of crashing in `choose _opt_v`!
            if let (Some(Ty::Option(lt_in)), Some(Ty::Set(rt_in))) = (&lty, &rty)
                && !matches!(rt_in.as_ref(), Ty::Option(_))
                && !matches!(lt_in.as_ref(), Ty::Sum(_))
            {
                let l = self.emit_expr(lhs, scope, None);
                let r = self.emit_set_value(rhs, scope);
                let check = format!("(match {l} {{ Some(_ov) => _ov in {r}, None => false }})");
                return if matches!(op, InfixOp::NotIn) { format!("!{check}") } else { check };
            }
            // A member of a concrete type tested against a set comprehension
            // over sentinel-collapsed values (`node \in {t.node : t \in running}`
            // with `t.node: Option<Node>`): emit the comprehension at the
            // member's own element type so the absent value is unwrapped.
            if let Some(lt) = &lty
                && !matches!(lt, Ty::Option(_) | Ty::Unknown(_))
                && matches!(rhs.kind, ExprKind::SetMap { .. })
                && !matches!(&rty, Some(Ty::Set(rt)) if rt.as_ref() == lt)
                && match &rty {
                    None => true,
                    Some(Ty::Set(rt)) => matches!(rt.as_ref(), Ty::Option(_) | Ty::Unknown(_)),
                    _ => false,
                }
            {
                let l = self.emit_expr(lhs, scope, Some(lt));
                let r = self.emit_expr(rhs, scope, Some(&Ty::Set(Box::new(lt.clone()))));
                return if matches!(op, InfixOp::NotIn) {
                    format!("!({l} in {r})")
                } else {
                    format!("{l} in {r}")
                };
            }
            let elem_exp = match &rty {
                Some(Ty::Set(e)) => Some(e.as_ref()),
                _ => None,
            };
            // Safe Option<T> unwrap inside tuple membership:
            // `(a, opt_b) in set_of_pairs` where `opt_b: Option<V>` and `set: Set<(A, V)>` ->
            // `match opt_b { Some(v) => (a, v) in set, None => false }` (used in Paxos Inv2/Inv3!).
            if let ExprKind::TupleLit(elems) = &lhs.kind
                && let Some(Ty::Tuple(exp_tys)) = elem_exp
                && elems.len() == exp_tys.len()
            {
                let opt_idx = elems.iter().enumerate().position(|(i, el)| {
                    !matches!(exp_tys[i], Ty::Option(_))
                        && matches!(self.guess_expr_ty(el, scope), Some(Ty::Option(_)))
                });
                if let Some(oi) = opt_idx {
                    let opt_str = self.emit_expr(&elems[oi], scope, None);
                    let mut tuple_parts = Vec::new();
                    for (i, el) in elems.iter().enumerate() {
                        if i == oi {
                            tuple_parts.push("_val".to_string());
                        } else {
                            tuple_parts.push(self.emit_expr(el, scope, Some(&exp_tys[i])));
                        }
                    }
                    let r = self.emit_set_value(rhs, scope);
                    let mem = format!("({}) in {r}", tuple_parts.join(", "));
                    let m = format!("match {opt_str} {{ Some(_val) => {mem}, None => false }}");
                    return if matches!(op, InfixOp::NotIn) { format!("!({m})") } else { m };
                }
            }
            let set_lit_opt_elem = if elem_exp.is_none()
                && let ExprKind::SetLit(items) = &rhs.kind
                && !items.is_empty()
                && let Some(it_ty @ Ty::Option(_)) = self.guess_expr_ty(&items[0], scope)
            {
                Some(it_ty)
            } else {
                None
            };
            let eff_elem_exp = elem_exp.or(set_lit_opt_elem.as_ref());
            let l = self.emit_expr(lhs, scope, eff_elem_exp);
            let lty = self.guess_expr_ty(lhs, scope);
            let r = if eff_elem_exp.is_some() {
                self.emit_set_value(rhs, scope)
            } else if let Some(lt) = lty
                && matches!(
                    rhs.kind,
                    ExprKind::FuncSet { .. }
                        | ExprKind::If { .. }
                        | ExprKind::Case { .. }
                        | ExprKind::SetLit(_)
                )
            {
                self.emit_expr(rhs, scope, Some(&Ty::Set(Box::new(lt))))
            } else {
                self.emit_set_value(rhs, scope)
            };
            return if matches!(op, InfixOp::NotIn) {
                format!("!({l} in {r})")
            } else {
                format!("{l} in {r}")
            };
        }

        if matches!(op, InfixOp::MapTo) {
            let (k_exp, v_exp) = match expected {
                Some(Ty::Map(kt, vt)) => (Some(kt.as_ref()), Some(vt.as_ref())),
                _ => (None, None),
            };
            let l = self.emit_expr(lhs, scope, k_exp);
            let r = self.emit_expr(rhs, scope, v_exp);
            return format!("{{ {l} -> {r} }}");
        }

        if matches!(op, InfixOp::FuncOverride) {
            // TLC's f @@ g takes f's value on the intersection. Bind both
            // operands first, including shadowed entries that can fail.
            let args = fresh_local_name("_override_args", scope);
            let sequence_operand = |e: &Expr| {
                !matches!(&e.kind, ExprKind::TupleLit(xs) if xs.is_empty())
                    && matches!(self.guess_expr_ty(e, scope), Some(Ty::Seq(_) | Ty::Tuple(_)))
            };
            let left_seq = sequence_operand(lhs);
            let right_seq = sequence_operand(rhs);
            if let Some(Ty::Seq(elem)) = expected
                && right_seq
                && let ExprKind::Infix(InfixOp::MapTo, key, value) = &lhs.kind
            {
                let k = self.emit_expr(key, scope, Some(&Ty::Int));
                let v = self.emit_expr(value, scope, Some(elem));
                let r = self.emit_expr(rhs, scope, expected);
                // In a sequence assignment the left binding replaces an
                // existing one-based index, or appends at exactly n + 1.
                return format!(
                    "{{ let {args} = ({k}, {v}, {r}); \
                     if 1 <= {args}.0 && {args}.0 <= {args}.2.len() {{ {args}.2.update({args}.0 - 1, {args}.1) }} \
                     else if {args}.0 == {args}.2.len() + 1 {{ {args}.2.push({args}.1) }} \
                     else {{ choose _nonsequence in {{{args}.2}} {{ false }} }} }}"
                );
            }
            let sequence = matches!(expected, Some(Ty::Seq(_)));
            let l = if !sequence && left_seq {
                self.emit_function_table(lhs, scope)
            } else {
                self.emit_expr(lhs, scope, expected)
            };
            if let ExprKind::Infix(InfixOp::MapTo, k, v) = &rhs.kind {
                let (k_exp, v_exp) = match expected {
                    Some(Ty::Map(kt, vt)) => (Some(kt.as_ref()), Some(vt.as_ref())),
                    _ => (None, None),
                };
                let ks = self.emit_expr(k, scope, k_exp);
                let vs = self.emit_expr(v, scope, v_exp);
                if sequence && left_seq {
                    // Existing indices are left-biased. Only the next
                    // contiguous index extends a sequence. A hole cannot
                    // be represented as a sequence, so fail if demanded.
                    return format!(
                        "{{ let {args} = ({l}, {ks}, {vs}); \
                         if 1 <= {args}.1 && {args}.1 <= {args}.0.len() {{ {args}.0 }} \
                         else if {args}.1 == {args}.0.len() + 1 {{ {args}.0.push({args}.2) }} \
                         else {{ choose _nonsequence in {{{args}.0}} {{ false }} }} }}"
                    );
                }
                return format!(
                    "{{ let {args} = ({l}, {ks}, {vs}); \
                     if {args}.0.contains_key({args}.1) {{ {args}.0 }} \
                     else {{ {args}.0.update({args}.1, {args}.2) }} }}"
                );
            }
            let r = if !sequence && right_seq {
                self.emit_function_table(rhs, scope)
            } else {
                self.emit_expr(rhs, scope, expected)
            };
            let key = fresh_local_name("_k", scope);
            return render_function_override(&l, &r, &args, &key);
        }

        self.emit_plain_infix(op, lhs, rhs, scope, expected)
    }

    fn emit_plain_infix(
        &mut self,
        op: &InfixOp,
        lhs: &Expr,
        rhs: &Expr,
        scope: &Scope,
        expected: Option<&Ty>,
    ) -> String {
        let (l_exp, r_exp) = match op {
            InfixOp::And | InfixOp::Or | InfixOp::Implies | InfixOp::Iff => {
                (Some(Ty::Bool), Some(Ty::Bool))
            }
            InfixOp::Eq | InfixOp::Neq => {
                let lt = self.guess_expr_ty(lhs, scope);
                let rt = self.guess_expr_ty(rhs, scope);
                match (&lt, &rt) {
                    (Some(Ty::Sum(_)), _) => (None, lt),
                    (_, Some(Ty::Sum(_))) => (rt, None),
                    (Some(Ty::Option(inner)), _) if matches!(inner.as_ref(), Ty::Sum(_)) => {
                        (None, lt)
                    }
                    (_, Some(Ty::Option(inner))) if matches!(inner.as_ref(), Ty::Sum(_)) => {
                        (rt, None)
                    }
                    _ => (None, None),
                }
            }
            InfixOp::Lt
            | InfixOp::Le
            | InfixOp::Gt
            | InfixOp::Ge
            | InfixOp::Add
            | InfixOp::Sub
            | InfixOp::Mul
            | InfixOp::Div
            | InfixOp::Mod => (Some(Ty::Int), Some(Ty::Int)),
            _ => (None, None),
        };
        let l = self.emit_bin_operand(lhs, op, true, scope, l_exp.as_ref());
        let r = self.emit_bin_operand(rhs, op, false, scope, r_exp.as_ref());
        let sym = match op {
            InfixOp::And => "&&",
            InfixOp::Or => "||",
            InfixOp::Implies => "==>",
            InfixOp::Iff => "==",
            InfixOp::Lt => "<",
            InfixOp::Le => "<=",
            InfixOp::Gt => ">",
            InfixOp::Ge => ">=",
            InfixOp::Add => "+",
            InfixOp::Sub => "-",
            InfixOp::Mul => "*",
            InfixOp::Div => {
                // TLC rounds down for *either* sign of the divisor. Bind both
                // operands once, then correct truncation on unlike signs only.
                let pair = fresh_local_name("_div_args", scope);
                return format!(
                    "{{ let {pair} = ({l}, {r}); let _quotient = {pair}.0 / {pair}.1; \
                       if ({pair}.0 < 0) != ({pair}.1 < 0) && {pair}.0 % {pair}.1 != 0 \
                       {{ _quotient - 1 }} else {{ _quotient }} }}"
                );
            }
            InfixOp::Mod => {
                // A nonpositive modulus is undefined. An empty choice fails
                // only when demanded, just like the lowering of TLC Assert.
                // Adding a positive modulus to a nonnegative remainder could
                // overflow even when the result fits.
                // For positive literal m with 2m-1 representable, normalizing
                // a truncated remainder this way needs no tuple or error branch.
                if let ExprKind::Int(m) = rhs.kind
                    && (1..=i64::MAX / 2).contains(&m)
                {
                    return format!("((({l}) % {m}) + {m}) % {m}");
                }
                let pair = fresh_local_name("_mod_args", scope);
                return format!(
                    "{{ let {pair} = ({l}, {r}); \
                       if {pair}.1 <= 0 {{ choose _positive_modulus in {{0}} {{ false }} }} \
                       else {{ let _rem = {pair}.0 % {pair}.1; \
                       if _rem < 0 {{ _rem + {pair}.1 }} else {{ _rem }} }} }}"
                );
            }
            InfixOp::Concat => {
                // Propagate `Seq` expectation into both operands so `<<a, b>> \o s` emits `[a, b] ++ s`!
                // A sentinel-collapsed operand may be `Option<Seq<T>>`: its
                // absent case is the empty sequence, so unwrap it first.
                let seq_of = |t: Option<Ty>| -> Option<Ty> {
                    match t {
                        Some(Ty::Seq(_)) => t,
                        Some(Ty::Option(inner)) if matches!(inner.as_ref(), Ty::Seq(_)) => {
                            Some(*inner)
                        }
                        _ => None,
                    }
                };
                let seq_exp = expected
                    .filter(|t| matches!(t, Ty::Seq(_)))
                    .cloned()
                    .or_else(|| seq_of(self.guess_expr_ty(lhs, scope)))
                    .or_else(|| seq_of(self.guess_expr_ty(rhs, scope)))
                    .unwrap_or_else(|| Ty::Seq(Box::new(Ty::Unknown("elem".into()))));
                let operand = |this: &mut Self, e: &Expr| -> String {
                    if let Some(Ty::Option(inner)) = this.guess_expr_ty(e, scope)
                        && matches!(inner.as_ref(), Ty::Seq(_))
                    {
                        let raw = this.emit_expr(e, scope, None);
                        return this.unwrap_option_raw(&raw, &inner);
                    }
                    this.emit_expr(e, scope, Some(&seq_exp))
                };
                let ls = operand(self, lhs);
                let rs = operand(self, rhs);
                if matches!(&lhs.kind, ExprKind::TupleLit(xs) if xs.is_empty())
                    && matches!(&rhs.kind, ExprKind::TupleLit(_))
                {
                    return rs;
                }
                return format!("({ls} ++ {rs})");
            }
            InfixOp::LeadsTo => {
                return self.emit_temporal_expr_in(
                    &Expr::new(
                        ExprKind::Infix(
                            InfixOp::LeadsTo,
                            Box::new(lhs.clone()),
                            Box::new(rhs.clone()),
                        ),
                        lhs.span,
                    ),
                    scope,
                );
            }
            InfixOp::Guarantees => {
                return self.emit_temporal_expr_in(
                    &Expr::new(
                        ExprKind::Infix(
                            InfixOp::Guarantees,
                            Box::new(lhs.clone()),
                            Box::new(rhs.clone()),
                        ),
                        lhs.span,
                    ),
                    scope,
                );
            }
            InfixOp::Pow => {
                self.uses_pow = true;
                return format!("_tla_pow({l}, {r})");
            }
            other => return format!("/* TODO: op {other:?} */ ({l}, {r})"),
        };
        format!("{l} {sym} {r}")
    }

    fn emit_bin_operand(
        &mut self,
        e: &Expr,
        parent_op: &InfixOp,
        _is_lhs: bool,
        scope: &Scope,
        exp: Option<&Ty>,
    ) -> String {
        let s = self.emit_expr(e, scope, exp);
        let needs_parens = match &e.kind {
            ExprKind::Infix(child_op, _, _) => {
                prec(child_op) < prec(parent_op)
                    || matches!(parent_op, InfixOp::Iff)
                    || (prec(child_op) == prec(parent_op)
                        && (matches!(
                            parent_op,
                            InfixOp::Sub
                                | InfixOp::Div
                                | InfixOp::Mod
                                | InfixOp::Mul
                                | InfixOp::Implies
                                | InfixOp::Iff
                        ) && child_op != parent_op
                            || matches!(
                                parent_op,
                                InfixOp::Sub
                                    | InfixOp::Div
                                    | InfixOp::Mod
                                    | InfixOp::Implies
                                    | InfixOp::Iff
                            )))
                    || (matches!(parent_op, InfixOp::Iff | InfixOp::Eq | InfixOp::Neq)
                        && is_comparison_expr(e))
            }
            ExprKind::ConjList(_)
                if prec(&InfixOp::And) < prec(parent_op) || matches!(parent_op, InfixOp::Iff) =>
            {
                true
            }
            ExprKind::DisjList(_)
                if prec(&InfixOp::Or) < prec(parent_op) || matches!(parent_op, InfixOp::Iff) =>
            {
                true
            }
            ExprKind::If { .. } | ExprKind::Case { .. } => true,
            _ => false,
        };
        if needs_parens { format!("({s})") } else { s }
    }

    // Only enumerate a domain when it is represented by an actual finite
    // set. A symbolic set can have the same element type as a concrete one.
    fn concrete_set(&self, set: &Expr, scope: &Scope, depth: usize) -> bool {
        if depth > 32 {
            return false;
        }
        match &set.kind {
            ExprKind::SetLit(_) | ExprKind::BoolSet | ExprKind::Infix(InfixOp::Range, _, _) => true,
            ExprKind::Ident(n)
                if !scope.locals.contains_key(n) && self.defs.contains_key(n.as_str()) =>
            {
                let d = self.defs[n.as_str()];
                d.params.is_empty() && self.concrete_set(&d.body, scope, depth + 1)
            }
            ExprKind::Ident(_) => matches!(self.guess_expr_ty(set, scope), Some(Ty::Set(_))),
            ExprKind::Infix(InfixOp::Cup | InfixOp::Cap | InfixOp::SetMinus, a, b) => {
                self.concrete_set(a, scope, depth + 1) && self.concrete_set(b, scope, depth + 1)
            }
            ExprKind::Prefix(PrefixOp::Domain, inner) => match &inner.kind {
                ExprKind::Ident(n)
                    if scope.locals.contains_key(n) || self.env.vars.contains_key(n) =>
                {
                    matches!(
                        self.domain_operand_ty(inner, scope),
                        Some(Ty::Map(..) | Ty::Seq(_) | Ty::Tuple(_))
                    )
                }
                ExprKind::FuncLit { bounds, .. } => {
                    !bounds.is_empty()
                        && bounds.iter().all(|b| self.concrete_set(&b.domain, scope, depth + 1))
                }
                _ => false,
            },
            ExprKind::SetFilter { bound, .. } => self.concrete_set(&bound.domain, scope, depth + 1),
            ExprKind::SetMap { bounds, .. } => {
                !bounds.is_empty()
                    && bounds.iter().all(|b| self.concrete_set(&b.domain, scope, depth + 1))
            }
            _ => false,
        }
    }

    /// Decide finiteness before materializing TLA+'s symbolic sets. The
    /// one extra question needed for Seq(S) is whether S is empty.
    fn emit_set_test(
        &mut self,
        set: &Expr,
        scope: &Scope,
        test: SetTest,
        depth: usize,
    ) -> Option<String> {
        if depth > 32 {
            return None;
        }
        let answer = |is_finite: &str, empty: &str| match test {
            SetTest::Finite => is_finite.to_owned(),
            SetTest::Empty => empty.to_owned(),
            SetTest::Factor => format!("({is_finite}, {empty})"),
        };
        // A powerset and a set of sequences always contain the empty
        // value. Testing emptiness still demands the underlying set.
        let nonempty = |finite: String| match test {
            SetTest::Empty => format!("(({finite}, false).1)"),
            _ => answer(&finite, "false"),
        };
        match &set.kind {
            ExprKind::Infix(InfixOp::CartProd | InfixOp::GroupedCartProd, _, _)
            | ExprKind::RecordSet(_) => {
                // Record sets have the same finiteness rule as Cartesian
                // products. Demand every domain even if a factor is empty.
                let mut factors = Vec::new();
                match &set.kind {
                    ExprKind::RecordSet(fields) => factors.extend(fields.iter().map(|(_, d)| d)),
                    ExprKind::Infix(_, a, b) => {
                        flatten_cart_prod(a, &mut factors);
                        flatten_cart_prod(b, &mut factors);
                    }
                    _ => unreachable!(),
                }
                if factors.is_empty() {
                    return Some(answer("true", "false"));
                }
                if let [only] = factors.as_slice() {
                    return self.emit_set_test(only, scope, test, depth + 1);
                }
                let parts = fresh_local_name("_factors", scope);
                let mut inputs = Vec::new();
                let mut empty = Vec::new();
                let mut bounded = Vec::new();
                for (i, factor) in factors.iter().enumerate() {
                    inputs.push(self.emit_set_test(factor, scope, SetTest::Factor, depth + 1)?);
                    empty.push(format!("{parts}.{i}.1"));
                    bounded.push(format!("{parts}.{i}.0"));
                }
                let any = empty.join(" || ");
                let all = bounded.join(" && ");
                let result = answer(&format!("({any}) || ({all})"), &any);
                Some(format!("{{ let {parts} = ({}); {result} }}", inputs.join(", ")))
            }
            ExprKind::Infix(InfixOp::Cup, a, b) => {
                // Evaluate both sides before applying the Boolean rules.
                // An infinite left operand cannot hide errors on the right.
                let l = self.emit_set_test(a, scope, test, depth + 1)?;
                let r = self.emit_set_test(b, scope, test, depth + 1)?;
                let inputs = fresh_local_name("_union", scope);
                let result = match test {
                    SetTest::Factor => {
                        format!("({inputs}.0.0 && {inputs}.1.0, {inputs}.0.1 && {inputs}.1.1)")
                    }
                    _ => format!("{inputs}.0 && {inputs}.1"),
                };
                Some(format!("{{ let {inputs} = ({l}, {r}); {result} }}"))
            }
            ExprKind::Infix(op @ (InfixOp::Cap | InfixOp::SetMinus), a, b)
                if matches!(test, SetTest::Finite)
                    && (self.concrete_set(a, scope, depth + 1)
                        || self.concrete_set(b, scope, depth + 1)) =>
            {
                // With one finite operand, intersection is finite and
                // difference is finite exactly when its left side is.
                let l = self.emit_set_test(a, scope, test, depth + 1)?;
                let r = self.emit_set_test(b, scope, test, depth + 1)?;
                let inputs = fresh_local_name("_sets", scope);
                let result = if matches!(op, InfixOp::Cap) {
                    format!("{inputs}.0 || {inputs}.1")
                } else {
                    format!("{inputs}.0")
                };
                Some(format!("{{ let {inputs} = ({l}, {r}); {result} }}"))
            }
            ExprKind::FuncSet { domain, codomain }
                if self.concrete_set(domain, scope, depth + 1) =>
            {
                // For a finite domain there is just the empty function
                // when the domain is empty, even with an infinite codomain.
                let d = self.emit_set_test(domain, scope, SetTest::Factor, depth + 1)?;
                let c = self.emit_set_test(codomain, scope, SetTest::Factor, depth + 1)?;
                let inputs = fresh_local_name("_functions", scope);
                let result = answer(
                    &format!("{inputs}.0.1 || {inputs}.1.0"),
                    &format!("!{inputs}.0.1 && {inputs}.1.1"),
                );
                Some(format!("{{ let {inputs} = ({d}, {c}); {result} }}"))
            }
            ExprKind::Prefix(PrefixOp::Domain, inner)
                if let ExprKind::FuncLit { bounds, .. } = &inner.kind
                    && let [bound] = bounds.as_slice()
                    && matches!(
                        bound.domain.kind,
                        ExprKind::NatSet | ExprKind::IntSet | ExprKind::StrSet
                    )
                    && self.known_empty_set(&bound.domain) == Some(false) =>
            {
                // TLC leaves functions on infinite domains symbolic. For a
                // finite domain, evaluating the function may raise an error.
                Some(answer("false", "false"))
            }
            ExprKind::NatSet | ExprKind::IntSet | ExprKind::StrSet => {
                let name = match set.kind {
                    ExprKind::NatSet => "Nat",
                    ExprKind::IntSet => "Int",
                    _ => "STRING",
                };
                let Some(binding) = self.cfg.constants.iter().find(|c| c.name == name) else {
                    return self.builtin_domain(name).then(|| answer("false", "false"));
                };
                match &binding.kind {
                    crate::cfg::AssignKind::Value(crate::cfg::CfgVal::Set(xs)) => {
                        Some(answer("true", &xs.is_empty().to_string()))
                    }
                    crate::cfg::AssignKind::Override(target) => {
                        let def = *self.defs.get(target.as_str())?;
                        self.emit_set_test(&def.body, scope, test, depth + 1)
                    }
                    _ => None,
                }
            }
            ExprKind::Prefix(PrefixOp::Powerset, inner) => {
                let is_finite = self.emit_set_test(inner, scope, SetTest::Finite, depth + 1)?;
                Some(nonempty(is_finite))
            }
            ExprKind::Ident(name)
                if !scope.locals.contains_key(name) && self.defs.contains_key(name.as_str()) =>
            {
                let def = self.defs[name.as_str()];
                self.emit_set_test(&def.body, scope, test, depth + 1)
            }
            ExprKind::Apply { callee, args }
                if matches!(&callee.kind, ExprKind::Ident(n) if n == "Seq") && args.len() == 1 =>
            {
                // Seq({}) contains only the empty sequence. With any
                // element there is a sequence of every length.
                if self.env.cfg_overrides.contains_key("Seq") || self.defs.contains_key("Seq") {
                    return None;
                }
                let is_finite = self.emit_set_test(&args[0], scope, SetTest::Empty, depth + 1)?;
                Some(nonempty(is_finite))
            }
            ExprKind::If { cond, then_br, else_br } => {
                let condition = self.emit_expr(cond, scope, Some(&Ty::Bool));
                let yes = self.emit_set_test(then_br, scope, test, depth + 1)?;
                let no = self.emit_set_test(else_br, scope, test, depth + 1)?;
                Some(format!("(if {condition} {{ {yes} }} else {{ {no} }})"))
            }
            ExprKind::BoolSet => Some(answer("true", "false")),
            ExprKind::SetLit(xs) if xs.is_empty() => Some(answer("true", "true")),
            // TLC can keep a function unevaluated. IsFiniteSet then raises
            // an error even when the materialized map would have a length.
            ExprKind::Ident(_) if !matches!(self.guess_expr_ty(set, scope), Some(Ty::Set(_))) => {
                None
            }
            // Evaluate the concrete operand even if its result must be
            // finite. For example, {1 \div x} can raise a demanded error.
            _ if self.concrete_set(set, scope, depth) => {
                let value = self.emit_set_value(set, scope);
                Some(match test {
                    SetTest::Finite => format!("(({value}).len() >= 0)"),
                    SetTest::Empty => format!("({value}).is_empty()"),
                    SetTest::Factor => format!("(true, ({value}).is_empty())"),
                })
            }
            _ => None,
        }
    }

    fn empty_bag(&self, expr: &Expr) -> bool {
        matches!(&expr.kind, ExprKind::Ident(n) if n == "EmptyBag" && !self.defs.contains_key(n.as_str()))
    }

    fn emit_bag_binary(
        &mut self,
        op: &str,
        lhs: &Expr,
        rhs: &Expr,
        scope: &Scope,
        expected: Option<&Ty>,
    ) -> String {
        // Bind each operand exactly once. In the absence of a count, a key
        // contributes zero, and subtraction removes nonpositive counts.
        let ty = expected
            .filter(|t| matches!(t, Ty::Map(..)))
            .cloned()
            .or_else(|| self.guess_expr_ty(lhs, scope))
            .or_else(|| self.guess_expr_ty(rhs, scope));
        let mut operand = |e: &Expr| {
            if self.empty_bag(e) {
                let map = ty.as_ref().map(Ty::render).unwrap_or_else(|| "Map<Int, Int>".into());
                format!("{{ let _empty: {map} = {{}}; _empty }}")
            } else {
                self.emit_expr(e, scope, ty.as_ref())
            }
        };
        let left = operand(lhs);
        let right = operand(rhs);
        let a = fresh_local_name("_left_bag", scope);
        let b = fresh_local_name("_right_bag", scope);
        let k = fresh_local_name("_key", scope);
        let n = fresh_local_name("_candidate", scope);
        let count = |bag: &str, key: &str| {
            format!("(if {key} in {bag}.keys() {{ {bag}[{key}] }} else {{ 0 }})")
        };
        let body = match op {
            // TLC validates both inputs to (+) before combining keys.
            // A stored zero differs from an absent key, even if the
            // other argument would bring the result above zero.
            "$bag_sum" => format!(
                "if (all {k} in {a}.keys() {{ {a}[{k}] > 0 }}) && \
                 (all {k} in {b}.keys() {{ {b}[{k}] > 0 }}) {{ \
                 {{{k} -> {} + {} for {k} in {a}.keys() | {b}.keys()}} \
                 }} else {{ choose _invalid_bag in {{{a}}} {{ false }} }}",
                count(&a, &k),
                count(&b, &k)
            ),
            "$bag_difference" => format!(
                "{{{k} -> {a}[{k}] - {} for {k} in {{{n} for {n} in {a}.keys() if {a}[{n}] > {}}}}}",
                count(&b, &k),
                count(&b, &n)
            ),
            _ => format!("all {k} in {a}.keys() {{ {a}[{k}] <= {} }}", count(&b, &k)),
        };
        format!("{{ let {a} = {left}; let {b} = {right}; {body} }}")
    }

    // Fold over keys rather than a set of counts. Distinct elements can
    // have the same multiplicity, and each must contribute to the sum.
    fn bag_sum_helper(&mut self, key: &Ty) -> String {
        let k = key.render();
        let mut name = format!("_sum_counts_{}", self.extra_helpers.len());
        while self.op_names.values().any(|op| op == &name) {
            name.push('_');
        }
        let code = format!(
            "fn {name}(counts: Map<{k}, Int>, keys: Set<{k}>, total: Int) -> Int {{\n\
             if keys.is_empty() {{ total }} else {{\n\
             let key = choose k in keys {{ true }};\n\
             {name}(counts, keys - {{key}}, total + counts[key])\n\
             }}\n}}"
        );
        self.extra_helpers.push((name.clone(), code));
        name
    }

    fn emit_bag_aggregate(&mut self, op: &str, args: &[Expr], scope: &Scope) -> Option<String> {
        let input = args.last()?;
        let ty = match &input.kind {
            ExprKind::Infix(InfixOp::MapTo, key, _) => {
                Ty::Map(Box::new(self.guess_expr_ty(key, scope)?), Box::new(Ty::Int))
            }
            _ => self.guess_expr_ty(input, scope)?,
        };
        let value = self.emit_expr(input, scope, None);
        let b = fresh_local_name("_bags", scope);
        let k = fresh_local_name("_key", scope);
        let d = fresh_local_name("_source", scope);
        let counts = fresh_local_name("_counts", scope);
        Some(match (op, ty) {
            ("SubBag", Ty::Map(item, _)) => {
                // Pick a key once. A zero count means omission, not a stored
                // zero. Every positive count extends each smaller subbag.
                let mut name = format!("_subbags_{}", self.extra_helpers.len());
                while self.op_names.values().any(|op| op == &name) {
                    name.push('_');
                }
                let ty = item.render();
                let code = format!(
                    "fn {name}(bag: Map<{ty}, Int>, keys: Set<{ty}>) -> Set<Map<{ty}, Int>> {{\n\
                     if keys.is_empty() {{ {{ {{ key -> 1 for key in keys }} }} }} else {{\n\
                     let key = choose x in keys {{ true }};\n\
                     let rest = {name}(bag, keys - {{key}});\n\
                     rest | {{ sub.update(key, count) for sub in rest, count in 1..=bag[key] }}\n\
                     }}\n}}"
                );
                self.extra_helpers.push((name.clone(), code));
                format!(
                    "{{ let {b} = {value}; if all {k} in {b}.keys() {{ {b}[{k}] > 0 }} \
                     {{ {name}({b}, {b}.keys()) }} \
                     else {{ choose _invalid in {{{{{b}}}}} {{ false }} }} }}"
                )
            }
            ("BagCardinality", Ty::Map(item, _)) => {
                let sum = self.bag_sum_helper(&item);
                format!(
                    "{{ let {b} = {value}; if all {k} in {b}.keys() {{ {b}[{k}] > 0 }} \
                     {{ {sum}({b}, {b}.keys(), 0) }} \
                     else {{ choose _invalid_bag in {{0}} {{ false }} }} }}"
                )
            }
            ("BagUnion", Ty::Set(bag)) if matches!(*bag, Ty::Map(..)) => {
                let sum = self.bag_sum_helper(&bag);
                let keys = format!("{{{d}.keys() for {d} in {b}}}.flatten()");
                let count = format!("if {k} in {d}.keys() {{ {d}[{k}] }} else {{ 0 }}");
                format!(
                    "{{ let {b} = {value}; {{{k} -> {{ \
                    let {counts} = {{{d} -> {count} for {d} in {b}}}; \
                    {sum}({counts}, {b}, 0) }} for {k} in {keys}}} }}"
                )
            }
            ("BagOfAll", Ty::Map(item, _)) => {
                let mut inner = scope.clone();
                inner.locals.insert("$source".into(), d.clone());
                inner.local_tys.insert("$source".into(), (*item).clone());
                let source = Expr::new(ExprKind::Ident("$source".into()), input.span);
                let mapped = self.emit_apply(&args[0], &[source], &inner, None);
                let image = fresh_local_name("_image", scope);
                let sum = self.bag_sum_helper(&item);
                // Different source keys can map to the same output. Sum
                // their multiplicities before constructing the result.
                let keys = format!("{{{image}[{d}] for {d} in {b}.keys()}}");
                let count = format!("if {image}[{d}] == {k} {{ {b}[{d}] }} else {{ 0 }}");
                format!(
                    "{{ let {b} = {value}; \
                    let {image} = {{{d} -> {mapped} for {d} in {b}.keys()}}; \
                    {{{k} -> {{ let {counts} = {{{d} -> {count} for {d} in {b}.keys()}}; \
                    {sum}({counts}, {b}.keys(), 0) }} for {k} in {keys}}} }}"
                )
            }
            _ => return None,
        })
    }

    fn is_builtin_call(&self, name: &str) -> bool {
        !self.defs.contains_key(name)
            && !self.env.cfg_overrides.contains_key(name)
            && !self.env.consts.contains_key(name)
            && !self.env.vars.contains_key(name)
    }

    fn inline_print_helper(
        &mut self,
        def: &OpDef,
        args: &[Expr],
        scope: &Scope,
        expected: Option<&Ty>,
    ) -> String {
        // Substitution protects actual arguments from inner binders, but
        // a caller local must not capture a module name in the callee.
        let mut free = HashSet::new();
        free_idents(&def.body, &mut free);
        if free
            .iter()
            .any(|n| scope.locals.contains_key(n) && !def.params.iter().any(|p| p.name == *n))
        {
            return self.unresolved_expr(format!("ambiguous binding in {} for Print", def.name));
        }
        // Bound expansion and avoid applying a placeholder to recursive calls.
        if def.is_recursive || scope.print_depth >= 12 || def.params.iter().any(|p| p.arity != 0) {
            return self.unresolved_expr(format!("cannot inline {} for Print", def.name));
        }
        let bindings =
            def.params.iter().zip(args).map(|(p, a)| (p.name.clone(), a.clone())).collect();
        let mut inner = scope.clone();
        inner.print_depth += 1;
        let body = subst_expr(&def.body, &bindings);
        format!("({})", self.emit_expr(&body, &inner, expected))
    }

    // Print discards its text, but the terms it renders are strict. Elide
    // formatting only for a direct print argument or its concatenated parts.
    fn print_argument(&mut self, expr: &Expr, scope: &Scope) -> String {
        if let ExprKind::Infix(InfixOp::Concat, left, right) = &expr.kind {
            let a = self.print_argument(left, scope);
            let b = self.print_argument(right, scope);
            return format!("({a} ++ {b})");
        }
        if let ExprKind::Apply { callee, args } = &expr.kind
            && matches!(&callee.kind, ExprKind::Ident(n) if n == "ToString")
            && args.len() == 1
            && !self.defs.contains_key("ToString")
        {
            let value = self.emit_expr(&args[0], scope, None);
            let pair = fresh_local_name("_shown", scope);
            return format!("{{ let {pair} = ({value}, \"\"); {pair}.1 }}");
        }
        self.emit_expr(expr, scope, None)
    }

    fn decimal_helper(&mut self) -> String {
        let mut name = "_tla_decimal".to_owned();
        while self.op_names.values().any(|op| op == &name) {
            name.push('_');
        }
        if !self.extra_helpers.iter().any(|(n, _)| n == &name) {
            // Negation would overflow at the minimum signed integer.
            let body = r#"fn $name(n: Int) -> String {
    if n < -9223372036854775807 { "-9223372036854775808" }
    else if n < 0 { "-" ++ $name(-n) }
    else {
        let digit = ["0","1","2","3","4","5","6","7","8","9"][n % 10];
        if n < 10 { digit } else { $name(n / 10) ++ digit }
    }
}"#
            .replace("$name", &name);
            self.extra_helpers.push((name.clone(), body));
        }
        name
    }

    /// Relation!IsStrictlyTotallyOrderedUnder builds the relation on S \X S
    /// before testing it. Evaluate the supplied operator once per ordered
    /// pair, even when a bad diagonal will disprove the order.
    fn emit_strict_order(&mut self, op: &Expr, set: &Expr, scope: &Scope) -> String {
        let domain = self.emit_set_value(set, scope);
        let d = fresh_local_name("_ord_domain", scope);
        let r = fresh_local_name("_ord_rel", scope);
        let x = fresh_local_name("_ord_x", scope);
        let y = fresh_local_name("_ord_y", scope);
        let z = fresh_local_name("_ord_z", scope);
        let rel = match &op.kind {
            ExprKind::Unsupported(s) | ExprKind::Ident(s)
                if matches!(s.as_str(), "<" | ">" | "<=" | ">=") && self.is_builtin_call(s) =>
            {
                format!("{x} {s} {y}")
            }
            _ => {
                let mut inner = scope.clone();
                let ty = self.guess_expr_ty(set, scope);
                for (name, var) in [("$ordX", &x), ("$ordY", &y)] {
                    inner.locals.insert(name.into(), var.clone());
                    if let Some(Ty::Set(elem)) = &ty {
                        inner.local_tys.insert(name.into(), (**elem).clone());
                    }
                }
                let args =
                    ["$ordX", "$ordY"].map(|n| Expr::new(ExprKind::Ident(n.into()), set.span));
                self.emit_apply(op, &args, &inner, Some(&Ty::Bool))
            }
        };
        format!(
            "{{ let {d} = {domain}; \
             let {r} = {{ ({x}, {y}) -> {rel} for {x} in {d}, {y} in {d} }}; \
             (all {x} in {d} {{ !{r}[({x}, {x})] }}) && \
             (all {x} in {d}, {y} in {d} {{ {x} == {y} || {r}[({x}, {y})] || {r}[({y}, {x})] }}) && \
             (all {x} in {d}, {y} in {d}, {z} in {d} {{ !{r}[({x},{y})] || !{r}[({y},{z})] || {r}[({x},{z})] }}) }}"
        )
    }

    fn emit_apply(
        &mut self,
        callee: &Expr,
        args: &[Expr],
        scope: &Scope,
        expected: Option<&Ty>,
    ) -> String {
        if let ExprKind::Lambda { params, body } = &callee.kind
            && params.len() == args.len()
        {
            let bindings: HashMap<String, Expr> =
                params.iter().zip(args.iter()).map(|(p, a)| (p.clone(), a.clone())).collect();
            let inlined = subst_expr(body, &bindings);
            return self.emit_expr(&inlined, scope, expected);
        }
        if let ExprKind::Unsupported(op) = &callee.kind
            && args.len() == 2
        {
            match op.as_str() {
                "\\intersect" | "\\cap" => {
                    let a = self.emit_set_value(&args[0], scope);
                    let b = self.emit_set_value(&args[1], scope);
                    return format!("({a} & {b})");
                }
                "\\cup" | "\\union" => {
                    let a = self.emit_set_value(&args[0], scope);
                    let b = self.emit_set_value(&args[1], scope);
                    return format!("({a} | {b})");
                }
                _ => {}
            }
        }
        if let ExprKind::Ident(fname) = &callee.kind {
            // Parameterized `.cfg` operator override (e.g. `Seq <- LimitedSeq`, `Send <- MCSend`)!
            if let Some(target) = self.env.cfg_overrides.get(fname).cloned()
                && (self.defs.get(target.as_str()).is_some_and(|d| !d.params.is_empty())
                    || (crate::parse::collection_owner(&target).is_some()
                        && self.is_builtin_call(&target)))
            {
                let target_callee = Expr::new(ExprKind::Ident(target), callee.span);
                return self.emit_apply(&target_callee, args, scope, expected);
            }
            if !scope.locals.contains_key(fname)
                && self.module.unsupported_recursive_ops.contains(fname)
            {
                return self.unresolved_expr(format!("recursive higher-order operator `{fname}`"));
            }
            // TLA+ substitutes operator arguments on demand. A projection
            // such as a <: b == a must never evaluate b (often {STRING}).
            if args.len() > 1
                && let Some(&def) = self.defs.get(fname.as_str())
                && def.params.len() == args.len()
                && def.params.iter().all(|p| p.arity == 0)
                && let ExprKind::Ident(result) = &def.body.kind
                && let Some(i) = def.params.iter().position(|p| p.name == *result)
            {
                let value = self.emit_expr(&args[i], scope, expected);
                return format!("({value})");
            }
            // Spock functions evaluate their arguments before entering the
            // body. Substitute a Print wrapper at its original demand site
            // so an unselected branch cannot force a failing argument.
            if self.print_wrappers.contains(fname)
                && !scope.locals.contains_key(fname)
                && let Some(&def) = self.defs.get(fname.as_str())
                && def.params.len() == args.len()
                && !is_action_expr(&def.body, self.env)
            {
                return self.inline_print_helper(def, args, scope, expected);
            }
            if let Some(call) = self.init_helper_call(fname, args, scope) {
                return call;
            }
            // Inline structurally-polymorphic pure operators AND state-reading helpers called
            // inside `Init` (e.g. `ChooseFreeNode` -> `IsFree(n)` in btree)!
            if (self.env.polymorphic_ops.contains(fname)
                || (!scope.in_state_method
                    && self.env.ops.get(fname).is_some_and(|s| s.uses_state && !s.is_action)))
                && let Some(&d) = self.defs.get(fname.as_str())
                && d.params.len() == args.len()
            {
                if d.is_recursive {
                    return self.unresolved_expr(format!(
                        "cannot inline recursive operator {fname} in this context"
                    ));
                }
                let bindings: HashMap<String, Expr> = d
                    .params
                    .iter()
                    .zip(args.iter())
                    .map(|(p, a)| (p.name.clone(), a.clone()))
                    .collect();
                let inlined = subst_expr(&d.body, &bindings);
                return format!("({})", self.emit_expr(&inlined, scope, expected));
            }
            let builtin = self.is_builtin_call(fname) && !scope.locals.contains_key(fname);
            match fname.as_str() {
                "IsFiniteSet" if builtin && args.len() == 1 => {
                    if let Some(test) = self.emit_set_test(&args[0], scope, SetTest::Finite, 0) {
                        return test;
                    }
                    return self.unresolved_expr(
                        "cannot establish finiteness for this IsFiniteSet argument".into(),
                    );
                }
                "\\intersect" | "\\cap" if args.len() == 2 => {
                    let a = self.emit_set_value(&args[0], scope);
                    let b = self.emit_set_value(&args[1], scope);
                    return format!("({a} & {b})");
                }
                "\\cup" | "\\union" if args.len() == 2 => {
                    let a = self.emit_set_value(&args[0], scope);
                    let b = self.emit_set_value(&args[1], scope);
                    return format!("({a} | {b})");
                }
                "IsInjective" if args.len() == 1 => {
                    let f = self.emit_expr(&args[0], scope, None);
                    let fr = wrap_recv(&f, &args[0]);
                    if matches!(self.guess_expr_ty(&args[0], scope), Some(Ty::Seq(_))) {
                        return format!("({fr}.elements().len() == {fr}.len())");
                    }
                    let k1 = fresh_local_name("_k1", scope);
                    let k2 = fresh_local_name("_k2", scope);
                    return format!(
                        "(all {k1} in {fr}.keys(), {k2} in {fr}.keys() {{ {k1} != {k2} ==> {fr}[{k1}] != {fr}[{k2}] }})"
                    );
                }
                "Restrict" if builtin && args.len() == 2 => {
                    let f = self.emit_function_table(&args[0], scope);
                    let table = wrap_recv(&f, &args[0]);
                    let domain = self.emit_set_value(&args[1], scope);
                    let key = fresh_local_name("_rk", scope);
                    // Read the requested keys, including any undefined key.
                    return format!("{{ {key} -> {table}[{key}] for {key} in {domain} }}");
                }
                "IsRestriction" if builtin && args.len() == 2 => {
                    let f = self.emit_function_table(&args[0], scope);
                    let g = self.emit_function_table(&args[1], scope);
                    let pair = fresh_local_name("_maps", scope);
                    let k = fresh_local_name("_rk", scope);
                    return format!(
                        "({{ let {pair} = ({f},{g}); {pair}.0.keys() <= {pair}.1.keys() && all {k} in {pair}.0.keys() {{ {pair}.0[{k}] == {pair}.1[{k}] }} }})"
                    );
                }
                "Inverse" if builtin && args.len() == 3 => {
                    // Functions!Inverse(f,S,T) chooses any s in S for a t
                    // outside Range(f), otherwise it chooses a preimage.
                    let f = self.emit_function_table(&args[0], scope);
                    let source = self.emit_set_value(&args[1], scope);
                    let target = self.emit_set_value(&args[2], scope);
                    let table = fresh_local_name("_ifn", scope);
                    let t = fresh_local_name("_it", scope);
                    let x = fresh_local_name("_ix", scope);
                    let k = fresh_local_name("_ik", scope);
                    return format!(
                        "{{ {t} -> {{ let {table} = {f}; choose {x} in {source} {{ ({t} in {{ {table}[{k}] for {k} in {table}.keys() }}) ==> {table}[{x}] == {t} }} }} for {t} in {target} }}"
                    );
                }
                "AntiFunction" if builtin && args.len() == 1 => {
                    let f = self.emit_function_table(&args[0], scope);
                    let af = fresh_local_name("_af", scope);
                    let v = fresh_local_name("_av", scope);
                    let k1 = fresh_local_name("_ak1", scope);
                    let k2 = fresh_local_name("_ak2", scope);
                    return format!(
                        "{{ let {af} = {f}; {{ {v} -> (choose {k1} in {af}.keys() {{ {af}[{k1}] == {v} }}) for {v} in {{ {af}[{k2}] for {k2} in {af}.keys() }} }} }}"
                    );
                }
                "IsStrictlyTotallyOrderedUnder" if builtin && args.len() == 2 => {
                    return self.emit_strict_order(&args[0], &args[1], scope);
                }
                // A fixed placeholder can hide a violation. In particular,
                // two RandomElement calls draw independently. A deterministic
                // choice would force equality between the two draws.
                "RandomElement"
                | "TLCSet"
                | "TLCGet"
                | "JsonSerialize"
                | "PrettyPrint"
                | "IsStrictlyTotallyOrderedUnder"
                    if !self.defs.contains_key(fname.as_str()) =>
                {
                    return self.unresolved_expr(format!("no exact translation for {fname}"));
                }
                // TLCExt's pure definition. The Java override prompts; without a
                // console the CHOOSE is the operator TLC actually defines.
                "PickSuccessor" if args.len() == 1 && !self.defs.contains_key("PickSuccessor") => {
                    let exp = self.emit_expr(&args[0], scope, Some(&Ty::Bool));
                    return format!(
                        "(if {exp} {{ true }} else {{ choose _pick_successor in {{true, false}} {{ true }} }})"
                    );
                }
                "MapThenFoldSet" if builtin && args.len() == 5 => {
                    if let Some(value) = self.emit_integer_map_fold(args, scope) {
                        return value;
                    }
                    return self.unresolved_expr("unsupported MapThenFoldSet operator".into());
                }
                "kSubset" if builtin && args.len() == 2 => {
                    let set = self.emit_set_value(&args[1], scope);
                    let k = self.emit_expr(&args[0], scope, Some(&Ty::Int));
                    let item = fresh_local_name("_subset", scope);
                    return format!(
                        "{{ {item} for {item} in ({set}).subsets() if {item}.len() == ({k}) }}"
                    );
                }
                "Quantify" if builtin && args.len() == 2 => {
                    let set = self.emit_set_value(&args[0], scope);
                    let item = fresh_local_name("_entry", scope);
                    let mut inner = scope.clone();
                    let ExprKind::Lambda { params, body } = &args[1].kind else {
                        return self.unresolved_expr("Quantify requires a unary lambda".into());
                    };
                    let [param] = params.as_slice() else {
                        return self.unresolved_expr("Quantify requires a unary lambda".into());
                    };
                    inner.locals.insert(param.clone(), item.clone());
                    if let Some(Ty::Set(t)) = self.guess_expr_ty(&args[0], scope) {
                        inner.local_tys.insert(param.clone(), *t);
                    }
                    let pred = self.emit_expr(body, &inner, Some(&Ty::Bool));
                    return format!("({{ {item} for {item} in {set} if {pred} }}).len()");
                }
                // Community `FoldSet(Op, v, S)` is `Op(v, elem)` until S is empty.
                // CHOOSE picks the element, as in the TLA+ definition. The parser
                // still drops a recursive higher-order definition before emit;
                // this arm runs when the Apply is kept.
                "FoldSet" if args.len() == 3 && !self.defs.contains_key("FoldSet") => {
                    return self.emit_fold(&args[0], &args[1], &args[2], scope, expected, false);
                }
                // SequencesExt folds a sequence left to right with `op(acc, elem)`
                // and right to left with `op(elem, acc)` (its sequence is second).
                "FoldLeft" if builtin && args.len() == 3 => {
                    return self.emit_directional_fold(
                        &args[0],
                        &args[1],
                        &args[2],
                        scope,
                        expected,
                        FoldDirection::Left,
                    );
                }
                "FoldRight" if builtin && args.len() == 3 => {
                    return self.emit_directional_fold(
                        &args[0],
                        &args[2],
                        &args[1],
                        scope,
                        expected,
                        FoldDirection::Right,
                    );
                }
                "ApaFoldSet" | "ApaFoldSeqLeft"
                    if builtin
                        && args.len() == 3
                        && self.module.extends.iter().any(|m| m == "Apalache") =>
                {
                    if !self.env.cfg_overrides.is_empty()
                        || !apalache::strict_combiner(self.module, &args[0])
                    {
                        return self.unresolved_expr("fold may skip an accumulator".into());
                    }
                    return self.emit_fold(
                        &args[0],
                        &args[1],
                        &args[2],
                        scope,
                        expected,
                        fname == "ApaFoldSeqLeft",
                    );
                }
                "ToString" if args.len() == 1 && !self.defs.contains_key("ToString") => {
                    let value = self.emit_expr(&args[0], scope, None);
                    if matches!(self.guess_expr_ty(&args[0], scope), Some(Ty::Bool)) {
                        return format!("(if {value} {{ \"TRUE\" }} else {{ \"FALSE\" }})");
                    }
                    // A non-integer argument must fail typechecking rather than
                    // silently acquire the same text as every other value.
                    return format!("{}({value})", self.decimal_helper());
                }
                // The TLC override samples on each evaluation. Even one call
                // site inside a function can produce several independent draws.
                "RandomSubset" if builtin => {
                    return self.unresolved_expr("no exact translation for RandomSubset".into());
                }
                "PrintT" | "Print"
                    if !self.defs.contains_key(fname.as_str())
                        && args.len() == if fname == "PrintT" { 1 } else { 2 } =>
                {
                    // TLC evaluates the printed value before the return value.
                    // Preserve demanded errors even though Spock omits the output.
                    let first = self.unsupported_errors.len();
                    let value = self.print_argument(&args[0], scope);
                    for error in &mut self.unsupported_errors[first..] {
                        *error = format!("{fname} argument: {error}");
                    }
                    let result = args.get(1).map_or_else(
                        || "true".to_owned(),
                        |arg| self.emit_expr(arg, scope, expected),
                    );
                    let pair = fresh_local_name("_print_args", scope);
                    return format!("{{ let {pair} = ({value}, {result}); {pair}.1 }}");
                }
                "IsDyadicRational"
                    if args.len() == 1 && !self.defs.contains_key("IsDyadicRational") =>
                {
                    let a = self.emit_expr(&args[0], scope, None);
                    return format!("({a}.1 >= 1 && {a}.0 >= 0)");
                }
                "Half" if args.len() == 1 && !self.defs.contains_key("Half") => {
                    let a = self.emit_expr(&args[0], scope, None);
                    return format!("(if {a}.0 == 0 {{ (0, 1) }} else {{ ({a}.0, {a}.1 * 2) }})");
                }
                "Add" if args.len() == 2 && !self.defs.contains_key("Add") => {
                    let a = self.emit_expr(&args[0], scope, None);
                    let b = self.emit_expr(&args[1], scope, None);
                    let hname = "_dyadic_add".to_string();
                    if self.extra_helpers.iter().all(|(n, _)| n != &hname) {
                        let code = "fn _dyadic_reduce(n: Int, d: Int) -> (Int, Int) {\n    if n == 0 { (0, 1) } else if d > 1 && n % 2 == 0 { _dyadic_reduce(n / 2, d / 2) } else { (n, d) }\n}\n\nfn _dyadic_add(a: (Int, Int), b: (Int, Int)) -> (Int, Int) {\n    if a.1 >= b.1 { _dyadic_reduce(a.0 + b.0 * (a.1 / b.1), a.1) } else { _dyadic_reduce(a.0 * (b.1 / a.1) + b.0, b.1) }\n}".to_string();
                        self.extra_helpers.push((hname.clone(), code));
                    }
                    return format!("{hname}({a}, {b})");
                }
                "RemoveAt" if args.len() == 2 && !self.defs.contains_key("RemoveAt") => {
                    let s = self.emit_expr(&args[0], scope, None);
                    let s_recv = wrap_recv(&s, &args[0]);
                    let i = self.emit_expr(&args[1], scope, Some(&Ty::Int));
                    return format!(
                        "({s_recv}.slice(0, ({i}) - 1) ++ {s_recv}.slice({i}, {s_recv}.len()))"
                    );
                }
                "SumSet" if builtin && args.len() == 1 => {
                    let [op, base, set] = integer_sum_args(&args[0]);
                    return self.emit_fold(&op, &base, &set, scope, Some(&Ty::Int), false);
                }
                "FoldFunction" | "FoldSeq" | "SumFunction"
                    if ((fname == "FoldFunction" || fname == "FoldSeq")
                        && args.len() == 3
                        && !self.defs.contains_key(fname.as_str()))
                        || (fname == "SumFunction" && builtin && args.len() == 1) =>
                {
                    // SumFunction visits every key, even when values repeat.
                    let sum;
                    let args = if fname == "SumFunction" {
                        sum = integer_sum_args(&args[0]);
                        &sum[..]
                    } else {
                        args
                    };
                    // `FoldFunction(op, base, f)`: fold `op` over values of map or seq `f`!
                    let base = self.emit_expr(&args[1], scope, None);
                    let f_ty = self
                        .sequence_type(&args[2], scope)
                        .or_else(|| self.guess_expr_ty(&args[2], scope))
                        .map(|t| match t {
                            // A tuple literal is a sequence over 1..n.
                            Ty::Tuple(items) if !items.is_empty() => {
                                Ty::Seq(Box::new(items[0].clone()))
                            }
                            other => other,
                        });
                    let f = match &f_ty {
                        Some(t @ Ty::Seq(_)) => self.emit_expr(&args[2], scope, Some(t)),
                        _ => self.emit_expr(&args[2], scope, None),
                    };
                    let acc_ty = self.guess_expr_ty(&args[1], scope).unwrap_or(Ty::Int);
                    let acc_ty_s = acc_ty.render();
                    if matches!(&args[0].kind, ExprKind::Ident(on) if on == "Add")
                        && self.extra_helpers.iter().all(|(n, _)| n != "_dyadic_add")
                    {
                        let code = "fn _dyadic_reduce(n: Int, d: Int) -> (Int, Int) {\n    if n == 0 { (0, 1) } else if d > 1 && n % 2 == 0 { _dyadic_reduce(n / 2, d / 2) } else { (n, d) }\n}\n\nfn _dyadic_add(a: (Int, Int), b: (Int, Int)) -> (Int, Int) {\n    if a.1 >= b.1 { _dyadic_reduce(a.0 + b.0 * (a.1 / b.1), a.1) } else { _dyadic_reduce(a.0 * (b.1 / a.1) + b.0, b.1) }\n}".to_string();
                        self.extra_helpers.push(("_dyadic_add".into(), code));
                    }
                    let emit_fold_step =
                        |this: &mut Self, elem_s: &str, elem_ty: &Ty, acc_s: &str| -> String {
                            match &args[0].kind {
                                ExprKind::Lambda { params, body } if params.len() == 2 => {
                                    // TLA+ `FoldFunction(op, base, f)` invokes `op(elem, acc)`!
                                    let mut lscope = Scope::new(false);
                                    lscope.locals.insert(params[0].clone(), elem_s.to_string());
                                    lscope.local_tys.insert(params[0].clone(), elem_ty.clone());
                                    lscope.locals.insert(params[1].clone(), acc_s.to_string());
                                    lscope.local_tys.insert(params[1].clone(), acc_ty.clone());
                                    this.emit_expr(body, &lscope, Some(&acc_ty))
                                }
                                ExprKind::Ident(on) => match on.as_str() {
                                    "Add" => format!("_dyadic_add({elem_s}, {acc_s})"),
                                    _ => {
                                        let sp = this
                                            .op_names
                                            .get(on)
                                            .cloned()
                                            .unwrap_or_else(|| to_snake(on));
                                        format!("{sp}({elem_s}, {acc_s})")
                                    }
                                },
                                _ => format!("({acc_s} + {elem_s})"),
                            }
                        };
                    match f_ty {
                        Some(Ty::Seq(et)) => {
                            let et_s = et.render();
                            let step = emit_fold_step(self, "_s[_i]", &et, "_acc");
                            let idx = self.extra_helpers.len();
                            let hname = format!("_fold_seq_{idx}");
                            let code = format!(
                                "fn {hname}(_s: Seq<{et_s}>, _i: Int, _acc: {acc_ty_s}) -> {acc_ty_s} {{\n    if _i >= _s.len() {{ _acc }} else {{ {hname}(_s, _i + 1, {step}) }}\n}}"
                            );
                            self.extra_helpers.push((hname.clone(), code));
                            return format!("{hname}({f}, 0, {base})");
                        }
                        Some(Ty::Map(kt, vt)) => {
                            let kt_s = kt.render();
                            let vt_s = vt.render();
                            let step = emit_fold_step(self, "_m[_k]", &vt, "_acc");
                            let idx = self.extra_helpers.len();
                            let hname = format!("_fold_map_{idx}");
                            let code = format!(
                                "fn {hname}(_m: Map<{kt_s}, {vt_s}>, _ks: Set<{kt_s}>, _acc: {acc_ty_s}) -> {acc_ty_s} {{\n    if _ks.is_empty() {{ _acc }} else {{\n        let _k = choose _x in _ks {{ true }};\n        {hname}(_m, _ks - {{_k}}, {step})\n    }}\n}}"
                            );
                            self.extra_helpers.push((hname.clone(), code));
                            let f_recv = wrap_recv(&f, &args[2]);
                            return format!("{hname}({f}, {f_recv}.keys(), {base})");
                        }
                        _ => {}
                    }
                }
                // TLC.tla defines TLCEval(v) == v. Preserve the argument's type.
                "TLCEval" if args.len() == 1 && !self.defs.contains_key("TLCEval") => {
                    return self.emit_expr(&args[0], scope, expected);
                }
                "Assert" if args.len() == 2 && !self.defs.contains_key("Assert") => {
                    // TLC evaluates both arguments. The result is TRUE or a demanded error,
                    // even when the caller negates it. A singleton choice preserves that
                    // behavior in Spock, which has no primitive for TLC's error message.
                    let cond = self.emit_expr(&args[0], scope, Some(&Ty::Bool));
                    let msg = self.emit_expr(&args[1], scope, None);
                    let pair = fresh_local_name("_assert_args", scope);
                    return format!(
                        "{{ let {pair} = ({cond}, {msg}); choose _ok in {{true}} {{ {pair}.0 }} }}"
                    );
                }
                "IsUndirectedGraph" | "IsLoopFreeUndirectedGraph"
                    if args.len() == 1 && !self.defs.contains_key(fname.as_str()) =>
                {
                    // {a,b} may be a singleton exactly when a = b.
                    let graph = self.emit_expr(&args[0], scope, None);
                    let g = fresh_local_name("_graph", scope);
                    let extra_fields = matches!(self.guess_expr_ty(&args[0], scope),
                        Some(Ty::Struct(name)) if self.env.structs.get(&name)
                            .is_some_and(|s| s.fields.len() != 2));
                    if extra_fields {
                        return format!("{{ let {g} = {graph}; false }}");
                    }
                    let size = if fname == "IsUndirectedGraph" {
                        "_e.len() >= 1 && _e.len() <= 2"
                    } else {
                        "_e.len() == 2"
                    };
                    return format!(
                        "{{ let {g} = {graph}; all _e in {g}.edge {{ _e <= {g}.node && {size} }} }}"
                    );
                }
                "IsStronglyConnected"
                    if args.len() == 1 && !self.defs.contains_key(fname.as_str()) =>
                {
                    let g = self.emit_expr(&args[0], scope, None);
                    let r = wrap_recv(&g, &args[0]);
                    let node_ty = match self.guess_expr_ty(&args[0], scope) {
                        Some(Ty::Struct(sn)) => self
                            .env
                            .structs
                            .get(&sn)
                            .and_then(|sd| sd.fields.iter().find(|(k, _)| k == "node"))
                            .and_then(|(_, ft)| match ft {
                                Ty::Set(et) => Some(et.render()),
                                _ => None,
                            })
                            .unwrap_or_else(|| "Int".into()),
                        _ => "Int".into(),
                    };
                    let idx = self.graph_conn_helpers.len();
                    let helper = self
                        .graph_conn_helpers
                        .entry(node_ty)
                        .or_insert_with(|| format!("_is_strongly_connected_{idx}"))
                        .clone();
                    return format!("{helper}({r}.node, {r}.edge)");
                }
                "Cardinality" if builtin && args.len() == 1 => {
                    // Only the size is observable here. TLC rejects negative
                    // sizes and returns the full set for an oversized sample.
                    // Demand both operands once without building a powerset.
                    if let ExprKind::Apply { callee: draw, args } = &args[0].kind
                        && let ExprKind::Ident(name) = &draw.kind
                        && name == "RandomSubset"
                        && self.is_builtin_call(name)
                        && !scope.locals.contains_key(name)
                        && let [count, domain] = args.as_slice()
                    {
                        let k = self.emit_expr(count, scope, Some(&Ty::Int));
                        let size = self.emit_apply(
                            callee,
                            std::slice::from_ref(domain),
                            scope,
                            Some(&Ty::Int),
                        );
                        let pair = fresh_local_name("_sample_size", scope);
                        return format!(
                            "{{ let {pair} = ({k}, {size}); \
                               if {pair}.0 < 0 {{ choose _invalid in {{0}} {{ false }} }} \
                               else {{ if {pair}.0 < {pair}.1 {{ {pair}.0 }} else {{ {pair}.1 }} }} }}"
                        );
                    }
                    if self.known_empty_set(&args[0]) == Some(true) {
                        return "0".into();
                    }
                    // There are |V|^|K| functions from K to V. Use this
                    // only for total literal ranges whose result fits TLC.
                    if let ExprKind::FuncSet { domain, codomain } = &args[0].kind
                        && let Some(keys) = crate::membership::literal_range_len(domain)
                        && let Some(values) = crate::membership::literal_range_len(codomain)
                        && let Some(count) = values.checked_pow(keys as u32)
                    {
                        return count.to_string();
                    }
                    // There is one function on the empty domain. Its
                    // codomain is still evaluated even if no key needs it.
                    if let ExprKind::FuncSet { domain, codomain } = &args[0].kind
                        && self.known_empty_set(domain) == Some(true)
                    {
                        if self.known_empty_set(codomain).is_some() {
                            return "1".into();
                        }
                        let values = self.emit_set_value(codomain, scope);
                        return format!("((({values}) | {{}}, 1).1)");
                    }
                    let ty = self.guess_expr_ty(&args[0], scope);
                    if matches!(ty, Some(Ty::Map(_, _) | Ty::Seq(_) | Ty::Tuple(_) | Ty::Str))
                        || matches!(
                            args[0].kind,
                            ExprKind::FuncLit { .. }
                                | ExprKind::Str(_)
                                | ExprKind::TupleLit(_)
                                | ExprKind::Infix(
                                    InfixOp::MapTo | InfixOp::FuncOverride | InfixOp::Concat,
                                    _,
                                    _
                                )
                        )
                    {
                        let message = match ty {
                            Some(t @ Ty::Map(_, _)) => format!(
                                "Cardinality requires a set and doesn't apply to a `{}`",
                                t.render()
                            ),
                            _ => "Cardinality requires a set".into(),
                        };
                        return self.unresolved_expr(message);
                    }
                    let s = self.emit_expr(&args[0], scope, None);
                    // Map values also have .len(). Check that an unresolved
                    // operand actually has a set type before counting.
                    if !matches!(ty, Some(Ty::Set(_))) {
                        return format!("({} | {{}}).len()", wrap_recv(&s, &args[0]));
                    }
                    return format!("{}.len()", wrap_recv(&s, &args[0]));
                }
                "Max" if args.len() == 1 && !self.defs.contains_key(fname.as_str()) => {
                    let s = self.emit_expr(&args[0], scope, None);
                    let m = fresh_local_name("_m", scope);
                    let x = fresh_local_name("_x", scope);
                    return format!("(choose {m} in {s} {{ all {x} in {s} {{ {x} <= {m} }} }})");
                }
                "Min" if args.len() == 1 && !self.defs.contains_key(fname.as_str()) => {
                    let s = self.emit_expr(&args[0], scope, None);
                    let m = fresh_local_name("_m", scope);
                    let x = fresh_local_name("_x", scope);
                    return format!("(choose {m} in {s} {{ all {x} in {s} {{ {x} >= {m} }} }})");
                }
                "IsIrreflexive" if args.len() == 2 => {
                    let r = self.emit_expr(&args[0], scope, None);
                    let s = self.emit_expr(&args[1], scope, None);
                    let x = fresh_local_name("_x", scope);
                    return format!(
                        "(all {x} in {s} {{ !{}[({x}, {x})] }})",
                        wrap_recv(&r, &args[0])
                    );
                }
                "IsReflexive" if args.len() == 2 => {
                    let r = self.emit_expr(&args[0], scope, None);
                    let s = self.emit_expr(&args[1], scope, None);
                    let x = fresh_local_name("_x", scope);
                    return format!(
                        "(all {x} in {s} {{ {}[({x}, {x})] }})",
                        wrap_recv(&r, &args[0])
                    );
                }
                "IsSymmetric" if args.len() == 2 => {
                    let r = self.emit_expr(&args[0], scope, None);
                    let s = self.emit_expr(&args[1], scope, None);
                    let x = fresh_local_name("_x", scope);
                    let y = fresh_local_name("_y", scope);
                    let rr = wrap_recv(&r, &args[0]);
                    return format!(
                        "(all {x} in {s}, {y} in {s} {{ {rr}[({x}, {y})] == {rr}[({y}, {x})] }})"
                    );
                }
                "IsTransitive" if args.len() == 2 => {
                    let r = self.emit_expr(&args[0], scope, None);
                    let s = self.emit_expr(&args[1], scope, None);
                    let x = fresh_local_name("_x", scope);
                    let y = fresh_local_name("_y", scope);
                    let z = fresh_local_name("_z", scope);
                    let rr = wrap_recv(&r, &args[0]);
                    return format!(
                        "(all {x} in {s}, {y} in {s}, {z} in {s} {{ {rr}[({x}, {y})] && {rr}[({y}, {z})] ==> {rr}[({x}, {z})] }})"
                    );
                }
                "TransitiveClosure" if args.len() == 2 => {
                    let r = self.emit_expr(&args[0], scope, None);
                    let s = self.emit_expr(&args[1], scope, None);
                    let elem_ty = match self.guess_expr_ty(&args[1], scope) {
                        Some(Ty::Set(et)) => et.render(),
                        _ => "Int".to_string(),
                    };
                    let idx = self.tc_helpers.len();
                    let helper = self
                        .tc_helpers
                        .entry(elem_ty)
                        .or_insert_with(|| format!("_tc_{idx}"))
                        .clone();
                    return format!("{helper}({r}, {s})");
                }
                "IsConnected" if args.len() == 2 => {
                    let r = self.emit_expr(&args[0], scope, None);
                    let s = self.emit_expr(&args[1], scope, None);
                    let elem_ty = match self.guess_expr_ty(&args[1], scope) {
                        Some(Ty::Set(et)) => et.render(),
                        _ => "Int".to_string(),
                    };
                    let idx = self.tc_helpers.len();
                    let helper = self
                        .tc_helpers
                        .entry(elem_ty)
                        .or_insert_with(|| format!("_tc_{idx}"))
                        .clone();
                    let x = fresh_local_name("_x", scope);
                    let y = fresh_local_name("_y", scope);
                    return format!(
                        "(all {x} in {s}, {y} in {s} {{ {x} != {y} ==> {helper}({r}, {s})[({x}, {y})] }})"
                    );
                }
                "LongestCommonPrefix" if builtin && args.len() == 1 => {
                    let s = self.emit_expr(&args[0], scope, None);
                    let elem_ty = match self.guess_expr_ty(&args[0], scope) {
                        Some(Ty::Set(seq)) => match seq.as_ref() {
                            Ty::Seq(et) => et.render(),
                            _ => "Int".to_string(),
                        },
                        _ => "Int".to_string(),
                    };
                    let idx = self.lcp_helpers.len();
                    let helper = self
                        .lcp_helpers
                        .entry(elem_ty)
                        .or_insert_with(|| format!("_lcp_{idx}"))
                        .clone();
                    return format!("{helper}({s})");
                }
                "Transpose" if builtin && args.len() == 1 => {
                    let g = self.emit_expr(&args[0], scope, None);
                    let g_recv = wrap_recv(&g, &args[0]);
                    if let Some(Ty::Struct(sn)) = self.guess_expr_ty(&args[0], scope)
                        && let Some(sd) = self.env.structs.get(&sn)
                    {
                        let edge_ty = sd.fields.iter().find(|(k, _)| k == "edge").map(|(_, t)| t);
                        let e_var = fresh_local_name("_e", scope);
                        let flipped = match edge_ty {
                            Some(Ty::Set(et)) => match et.as_ref() {
                                Ty::Option(inner) => {
                                    let ir = inner.render();
                                    format!(
                                        "(match {e_var} {{ Some(_opt_v) => Some((_opt_v.1, _opt_v.0)), None => Some(((choose _opt_v: {ir} {{ false }}).1, (choose _opt_v: {ir} {{ false }}).0)) }})"
                                    )
                                }
                                _ => format!("({e_var}.1, {e_var}.0)"),
                            },
                            _ => format!("({e_var}.1, {e_var}.0)"),
                        };
                        return format!(
                            "{sn} {{ node: {g_recv}.node, edge: {{{flipped} for {e_var} in {g_recv}.edge}} }}"
                        );
                    }
                    return format!("transpose({g})");
                }
                "op_powpow" if args.len() == 2 && !self.defs.contains_key("op_powpow") => {
                    self.uses_bitxor = true;
                    let a = self.emit_expr(&args[0], scope, Some(&Ty::Int));
                    let b = self.emit_expr(&args[1], scope, Some(&Ty::Int));
                    return format!("_bitxor({a}, {b})");
                }
                "Front" | "Last" | "Reverse" if builtin && args.len() == 1 => {
                    let s = fresh_local_name("_seq", scope);
                    if matches!(&args[0].kind, ExprKind::TupleLit(t) if t.is_empty()) {
                        // Empty sequences have no intrinsic element type. A
                        // last-element read must still fail when demanded.
                        let elem = match expected {
                            Some(Ty::Seq(t)) if fname != "Last" => t.render(),
                            Some(t) if fname == "Last" => t.render(),
                            _ => "Int".into(),
                        };
                        let index = if fname == "Last" { "[0]" } else { "" };
                        return format!("{{ let {s}: Seq<{elem}> = []; {s}{index} }}");
                    }
                    let seq = self.emit_sequence_operand(&args[0], scope);
                    let value = match fname.as_str() {
                        "Front" => format!(
                            "if {s}.is_empty() {{ {s} }} else {{ {s}.slice(0, {s}.len() - 1) }}"
                        ),
                        "Last" => format!("{s}[{s}.len() - 1]"),
                        _ => {
                            let elem = self.sequence_element(&args[0], scope).unwrap_or(Ty::Int);
                            let idx = self.seq_from_helpers.len();
                            let name = self
                                .seq_from_helpers
                                .entry(elem.render())
                                .or_insert_with(|| format!("_seq_from_{idx}"));
                            format!("{name}({s}.len(), fn(i: Int) {{ {s}[{s}.len() - i] }})")
                        }
                    };
                    return format!("{{ let {s} = {seq}; {value} }}");
                }
                "Cons" | "Snoc" if builtin && args.len() == 2 => {
                    let seq = self.emit_sequence_operand(&args[1], scope);
                    let elem = self.sequence_element(&args[1], scope);
                    let x = self.emit_expr(&args[0], scope, elem.as_ref());
                    if matches!(&args[1].kind, ExprKind::TupleLit(t) if t.is_empty()) {
                        return format!("[{x}]");
                    }
                    return if fname == "Cons" {
                        format!("([{x}] ++ ({seq}))")
                    } else {
                        format!("(({seq}) ++ [{x}])")
                    };
                }
                "InsertAt" if builtin && args.len() == 3 => {
                    let s = fresh_local_name("_seq", scope);
                    let idx = fresh_local_name("_offset", scope);
                    let seq = self.emit_sequence_operand(&args[0], scope);
                    let i = self.emit_seq_index(&args[1], scope);
                    let elem = self.sequence_element(&args[0], scope);
                    let x = self.emit_expr(&args[2], scope, elem.as_ref());
                    return format!(
                        "{{ let {s} = {seq}; let {idx} = {i}; {s}.slice(0, {idx}).push({x}) ++ {s}.slice({idx}, {s}.len()) }}"
                    );
                }
                "Contains" if builtin && args.len() == 2 => {
                    let seq = self.emit_sequence_operand(&args[0], scope);
                    let elem = self.sequence_element(&args[0], scope);
                    let x = self.emit_expr(&args[1], scope, elem.as_ref());
                    return format!("({x} in ({seq}).elements())");
                }
                "IsSuffix" if builtin && args.len() == 2 => {
                    let a = self.emit_sequence_operand(&args[0], scope);
                    let b = self.emit_sequence_operand(&args[1], scope);
                    let x = fresh_local_name("_suffix", scope);
                    let y = fresh_local_name("_seq", scope);
                    return format!(
                        "{{let {x} = {a}; let {y} = {b}; {x}.len() <= {y}.len() && {y}.slice({y}.len() - {x}.len(), {y}.len()) == {x} }}"
                    );
                }
                "SetToSortSeq" | "SortSeq" if builtin && args.len() == 2 => {
                    let sequence = fname == "SortSeq";
                    let element = if sequence {
                        self.sequence_element(&args[0], scope)
                    } else {
                        match self.guess_expr_ty(&args[0], scope) {
                            Some(Ty::Set(t)) => Some(*t),
                            _ => None,
                        }
                    };
                    let elem = match element {
                        Some(t) if !matches!(t, Ty::Unknown(_)) => t,
                        _ => match expected {
                            Some(Ty::Seq(t)) => *t.clone(),
                            _ => Ty::Int,
                        },
                    };
                    let hint = if sequence {
                        Ty::Seq(Box::new(elem.clone()))
                    } else {
                        Ty::Set(Box::new(elem.clone()))
                    };
                    let input = self.emit_expr(&args[0], scope, Some(&hint));
                    let t = elem.render();
                    let left = fresh_local_name("_sort_left", scope);
                    let right = fresh_local_name("_sort_right", scope);
                    let body = match &args[1].kind {
                        ExprKind::Lambda { params, body } if params.len() == 2 => {
                            let mut inner = scope.clone();
                            for (param, name) in params.iter().zip([&left, &right]) {
                                inner.locals.insert(param.clone(), name.clone());
                                inner.local_tys.insert(param.clone(), elem.clone());
                            }
                            self.emit_expr(body, &inner, Some(&Ty::Bool))
                        }
                        ExprKind::Ident(op) => {
                            let actual = self.env.cfg_overrides.get(op).unwrap_or(op);
                            let name = self
                                .op_names
                                .get(actual)
                                .cloned()
                                .unwrap_or_else(|| to_snake(actual));
                            let recv = if self.env.ops.get(actual).is_some_and(|sig| sig.uses_state)
                            {
                                "self."
                            } else {
                                ""
                            };
                            format!("{recv}{name}({left}, {right})")
                        }
                        _ => {
                            return self.unresolved_expr(format!(
                                "{fname} needs a binary comparison operator"
                            ));
                        }
                    };
                    let pred = format!("fn({left}: {t}, {right}: {t}) {{ {body} }}");
                    let kind = if sequence { "seq" } else { "set" };
                    let mut helper = format!("_sort_{kind}_{}", self.extra_helpers.len());
                    while self
                        .op_names
                        .values()
                        .any(|n| n == &helper || *n == format!("{helper}_insert"))
                    {
                        helper.push('_');
                    }
                    if sequence {
                        // TLC inserts each item from left to right, comparing
                        // against the sorted prefix from its end. Reversing
                        // the comparisons can demand a partial comparator
                        // for a pair TLC never visits.
                        let code = format!(
                            "fn {helper}_insert(x: {t}, xs: Seq<{t}>, cmp: fn({t}, {t}) -> Bool) -> Seq<{t}> {{
                                if xs.is_empty() {{ [x] }} else {{
                                    let i = xs.len() - 1;
                                    if cmp(x, xs[i]) {{ {helper}_insert(x, xs.slice(0, i), cmp) ++ [xs[i]] }}
                                    else {{ xs ++ [x] }}
                                }}
                            }}
                            fn {helper}(xs: Seq<{t}>, cmp: fn({t}, {t}) -> Bool) -> Seq<{t}> {{
                                if xs.len() <= 1 {{ xs }} else {{
                                    let i = xs.len() - 1;
                                    {helper}_insert(xs[i], {helper}(xs.slice(0, i), cmp), cmp)
                                }}
                            }}"
                        );
                        self.extra_helpers.push((helper.clone(), code));
                        return format!("{helper}({input}, {pred})");
                    }
                    // SequencesExt chooses an injective enumeration of S,
                    // then sorts it. Pick each member exactly once. Never
                    // treat comparator ties as equality of set elements.
                    let code = format!(
                        "fn {helper}_insert(x: {t}, xs: Seq<{t}>, cmp: fn({t}, {t}) -> Bool) -> Seq<{t}> {{
                            if xs.is_empty() {{ [x] }}
                            else if cmp(x, xs.head()) {{ [x] ++ xs }}
                            else {{ [xs.head()] ++ {helper}_insert(x, xs.tail(), cmp) }}
                        }}
                        fn {helper}(s: Set<{t}>, cmp: fn({t}, {t}) -> Bool) -> Seq<{t}> {{
                            if s.is_empty() {{ [] }} else {{
                                let x = choose v in s {{ true }};
                                {helper}_insert(x, {helper}(s - {{x}}, cmp), cmp)
                            }}
                        }}"
                    );
                    self.extra_helpers.push((helper.clone(), code));
                    return format!("{helper}({input}, {pred})");
                }
                "SelectSeq" | "SelectInSeq" | "SelectLastInSeq" if builtin && args.len() == 2 => {
                    let elem_ty = self.sequence_element(&args[0], scope).unwrap_or(Ty::Int);
                    let seq = Ty::Seq(Box::new(elem_ty.clone()));
                    let s = self.emit_expr(&args[0], scope, Some(&seq));
                    let elem_r = elem_ty.render();
                    let pred = match &args[1].kind {
                        ExprKind::Lambda { params, body } if params.len() == 1 => {
                            let mut lscope = scope.clone();
                            let pname = to_snake(&params[0]);
                            lscope.locals.insert(params[0].clone(), pname.clone());
                            lscope.local_tys.insert(params[0].clone(), elem_ty.clone());
                            let b = self.emit_expr(body, &lscope, Some(&Ty::Bool));
                            format!("fn({pname}: {elem_r}) {{ {b} }}")
                        }
                        ExprKind::Ident(op_n) => {
                            let sp =
                                self.op_names.get(op_n).cloned().unwrap_or_else(|| to_snake(op_n));
                            if self.env.ops.get(op_n).is_some_and(|sig| sig.uses_state) {
                                format!("fn(_e: {elem_r}) {{ self.{sp}(_e) }}")
                            } else {
                                format!("fn(_e: {elem_r}) {{ {sp}(_e) }}")
                            }
                        }
                        _ => self.emit_expr(&args[1], scope, None),
                    };
                    if fname != "SelectSeq" {
                        // SequencesExt collects every matching one-based index
                        // before returning its extremum, or zero for no match.
                        let cmp = if fname == "SelectLastInSeq" { ">=" } else { "<=" };
                        let mut helper = format!("_matching_index_{}", self.extra_helpers.len());
                        while self.op_names.values().any(|name| name == &helper) {
                            helper.push('_');
                        }
                        let code = format!(
                            "fn {helper}(xs: Seq<{elem_r}>, pred: fn({elem_r}) -> Bool) -> Int {{\n\
                            let matches = {{i for i in 1..=xs.len() if pred(xs[i - 1])}};\n\
                            if matches.is_empty() {{0}} else {{choose i in matches {{all j in matches {{i {cmp} j}} }} }}\n}}"
                        );
                        self.extra_helpers.push((helper.clone(), code));
                        return format!("{helper}({s}, {pred})");
                    }
                    let idx = self.select_seq_helpers.len();
                    let helper = self
                        .select_seq_helpers
                        .entry(elem_r)
                        .or_insert_with(|| format!("_select_seq_{idx}"))
                        .clone();
                    return format!("{helper}({s}, {pred})");
                }
                "IsStrictPrefix" if builtin && args.len() == 2 => {
                    let b_ty = self.guess_expr_ty(&args[1], scope);
                    let a = self.emit_expr(&args[0], scope, b_ty.as_ref());
                    let b = self.emit_expr(&args[1], scope, None);
                    let ar = wrap_recv(&a, &args[0]);
                    let br = wrap_recv(&b, &args[1]);
                    return format!(
                        "({ar}.len() < {br}.len() && {br}.slice(0, {ar}.len()) == {a})"
                    );
                }
                "IsPrefix" if builtin && args.len() == 2 => {
                    let b_ty = self.guess_expr_ty(&args[1], scope);
                    let a = self.emit_expr(&args[0], scope, b_ty.as_ref());
                    let b = self.emit_expr(&args[1], scope, None);
                    let ar = wrap_recv(&a, &args[0]);
                    let br = wrap_recv(&b, &args[1]);
                    return format!(
                        "({ar}.len() <= {br}.len() && {br}.slice(0, {ar}.len()) == {a})"
                    );
                }
                "IsTreeWithRoot" if builtin && args.len() == 2 => {
                    let g = self.emit_expr(&args[0], scope, None);
                    let r = self.emit_expr(&args[1], scope, None);
                    let g_recv = wrap_recv(&g, &args[0]);
                    let (node_ty, edge_opt_inner) = match self.guess_expr_ty(&args[0], scope) {
                        Some(Ty::Struct(sn)) => {
                            let sd = self.env.structs.get(&sn);
                            let nt = sd
                                .and_then(|s| s.fields.iter().find(|(k, _)| k == "node"))
                                .and_then(|(_, t)| match t {
                                    Ty::Set(et) => Some(et.render()),
                                    _ => None,
                                })
                                .unwrap_or_else(|| "Int".to_string());
                            let eo = sd
                                .and_then(|s| s.fields.iter().find(|(k, _)| k == "edge"))
                                .and_then(|(_, t)| match t {
                                    Ty::Set(et) => match et.as_ref() {
                                        Ty::Option(inner) => Some(inner.render()),
                                        _ => None,
                                    },
                                    _ => None,
                                });
                            (nt, eo)
                        }
                        _ => ("Int".to_string(), None),
                    };
                    let idx = self.tree_root_helpers.len();
                    let helper = self
                        .tree_root_helpers
                        .entry(node_ty)
                        .or_insert_with(|| format!("_is_tree_with_root_{idx}"))
                        .clone();
                    let edges_expr = if let Some(ir) = edge_opt_inner {
                        format!(
                            "{{(match _e {{ Some(_opt_v) => _opt_v, None => (choose _opt_v: {ir} {{ false }}) }}) for _e in {g_recv}.edge}}"
                        )
                    } else {
                        format!("{g_recv}.edge")
                    };
                    return format!("{helper}({g_recv}.node, {edges_expr}, {r})");
                }
                "SubBag" if builtin && args.len() == 1 => {
                    if self.empty_bag(&args[0]) {
                        return "{{}}".into();
                    }
                    if let Some(result) = self.emit_bag_aggregate(fname, args, scope) {
                        return result;
                    }
                }
                "BagCardinality" | "BagOfAll" | "BagUnion"
                    if !self.defs.contains_key(fname.as_str())
                        && args.len() == if fname == "BagOfAll" { 2 } else { 1 } =>
                {
                    if fname == "BagCardinality" && self.empty_bag(&args[0]) {
                        return "0".into();
                    }
                    if let Some(result) = self.emit_bag_aggregate(fname, args, scope) {
                        return result;
                    }
                }
                "$bag_sum" | "$bag_difference" | "$subbag" if args.len() == 2 => {
                    return self.emit_bag_binary(fname, &args[0], &args[1], scope, expected);
                }
                "IsABag" if args.len() == 1 && !self.defs.contains_key(fname.as_str()) => {
                    if self.empty_bag(&args[0]) {
                        return "true".into();
                    }
                    let value = self.emit_expr(&args[0], scope, None);
                    let b = fresh_local_name("_bag", scope);
                    let k = fresh_local_name("_key", scope);
                    return format!(
                        "{{ let {b} = {value}; all {k} in {b}.keys() {{ {b}[{k}] > 0 }} }}"
                    );
                }
                "SetToBag" if builtin && args.len() == 1 => {
                    let s = self.emit_expr(&args[0], scope, None);
                    let x = fresh_local_name("_x", scope);
                    return format!("{{{x} -> 1 for {x} in {s}}}");
                }
                "BagToSet" if builtin && args.len() == 1 => {
                    if self.empty_bag(&args[0]) {
                        let ty = expected
                            .filter(|t| matches!(t, Ty::Set(_)))
                            .map(Ty::render)
                            .unwrap_or_else(|| "Set<Int>".into());
                        return format!("{{ let _empty: {ty} = {{}}; _empty }}");
                    }
                    let b = self.emit_expr(&args[0], scope, None);
                    let br = wrap_recv(&b, &args[0]);
                    let k = fresh_local_name("_k", scope);
                    return format!("{{{k} for {k} in {br}.keys() if {br}[{k}] > 0}}");
                }
                "BagIn" if builtin && args.len() == 2 => {
                    let e = self.emit_expr(&args[0], scope, None);
                    let b = self.emit_expr(&args[1], scope, None);
                    let br = wrap_recv(&b, &args[1]);
                    return format!("({e} in {br}.keys() && {br}[{e}] > 0)");
                }
                "CopiesIn" if builtin && args.len() == 2 => {
                    let e = self.emit_expr(&args[0], scope, None);
                    let b = self.emit_expr(&args[1], scope, None);
                    let br = wrap_recv(&b, &args[1]);
                    return format!("(if {e} in {br}.keys() {{ {br}[{e}] }} else {{ 0 }})");
                }
                "BagAdd" if builtin && args.len() == 2 => {
                    let b = self.emit_expr(&args[0], scope, None);
                    let e = self.emit_expr(&args[1], scope, None);
                    let br = wrap_recv(&b, &args[0]);
                    let k = fresh_local_name("_k", scope);
                    return format!(
                        "{{{k} -> if {k} == {e} {{ (if {k} in {br}.keys() {{ {br}[{k}] }} else {{ 0 }}) + 1 }} else {{ {br}[{k}] }} for {k} in {br}.keys() | {{{e}}}}}"
                    );
                }
                "BagRemove" if builtin && args.len() == 2 => {
                    let b = self.emit_expr(&args[0], scope, None);
                    let e = self.emit_expr(&args[1], scope, None);
                    let br = wrap_recv(&b, &args[0]);
                    let k = fresh_local_name("_k", scope);
                    let k2 = format!("{k}2");
                    return format!(
                        "{{{k} -> if {k} == {e} {{ {br}[{k}] - 1 }} else {{ {br}[{k}] }} for {k} in {{{k2} for {k2} in {br}.keys() if {k2} != {e} || {br}[{k2}] > 1}}}}"
                    );
                }
                "Len" if builtin && args.len() == 1 => {
                    if matches!(&args[0].kind, ExprKind::TupleLit(xs) if xs.is_empty()) {
                        return "0".into();
                    }
                    let ty = self.guess_expr_ty(&args[0], scope);
                    // A sentinel-collapsed sequence may be `Option<Seq<T>>`;
                    // its absent case is the empty sequence, so length is 0.
                    if let Some(Ty::Option(inner)) = &ty
                        && matches!(inner.as_ref(), Ty::Seq(_))
                    {
                        let raw = self.emit_expr(&args[0], scope, None);
                        let unwrapped = self.unwrap_option_raw(&raw, inner);
                        return format!("{}.len()", wrap_recv(&unwrapped, &args[0]));
                    }
                    if let Some(Ty::Sum(sum)) = &ty
                        && let Some(arms) =
                            self.tuple_sum_arms(sum, |items| Some(items.len().to_string()))
                    {
                        let value = self.emit_expr(&args[0], scope, None);
                        return format!("(match {value} {{ {arms} }})");
                    }
                    if matches!(ty, Some(Ty::Set(_)))
                        || matches!(
                            args[0].kind,
                            ExprKind::SetLit(_)
                                | ExprKind::SetFilter { .. }
                                | ExprKind::SetMap { .. }
                                | ExprKind::Infix(
                                    InfixOp::Range
                                        | InfixOp::Cup
                                        | InfixOp::Cap
                                        | InfixOp::SetMinus,
                                    _,
                                    _
                                )
                        )
                    {
                        return self.unresolved_expr("Len requires a sequence".into());
                    }
                    // A TLA+ function is a sequence exactly on 1..n. Check
                    // its actual keys once, only when this call is demanded.
                    if matches!(ty, Some(Ty::Map(_, _)))
                        || matches!(
                            args[0].kind,
                            ExprKind::FuncLit { .. }
                                | ExprKind::Infix(InfixOp::MapTo | InfixOp::FuncOverride, _, _)
                        )
                    {
                        let f = self.emit_expr(&args[0], scope, None);
                        // An empty function is the empty sequence even when
                        // its keys cannot be integers. Never compare such
                        // a domain with an integer range.
                        let domain = match ty {
                            Some(Ty::Map(key, _))
                                if matches!(
                                    *key,
                                    Ty::Tuple(_)
                                        | Ty::Bool
                                        | Ty::Str
                                        | Ty::Atom(_)
                                        | Ty::Enum(_)
                                        | Ty::Struct(_)
                                ) =>
                            {
                                "_n == 0"
                            }
                            _ => "_f.keys() == (1..=_n)",
                        };
                        return format!(
                            "({{ let _f = {f}; choose _n in {{_f.len()}} {{ {domain} }} }})"
                        );
                    }
                    let s = self.emit_sequence_operand(&args[0], scope);
                    // Force type checking to distinguish a sequence from a
                    // map or set hidden behind an unresolved expression.
                    if !matches!(ty, Some(Ty::Seq(_) | Ty::Tuple(_) | Ty::Str))
                        && !matches!(args[0].kind, ExprKind::TupleLit(_) | ExprKind::Str(_))
                    {
                        return format!("({} ++ []).len()", wrap_recv(&s, &args[0]));
                    }
                    return format!("{}.len()", wrap_recv(&s, &args[0]));
                }
                "Head" if builtin && args.len() == 1 => {
                    let s = self.emit_sequence_operand(&args[0], scope);
                    return format!("{}.head()", wrap_recv(&s, &args[0]));
                }
                "Tail" if builtin && args.len() == 1 => {
                    let s = self.emit_sequence_operand(&args[0], scope);
                    return format!("{}.tail()", wrap_recv(&s, &args[0]));
                }
                "Append" if builtin && args.len() == 2 => {
                    if matches!(&args[0].kind, ExprKind::TupleLit(items) if items.is_empty()) {
                        let value = self.emit_expr(&args[1], scope, None);
                        return format!("[{value}]");
                    }
                    let s = self.emit_sequence_operand(&args[0], scope);
                    let recv = wrap_recv(&s, &args[0]);
                    let seq_elem_ty = match self
                        .sequence_type(&args[0], scope)
                        .or_else(|| self.guess_expr_ty(&args[0], scope))
                    {
                        Some(Ty::Seq(e)) => Some(*e),
                        _ => None,
                    };
                    let val_ty = self.guess_expr_ty(&args[1], scope);
                    if let Some(Ty::Option(_)) = val_ty
                        && seq_elem_ty.as_ref().is_some_and(|t| !matches!(t, Ty::Option(_)))
                    {
                        let x = self.emit_expr(&args[1], scope, None);
                        return format!(
                            "match {x} {{ Some(_v) => {recv}.push(_v), None => {recv} }}"
                        );
                    }
                    let x = self.emit_expr(&args[1], scope, seq_elem_ty.as_ref());
                    return format!("{recv}.push({x})");
                }
                "BoundedSeq" if builtin && args.len() == 2 => {
                    let elem_ty_str = match self.guess_expr_ty(&args[0], scope) {
                        Some(Ty::Set(et)) => et.render(),
                        _ => "Int".into(),
                    };
                    let idx = self.seqs_upto_helpers.len();
                    let helper = self
                        .seqs_upto_helpers
                        .entry(elem_ty_str)
                        .or_insert_with(|| format!("_seqs_upto_{idx}"))
                        .clone();
                    let s_str = self.emit_set_value(&args[0], scope);
                    let hi_s = self.emit_expr(&args[1], scope, Some(&Ty::Int));
                    return format!("{helper}({s_str}, {hi_s})");
                }
                "SubSeq" if builtin && args.len() == 3 => {
                    let s = self.emit_sequence_operand(&args[0], scope);
                    let m = self.emit_expr(&args[1], scope, Some(&Ty::Int));
                    let lo = self.emit_seq_index(&args[1], scope);
                    let hi = self.emit_expr(&args[2], scope, Some(&Ty::Int));
                    let recv = wrap_recv(&s, &args[0]);
                    return format!(
                        "(if ({m}) > ({hi}) {{ [] }} else {{ {recv}.slice({lo}, {hi}) }})"
                    );
                }
                // `Range(f)` from TLCExt/Functions: `f.elements()` for Seq, `{ f[_k] for _k in f.keys() }` for Map.
                "Range" if builtin && args.len() == 1 => {
                    let s = self.emit_expr(&args[0], scope, None);
                    let recv = wrap_recv(&s, &args[0]);
                    if matches!(self.guess_expr_ty(&args[0], scope), Some(Ty::Seq(_))) {
                        return format!("{recv}.elements()");
                    }
                    return format!("{{ {recv}[_k] for _k in {recv}.keys() }}");
                }
                // Optimization: `ToSet(SelectSeq(s, pred))` -> `{ x for x in s.elements() if pred(x) }`!
                "ToSet" if builtin && args.len() == 1 => {
                    if let ExprKind::Apply { callee: inner_c, args: inner_a } = &args[0].kind
                        && matches!(&inner_c.kind, ExprKind::Ident(n) if n == "SelectSeq" && self.is_builtin_call(n))
                        && inner_a.len() == 2
                    {
                        let ss = self.emit_expr(&inner_a[0], scope, None);
                        let pred = self.emit_expr(&inner_a[1], scope, None);
                        return format!(
                            "{{ _e for _e in {}.elements() if {pred}(_e) }}",
                            wrap_recv(&ss, &inner_a[0])
                        );
                    }
                    let ss = self.emit_expr(&args[0], scope, None);
                    let recv = wrap_recv(&ss, &args[0]);
                    if matches!(self.guess_expr_ty(&args[0], scope), Some(Ty::Map(_, _))) {
                        return format!("{{ {recv}[_k] for _k in {recv}.keys() }}");
                    }
                    return format!("{recv}.elements()");
                }
                _ => {
                    if let Some(sig) = self.env.ops.get(fname)
                        && let Some(sp) = self.op_names.get(fname).cloned()
                    {
                        // A last-element projection has no constraint on its
                        // element type. A helper inferred from a Seq<Nat>
                        // context may also project a widened Seq<Int> field.
                        if let ([arg], [(_, Ty::Seq(want))]) = (args, sig.params.as_slice())
                            && matches!(arg.kind, ExprKind::Ident(_))
                            && !scope.locals.contains_key(fname)
                            && let Some(Ty::Seq(actual)) = self.guess_expr_ty(arg, scope)
                            && actual != *want
                            && let Some(&def) = self.defs.get(fname.as_str())
                            && let [param] = def.params.as_slice()
                            && let ExprKind::FuncApply { base, args: indices } = &def.body.kind
                            && matches!(&base.kind, ExprKind::Ident(n) if *n == param.name)
                            && let [index] = indices.as_slice()
                            && let ExprKind::Apply { callee, args: size_args } = &index.kind
                            && matches!(&callee.kind, ExprKind::Ident(n) if n == "Len" && self.is_builtin_call(n))
                            && matches!(size_args.as_slice(), [e] if matches!(&e.kind, ExprKind::Ident(n) if *n == param.name))
                        {
                            let bindings = HashMap::from([(param.name.clone(), arg.clone())]);
                            return self.emit_expr(
                                &subst_expr(&def.body, &bindings),
                                scope,
                                expected,
                            );
                        }
                        let a_strs: Vec<String> = args
                            .iter()
                            .enumerate()
                            .map(|(i, a)| {
                                let exp = sig.params.get(i).map(|(_, t)| t);
                                self.emit_expr(a, scope, exp)
                            })
                            .collect();
                        if self.inline_subactions.contains(fname)
                            && let Some(def) = self.defs.get(fname.as_str())
                            && !def.is_recursive
                            && def.params.len() == args.len()
                        {
                            let bindings = def
                                .params
                                .iter()
                                .zip(args.iter())
                                .map(|(p, a)| (p.name.clone(), a.clone()))
                                .collect();
                            let inlined = subst_expr(&def.body, &bindings);
                            return format!("({})", self.emit_expr(&inlined, scope, expected));
                        }
                        let call = if sig.uses_state && scope.in_state_method {
                            format!("self.{sp}({})", a_strs.join(", "))
                        } else {
                            format!("{sp}({})", a_strs.join(", "))
                        };
                        // A constant operator ignores all arguments in TLA+.
                        // Keep the call in a dead branch for static checking:
                        // an undeclared name must still fail to migrate.
                        if !args.is_empty()
                            && !scope.locals.contains_key(fname)
                            && let Some(&def) = self.defs.get(fname.as_str())
                            && def.params.len() == args.len()
                            && def.params.iter().all(|p| p.arity == 0)
                            && matches!(
                                def.body.kind,
                                ExprKind::Bool(_) | ExprKind::Int(_) | ExprKind::Str(_)
                            )
                        {
                            let result = self.emit_expr(&def.body, scope, expected);
                            // An ASSUME has no state receiver. An ignored
                            // declared state variable is already known to
                            // exist and must not become an unbound argument
                            // in a synthetic branch. Still reject unknowns.
                            if !scope.in_state_method && args.iter().all(|a| {
                                matches!(&a.kind, ExprKind::Ident(n) if self.var_set.contains(n.as_str())
                                    && !scope.locals.contains_key(n))
                            }) {
                                return result;
                            }
                            return format!("(if true {{ {result} }} else {{ {call} }})");
                        }
                        return call;
                    }
                }
            }
        }
        let cs = self.emit_expr(callee, scope, None);
        let a_strs: Vec<String> = args.iter().map(|a| self.emit_expr(a, scope, None)).collect();
        format!("{cs}({})", a_strs.join(", "))
    }

    fn recursive_step_call(&self, body: &Expr) -> bool {
        matches!(&body.kind, ExprKind::Apply { callee, .. }
            if matches!(&callee.kind, ExprKind::Ident(n)
                if self.defs.get(n.as_str()).is_some_and(|d| d.is_recursive)
                    && self.env.ops.get(n).is_some_and(|s| s.is_action)))
    }

    // A recursive action is a predicate on the current and next states,
    // not a successor generator. Specialize only a syntactic countdown with
    // a known finite input range and a direct, quantified recursive tail.
    fn countdown_step(
        &self,
        kind: QuantKind,
        bound: &QuantBound,
        body: &Expr,
        scope: &Scope,
    ) -> Option<Expr> {
        fn number(e: &Expr, cfg: &TlcConfig, scope: &Scope) -> Option<i64> {
            use crate::cfg::{AssignKind, CfgVal};
            match &e.kind {
                ExprKind::Int(i) => Some(*i),
                ExprKind::Ident(n)
                    if !scope.locals.contains_key(n) && !scope.temporal_vars.contains_key(n) =>
                {
                    cfg.constants.iter().find_map(|c| match &c.kind {
                        AssignKind::Value(CfgVal::Int(i)) if c.module.is_none() && c.name == *n => {
                            Some(*i)
                        }
                        _ => None,
                    })
                }
                ExprKind::Infix(InfixOp::Sub, l, r) => {
                    number(l, cfg, scope)?.checked_sub(number(r, cfg, scope)?)
                }
                _ => None,
            }
        }
        let [BoundPat::Ident(n)] = bound.pats.as_slice() else { return None };
        let ExprKind::Infix(InfixOp::Range, lo, hi) = &bound.domain.kind else { return None };
        let ExprKind::Apply { callee, args } = &body.kind else { return None };
        let ExprKind::Ident(name) = &callee.kind else { return None };
        let def = *self.defs.get(name.as_str())?;
        if !def.is_recursive
            || !self.env.ops.get(name)?.is_action
            || args.len() != def.params.len()
            || def.params.iter().any(|p| p.arity != 0)
            || !matches!(&args.first()?.kind, ExprKind::Ident(v) if v==n)
        {
            return None;
        }
        // A caller-local must not capture a state variable or another free
        // reference in the definition when we move its body under the call.
        let mut refs = HashSet::new();
        free_idents(&def.body, &mut refs);
        for p in &def.params {
            refs.remove(&p.name);
        }
        if name == n
            || refs
                .iter()
                .any(|v| scope.locals.contains_key(v) || scope.temporal_vars.contains_key(v))
        {
            return None;
        }
        let counter = &def.params.first()?.name;
        let ExprKind::If { cond, then_br, else_br } = &def.body.kind else { return None };
        let ExprKind::Infix(InfixOp::Eq, left, right) = &cond.kind else { return None };
        if !matches!(&left.kind,ExprKind::Ident(v) if v==counter)
            || !matches!(&right.kind, ExprKind::Int(0))
        {
            return None;
        }
        let ExprKind::Quant { bounds, body: tail, .. } = &else_br.kind else { return None };
        if bounds
            .iter()
            .flat_map(|b| &b.pats)
            .flat_map(|p| p.names())
            .any(|v| v == counter || v == name)
        {
            return None;
        }
        let ExprKind::Apply { callee: rec, args: step } = &tail.kind else { return None };
        let ExprKind::Infix(InfixOp::Sub, a, b) = &step.first()?.kind else { return None };
        if !matches!(&rec.kind,ExprKind::Ident(v) if v==name)
            || !matches!(&a.kind,ExprKind::Ident(v) if v==counter)
            || !matches!(&b.kind, ExprKind::Int(1))
            || step.len() != args.len()
        {
            return None;
        }
        let lo = number(lo, self.cfg, scope)?;
        let hi = number(hi, self.cfg, scope)?;
        // Bound translation work, including arguments that duplicate their
        // previous value. A failed expansion rejects the entire predicate.
        if lo < 0 || hi > 64 {
            return None;
        }
        fn charge(e: &Expr, budget: &mut usize) -> Option<()> {
            *budget = budget.checked_sub(1)?;
            let mut ok = Some(());
            visit_expr_children(e, &mut |child| {
                if ok.is_some() {
                    ok = charge(child, budget);
                }
            });
            ok
        }
        fn unfold(
            def: &OpDef,
            base: &Expr,
            tail: &Expr,
            args: &[Expr],
            remaining: i64,
            budget: &mut usize,
        ) -> Option<Expr> {
            let bindings: HashMap<_, _> =
                def.params.iter().zip(args).map(|(p, a)| (p.name.clone(), a.clone())).collect();
            let mut expanded = subst_expr(if remaining == 0 { base } else { tail }, &bindings);
            charge(&expanded, budget)?;
            if remaining == 0 {
                return Some(expanded);
            }
            let ExprKind::Quant { body, .. } = &mut expanded.kind else { return None };
            let ExprKind::Apply { args: next, .. } = &body.kind else { return None };
            **body = unfold(def, base, tail, next, remaining - 1, budget)?;
            Some(expanded)
        }
        let mut arms = Vec::new();
        let mut budget = 32768usize;
        for count in lo..=hi {
            let sub = subst_expr(
                body,
                &HashMap::from([(n.clone(), Expr::new(ExprKind::Int(count), body.span))]),
            );
            let ExprKind::Apply { args, .. } = sub.kind else { return None };
            arms.push(unfold(def, then_br, else_br, &args, count, &mut budget)?);
        }
        Some(Expr::new(
            if arms.is_empty() {
                ExprKind::Bool(kind == QuantKind::Forall)
            } else if kind == QuantKind::Forall {
                ExprKind::ConjList(arms)
            } else {
                ExprKind::DisjList(arms)
            },
            body.span,
        ))
    }

    fn emit_quant(
        &mut self,
        kind: QuantKind,
        bounds: &[QuantBound],
        body: &Expr,
        scope: &Scope,
    ) -> String {
        if scope.in_step_prop && self.recursive_step_call(body) {
            if let [bound] = bounds
                && let Some(expanded) = self.countdown_step(kind, bound, body, scope)
            {
                return self.emit_expr(&expanded, scope, Some(&Ty::Bool));
            }
            return self.unresolved_expr(
                "recursive step needs an exact finite countdown within the expansion budget".into(),
            );
        }
        if self.empty_binder(bounds) {
            return (kind == QuantKind::Forall).to_string();
        }
        // An untyped, configured {} has no elements from which to infer
        // projections in the body. Keep the vacuous result conditional so
        // editing the migrated model to use a nonempty constant fails closed.
        if let [bound] = bounds
            && let ExprKind::Ident(n) = &bound.domain.kind
            && !scope.locals.contains_key(n)
            && !scope.temporal_vars.contains_key(n)
            && let Some(c) = self.env.consts.get(n)
            && self.env.empty_quantifier_domains.contains(n)
        {
            let value = kind == QuantKind::Forall;
            return format!(
                "(if {}.is_empty() {{ {value} }} else {{ choose _empty: Bool {{ false }} }})",
                c.spock_name
            );
        }
        let kw = match kind {
            QuantKind::Forall => "all",
            QuantKind::Exists => "exists",
        };
        let mut inner = scope.clone();

        // Handle tag-set splitting inside `\E m \in msgs : m.type = "2a" /\ ...`
        // or `\A m \in msgs : m.type = "1b" => ...`!
        if bounds.len() == 1
            && bounds[0].pats.len() == 1
            && let BoundPat::Ident(mvar) = &bounds[0].pats[0]
            && let ExprKind::Ident(set_var) = &bounds[0].domain.kind
            && let Some(sv) = self.split_vars.get(set_var).cloned()
        {
            if kind == QuantKind::Exists
                && let Some((tag, rest)) = extract_tag_guard(body, mvar, &sv.tag_field)
                && let Some(bucket) = sv.tags.get(&tag)
            {
                let sm = to_snake(mvar);
                inner.locals.insert(mvar.clone(), sm.clone());
                let combined = if rest.is_empty() {
                    Expr::new(ExprKind::Bool(true), body.span)
                } else {
                    Expr::new(ExprKind::ConjList(rest.into_iter().cloned().collect()), body.span)
                };
                if let Some(sname) = &bucket.struct_name {
                    inner.local_tys.insert(mvar.clone(), Ty::Struct(sname.clone()));
                    let b = self.emit_expr(&combined, &inner, Some(&Ty::Bool));
                    return format!("exists {sm} in self.{} {{ {b} }}", bucket.field_name);
                } else {
                    let b = self.emit_expr(&combined, &inner, Some(&Ty::Bool));
                    return format!("(self.{} && {b})", bucket.field_name);
                }
            }
            if kind == QuantKind::Forall {
                // Distribute conjunction of tag-guarded implications:
                // `\A m \in msgs : (m.type = "1b" => P1) /\ (m.type = "2a" => P2)` ->
                // `(all m in self.msgs_1b { P1 }) && (all m in self.msgs_2a { P2 })`!
                let body_conjs = split_conjuncts(body);
                let mut dist_parts = Vec::new();
                let mut all_tag_guarded = !body_conjs.is_empty();
                for bc in body_conjs {
                    if let ExprKind::Infix(InfixOp::Implies, lhs, rhs) = &bc.kind
                        && let Some((tag, rest)) = extract_tag_guard(lhs, mvar, &sv.tag_field)
                        && let Some(bucket) = sv.tags.get(&tag)
                        && let Some(sname) = &bucket.struct_name
                    {
                        let sm = to_snake(mvar);
                        let mut arm_inner = scope.clone();
                        arm_inner.locals.insert(mvar.clone(), sm.clone());
                        arm_inner.local_tys.insert(mvar.clone(), Ty::Struct(sname.clone()));
                        let rhs_s = self.emit_expr(rhs, &arm_inner, Some(&Ty::Bool));
                        let body_s = if rest.is_empty() {
                            rhs_s
                        } else {
                            let pre = self.emit_expr(
                                &Expr::new(
                                    ExprKind::ConjList(rest.into_iter().cloned().collect()),
                                    lhs.span,
                                ),
                                &arm_inner,
                                Some(&Ty::Bool),
                            );
                            format!("{pre} ==> {rhs_s}")
                        };
                        dist_parts
                            .push(format!("all {sm} in self.{} {{ {body_s} }}", bucket.field_name));
                    } else {
                        all_tag_guarded = false;
                        break;
                    }
                }
                if all_tag_guarded {
                    return dist_parts.join(" && ");
                }
            }
        }

        // A quantified function over 1..k is a sequence if its body uses
        // sequence operations. Carry that choice into the binder and its
        // domain together, so subscripts still address the same positions.
        let bs = if let [bound] = bounds
            && let [pat @ BoundPat::Ident(name)] = bound.pats.as_slice()
            && let ExprKind::FuncSet { domain, codomain } = &bound.domain.kind
            && let ExprKind::Infix(InfixOp::Range, lo, _) = &domain.kind
            && matches!(lo.kind, ExprKind::Int(1))
            && needs_sequence(body, name, self.env)
            && let Some(Ty::Set(elem)) = self.guess_expr_ty(codomain, scope)
        {
            let seq = Ty::Seq(elem);
            let var = bind_pat_typed(pat, &seq, &mut inner);
            let domain = self.emit_expr(&bound.domain, scope, Some(&Ty::Set(Box::new(seq))));
            format!("{var} in {domain}")
        } else {
            self.emit_binders_into(bounds, scope, &mut inner)
        };
        let b = self.emit_expr(body, &inner, Some(&Ty::Bool));
        format!("{kw} {bs} {{ {b} }}")
    }

    // Comparing a set of optional peers with SUBSET Peers requires
    // lifting the finite domain, never adding the absent peer to it.
    fn wrap_subset(
        &self,
        domain: &Expr,
        scope: &Scope,
        element: Option<&Ty>,
        items: String,
    ) -> String {
        if let Some(Ty::Option(inner)) = element
            && let Some(Ty::Set(actual)) = self.guess_expr_ty(domain, scope)
            && *inner == actual
        {
            let item = fresh_local_name("_member", scope);
            return format!("{{ Some({item}) for {item} in ({items}) }}");
        }
        items
    }

    fn emit_set_filter(
        &mut self,
        bound: &QuantBound,
        filter: &Expr,
        scope: &Scope,
        expected: Option<&Ty>,
    ) -> String {
        let mut inner = scope.clone();

        // Fast bijection generator: `{ f \in [S -> S] : \A y \in S : \E x \in S : f[x] = y }`
        // generates only n! bijections instead of n^n total maps (26x+ faster for Quicksort!).
        if bound.pats.len() == 1
            && let BoundPat::Ident(fv) = &bound.pats[0]
            && let ExprKind::FuncSet { domain, codomain } = &bound.domain.kind
            && let ExprKind::Ident(dom_id) = &domain.kind
            && matches!(&codomain.kind, ExprKind::Ident(cd) if cd == dom_id)
            && let ExprKind::Quant { kind: QuantKind::Forall, bounds: qb1, body: b1 } = &filter.kind
            && qb1.len() == 1
            && qb1[0].pats.len() == 1
            && let BoundPat::Ident(yv) = &qb1[0].pats[0]
            && matches!(&qb1[0].domain.kind, ExprKind::Ident(d1) if d1 == dom_id)
            && let ExprKind::Quant { kind: QuantKind::Exists, bounds: qb2, body: b2 } = &b1.kind
            && qb2.len() == 1
            && qb2[0].pats.len() == 1
            && let BoundPat::Ident(xv) = &qb2[0].pats[0]
            && matches!(&qb2[0].domain.kind, ExprKind::Ident(d2) if d2 == dom_id)
            && let ExprKind::Infix(InfixOp::Eq, eq_l, eq_r) = &b2.kind
            && matches!(&eq_l.kind, ExprKind::FuncApply { base, args }
                if args.len() == 1
                    && matches!(&base.kind, ExprKind::Ident(bn) if bn == fv)
                    && matches!(&args[0].kind, ExprKind::Ident(an) if an == xv))
            && matches!(&eq_r.kind, ExprKind::Ident(yn) if yn == yv)
        {
            let elem_ty = match self.guess_expr_ty(domain, scope) {
                Some(Ty::Set(et)) => *et,
                _ => Ty::Int,
            };
            let et_s = elem_ty.render();
            let hname = format!(
                "_bijections_{}",
                to_snake(&et_s).replace(|c: char| !c.is_alphanumeric(), "_")
            );
            if self.extra_helpers.iter().all(|(n, _)| n != &hname) {
                let code = format!(
                    "fn {hname}(_s: Set<{et_s}>, _rem: Set<{et_s}>) -> Set<Map<{et_s}, {et_s}>> {{\n    if _s.is_empty() {{\n        {{ {{ _k -> _k for _k in _s }} }}\n    }} else {{\n        let _x = choose _e in _s {{ true }};\n        {{ _m.update(_x, _y) for _y in _rem, _m in {hname}(_s - {{_x}}, _rem - {{_y}}) }}\n    }}\n}}"
                );
                self.extra_helpers.push((hname.clone(), code));
            }
            let dom_s = self.emit_set_value(domain, scope);
            return format!("{hname}({dom_s}, {dom_s})");
        }

        // Tag-set splitting inside `{m \in msgs : m.type = "1b" /\ m.acc \in Q /\ m.bal = b}`!
        if bound.pats.len() == 1
            && let BoundPat::Ident(mvar) = &bound.pats[0]
            && let ExprKind::Ident(set_var) = &bound.domain.kind
            && let Some(sv) = self.split_vars.get(set_var).cloned()
            && let Some((tag, rest)) = extract_tag_guard(filter, mvar, &sv.tag_field)
            && let Some(bucket) = sv.tags.get(&tag)
            && let Some(sname) = &bucket.struct_name
        {
            let sm = to_snake(mvar);
            inner.locals.insert(mvar.clone(), sm.clone());
            inner.local_tys.insert(mvar.clone(), Ty::Struct(sname.clone()));
            if rest.is_empty() {
                return format!("self.{}", bucket.field_name);
            }
            let cond = self.emit_expr(
                &Expr::new(ExprKind::ConjList(rest.into_iter().cloned().collect()), filter.span),
                &inner,
                Some(&Ty::Bool),
            );
            return format!("{{ {sm} for {sm} in self.{} if {cond} }}", bucket.field_name);
        }

        // If `expected` is `Set<Seq<T>>` and domain is `[1..N -> S]`, emit the domain with `expected`
        // so `[1..N -> S]` lowers to bounded `Set<Seq<T>>` and binds `pat: Seq<T>`!
        if let Some(Ty::Set(elem_ty)) = expected
            && (matches!(elem_ty.as_ref(), Ty::Seq(_))
                && matches!(bound.domain.kind, ExprKind::FuncSet { .. })
                || matches!(elem_ty.as_ref(), Ty::Struct(_))
                    && matches!(bound.domain.kind, ExprKind::RecordSet(_)))
        {
            let d_str = self.emit_expr(&bound.domain, scope, expected);
            let mut bparts = Vec::new();
            for p in &bound.pats {
                let ps = bind_pat_typed(p, elem_ty, &mut inner);
                bparts.push(format!("{ps} in {d_str}"));
            }
            let pat_str = match bound.pats.first() {
                Some(BoundPat::Ident(n)) => {
                    inner.locals.get(n).cloned().unwrap_or_else(|| to_snake(n))
                }
                Some(BoundPat::Tuple(ns)) => {
                    let xs: Vec<_> = ns
                        .iter()
                        .map(|n| inner.locals.get(n).cloned().unwrap_or_else(|| to_snake(n)))
                        .collect();
                    format!("({})", xs.join(", "))
                }
                None => "_".into(),
            };
            let cond = self.emit_expr(filter, &inner, Some(&Ty::Bool));
            return format!("{{ {pat_str} for {} if {cond} }}", bparts.join(", "));
        }

        // Sequence-set filter `{ perm \in [1..Cardinality(S) -> S] : ... }` -> bind `perm: Seq<T>`!
        if bound.pats.len() == 1
            && let BoundPat::Ident(pv) = &bound.pats[0]
            && let ExprKind::FuncSet { domain, codomain } = &bound.domain.kind
            && let ExprKind::Infix(InfixOp::Range, lo, hi) = &domain.kind
            && matches!(lo.kind, ExprKind::Int(1))
            && (matches!(expected, Some(Ty::Set(el)) if matches!(el.as_ref(), Ty::Seq(_)))
                || matches!(
                    &hi.kind,
                    ExprKind::Apply { callee, .. }
                        if matches!(&callee.kind, ExprKind::Ident(f) if matches!(f.as_str(), "Cardinality" | "Len") && self.is_builtin_call(f))
                ))
        {
            let elem_ty = match expected {
                Some(Ty::Set(el)) => match el.as_ref() {
                    Ty::Seq(t) => (**t).clone(),
                    _ => Ty::Int,
                },
                _ => match self.guess_expr_ty(codomain, scope) {
                    Some(Ty::Set(t)) => *t,
                    _ => Ty::Int,
                },
            };
            let seq_ty = Ty::Seq(Box::new(elem_ty));
            let dom_exp = Ty::Set(Box::new(seq_ty.clone()));
            let dom_s = self.emit_expr(&bound.domain, scope, Some(&dom_exp));
            let sp = fresh_local_name(&to_snake(pv), &inner);
            inner.locals.insert(pv.clone(), sp.clone());
            inner.local_tys.insert(pv.clone(), seq_ty);
            let f = self.emit_expr(filter, &inner, Some(&Ty::Bool));
            return format!("{{ {sp} for {sp} in {dom_s} if {f} }}");
        }

        let bs = self.emit_binders_into(std::slice::from_ref(bound), scope, &mut inner);
        let pat_str = match bound.pats.first() {
            Some(BoundPat::Ident(n)) => inner.locals.get(n).cloned().unwrap_or_else(|| to_snake(n)),
            Some(BoundPat::Tuple(ns)) => {
                let xs: Vec<_> = ns
                    .iter()
                    .map(|n| inner.locals.get(n).cloned().unwrap_or_else(|| to_snake(n)))
                    .collect();
                format!("({})", xs.join(", "))
            }
            None => "_".into(),
        };
        let pat_str = if let Some(Ty::Set(et)) = expected
            && let Ty::Set(elem) = &**et
            && let ExprKind::Prefix(PrefixOp::Powerset, domain) = &bound.domain.kind
            && let [BoundPat::Ident(_)] = bound.pats.as_slice()
        {
            self.wrap_subset(domain, &inner, Some(elem), pat_str)
        } else if let Some(Ty::Set(et)) = expected
            && matches!(et.as_ref(), Ty::Seq(_))
            && matches!(bound.domain.kind, ExprKind::Infix(InfixOp::CartProd, _, _))
            && let [BoundPat::Ident(_)] = bound.pats.as_slice()
        {
            let mut factors = Vec::new();
            flatten_cart_prod(&bound.domain, &mut factors);
            let elems = (0..factors.len()).map(|i| format!("{pat_str}.{i}")).collect::<Vec<_>>();
            format!("[{}]", elems.join(", "))
        } else {
            pat_str
        };
        let f = self.emit_expr(filter, &inner, Some(&Ty::Bool));
        format!("{{ {pat_str} for {bs} if {f} }}")
    }

    fn emit_binders_into(
        &mut self,
        bounds: &[QuantBound],
        outer: &Scope,
        inner: &mut Scope,
    ) -> String {
        let mut parts = Vec::new();
        for b in bounds {
            // Optimization: `k \in DOMAIN f` where `f` is a total map over finite key type `K` -> `k: K`!
            if self.opts.optimize
                && let ExprKind::Prefix(PrefixOp::Domain, map_e) = &b.domain.kind
                && let ExprKind::Ident(mname) = &map_e.kind
                && self.env.total_maps.contains(mname)
                && let Some(Ty::Map(kty, _)) = self.env.vars.get(mname)
                && kty.is_finite_type(self.env)
            {
                for p in &b.pats {
                    let ps = bind_pat_typed(p, kty, inner);
                    parts.push(format!("{ps}: {}", kty.render()));
                }
                continue;
            }

            // If domain is a finite Spock type name (e.g. `rm \in RM`, `i \in Node`), emit `rm: RM`!
            if let ExprKind::Ident(dn) = &b.domain.kind
                && let Some(ty) = self.env.set_def_types.get(dn)
                && self.can_enumerate_named_type(dn, ty)
            {
                for p in &b.pats {
                    let ps = bind_pat_typed(p, ty, inner);
                    parts.push(format!("{ps}: {}", ty.render()));
                }
                continue;
            }

            let dom_ty = self.guess_expr_ty(&b.domain, outer);
            let elem_ty = match dom_ty {
                Some(Ty::Set(e)) => Some(*e),
                Some(Ty::Option(inner)) => match inner.as_ref() {
                    Ty::Sum(sn) => self.env.sums.get(sn).and_then(|sd| {
                        sd.variants.iter().find_map(|(_, vt)| match vt {
                            Ty::Set(e) => Some((**e).clone()),
                            _ => None,
                        })
                    }),
                    _ => None,
                },
                _ => None,
            };
            let d_str = self.emit_set_value(&b.domain, outer);
            for p in &b.pats {
                let ps = if let Some(et) = &elem_ty {
                    bind_pat_typed(p, et, inner)
                } else {
                    bind_pat_into(p, inner)
                };
                parts.push(format!("{ps} in {d_str}"));
            }
        }
        parts.join(", ")
    }

    // A bare sentinel `None` in a record field needs the field's option type,
    // because the literal itself carries no type for inference.
    fn typed_field_value(&mut self, val: &Expr, scope: &Scope, fty: &Ty) -> String {
        let vs = self.emit_expr(val, scope, Some(fty));
        if vs == "None"
            && let Ty::Option(inner) = fty
            && !matches!(inner.as_ref(), Ty::Unknown(_) | Ty::Var(_))
        {
            return format!("{{ let _none: {} = None; _none }}", fty.render());
        }
        vs
    }

    fn emit_record_lit(
        &mut self,
        fields: &[(String, Expr)],
        scope: &Scope,
        expected: Option<&Ty>,
    ) -> String {
        // A TLA+ record is a function over the original field *strings*.
        // When the surrounding operator or state expects a map, preserve
        // these labels rather than normalizing them into struct fields.
        if let Some(Ty::Map(key, value)) = expected
            && matches!(**key, Ty::Str | Ty::Enum(_))
            && !fields.is_empty()
        {
            let mut seen = HashSet::new();
            let mut pairs = Vec::with_capacity(fields.len());
            for (label, expr) in fields {
                if !seen.insert(label) {
                    return self.unresolved_expr(format!("duplicate record field {label}"));
                }
                let key_expr = Expr::new(ExprKind::Str(label.clone()), expr.span);
                let k = self.emit_expr(&key_expr, scope, Some(key));
                let v = self.emit_expr(expr, scope, Some(value));
                pairs.push(format!("{k} -> {v}"));
            }
            return format!("{{{}}}", pairs.join(", "));
        }
        if let Some((te, variant)) = self.env.match_tagged_record(fields) {
            let ctor = self.env.format_ctor(&te.name, &variant.ctor_name);
            if variant.fields.is_empty() {
                return ctor;
            }
            let fstrs: Vec<String> = variant
                .fields
                .iter()
                .filter_map(|(fname, fty)| {
                    let (_, val) = fields.iter().find(|(k, _)| k == fname)?;
                    let sp_f = to_snake(fname);
                    let vs = self.typed_field_value(val, scope, fty);
                    Some(if vs == sp_f { sp_f } else { format!("{sp_f}: {vs}") })
                })
                .collect();
            return format!("{ctor} {{ {} }}", fstrs.join(", "));
        }
        if let Some(sd) = self.env.match_struct_typed(fields, expected) {
            let fstrs: Vec<String> = sd
                .fields
                .iter()
                .filter_map(|(fname, fty)| {
                    let (_, val) = fields.iter().find(|(k, _)| k == fname)?;
                    let sp_f = to_snake(fname);
                    let vs = self.typed_field_value(val, scope, fty);
                    Some(if vs == sp_f { sp_f } else { format!("{sp_f}: {vs}") })
                })
                .collect();
            return format!("{} {{ {} }}", sd.name, fstrs.join(", "));
        }
        let fs: Vec<String> = fields
            .iter()
            .map(|(k, v)| format!("{}: {}", to_snake(k), self.emit_expr(v, scope, None)))
            .collect();
        format!("/* TODO: struct */ {{ {} }}", fs.join(", "))
    }

    fn constant_overwrite(&self, first: &ExceptUpdate, last: &ExceptUpdate, scope: &Scope) -> bool {
        let constant = |value: &Expr| match &value.kind {
            ExprKind::Int(_) | ExprKind::Str(_) | ExprKind::Bool(_) => true,
            ExprKind::Ident(n) if !scope.locals.contains_key(n) => self
                .env
                .consts
                .get(n)
                .is_some_and(|c| matches!(c.ty, Ty::Atom(_)) && c.model_value.is_some()),
            _ => false,
        };
        let same_key = |a: &Expr, b: &Expr| match (&a.kind, &b.kind) {
            (ExprKind::Ident(x), ExprKind::Ident(y)) => x == y && constant(a),
            (ExprKind::Int(x), ExprKind::Int(y)) => x == y,
            (ExprKind::Str(x), ExprKind::Str(y)) => x == y,
            (ExprKind::Bool(x), ExprKind::Bool(y)) => x == y,
            _ => false,
        };
        constant(&first.value)
            && constant(&last.value)
            && !first.path.is_empty()
            && first.path.len() == last.path.len()
            && first.path.iter().zip(&last.path).all(|pair| match pair {
                (ExceptStep::Index(a), ExceptStep::Index(b)) => {
                    a.len() == b.len() && a.iter().zip(b).all(|(x, y)| same_key(x, y))
                }
                (ExceptStep::Field(a), ExceptStep::Field(b)) => a == b,
                _ => false,
            })
    }

    fn emit_except(
        &mut self,
        base: &Expr,
        updates: &[ExceptUpdate],
        scope: &Scope,
        expected: Option<&Ty>,
    ) -> String {
        // A second constant write to the same path erases the first.
        // The temporary value can belong to a different atom carrier.
        // Restrict keys and both replacements to total values: no @,
        // partial expression, or observable evaluation can be discarded.
        if let ExprKind::Except { base: original, updates: prior } = &base.kind
            && let ([first], [last]) = (prior.as_slice(), updates)
            && matches!(self.guess_expr_ty(original, scope), Some(Ty::Map(_, _)))
            && self.constant_overwrite(first, last, scope)
        {
            return self.emit_except(original, updates, scope, expected);
        }
        let mut base_ty = expected.cloned().or_else(|| self.guess_expr_ty(base, scope));
        // Special case: `[te_val EXCEPT !.tag = "Other", ...]` where `base` is a `TaggedEnum`
        // (e.g. `opQ[proc][idx].req: Request`) and updating its tag field turns it into a
        // `Struct` (e.g. `FreeRegValue { adr, val, op: Op::Free }`, optionally wrapped in `Sum`)!
        if let Some(Ty::TaggedEnum(tn)) = self.guess_expr_ty(base, scope)
            && let Some(te) = self.env.tagged_enums.get(&tn).cloned()
            && updates
                .iter()
                .all(|u| u.path.len() == 1 && matches!(u.path[0], ExceptStep::Field(_)))
            && updates
                .iter()
                .any(|u| matches!(&u.path[0], ExceptStep::Field(f) if f == &te.tag_field))
        {
            let target_struct: Option<(String, Option<String>)> = match expected {
                Some(Ty::Struct(stn)) => Some((stn.clone(), None)),
                Some(Ty::Sum(sn)) => self.env.sums.get(sn).and_then(|sdef| {
                    sdef.variants.iter().find_map(|(c, vt)| {
                        if let Ty::Struct(stn) = vt {
                            Some((stn.clone(), Some(self.env.format_ctor(sn, c))))
                        } else {
                            None
                        }
                    })
                }),
                _ => None,
            };
            if let Some((stn, wrap_fq)) = target_struct
                && let Some(sd) = self.env.structs.get(&stn).cloned()
            {
                let raw_b = self.emit_expr(base, scope, None);
                let mut arms = Vec::new();
                for v in &te.variants {
                    let ctor = self.env.format_ctor(&te.name, &v.ctor_name);
                    let pat_fields: Vec<String> =
                        v.fields.iter().map(|(f, _)| to_snake(f)).collect();
                    let pat = if pat_fields.is_empty() {
                        ctor
                    } else {
                        format!("{ctor} {{ {} }}", pat_fields.join(", "))
                    };
                    let mut inits = Vec::new();
                    for (sf, sft) in &sd.fields {
                        let sp_sf = to_snake(sf);
                        if let Some(u) = updates
                            .iter()
                            .find(|u| matches!(&u.path[0], ExceptStep::Field(f) if f == sf))
                        {
                            let vs = self.emit_expr(&u.value, scope, Some(sft));
                            inits.push(format!("{sp_sf}: {vs}"));
                        } else if v.fields.iter().any(|(vf, _)| vf == sf) {
                            inits.push(sp_sf);
                        }
                    }
                    let mut body = format!("{stn} {{ {} }}", inits.join(", "));
                    if let Some(ref fq) = wrap_fq {
                        body = format!("{fq} {{ val: {body} }}");
                    }
                    arms.push(format!("{pat} => {body}"));
                }
                return format!("(match {raw_b} {{ {} }})", arms.join(", "));
            }
        }
        // If `base_ty` is a `Ty::Sum(sn)` and updates touch struct fields of one of its variants
        // (e.g. `[regFile[proc][reg] EXCEPT !.val = val]` where `RegValueVal` wraps `FreeRegValue`),
        // unwrap the sum variant, update the struct, and re-wrap into the sum variant!
        let mut sum_rewrap: Option<(String, String, String)> = None;
        if let Some(Ty::Sum(sn)) = &base_ty {
            let upd_fields: Vec<&str> = updates
                .iter()
                .filter_map(|u| match u.path.first() {
                    Some(ExceptStep::Field(f)) => Some(f.as_str()),
                    _ => None,
                })
                .collect();
            if !upd_fields.is_empty()
                && let Some(sum_def) = self.env.sums.get(sn)
            {
                // A field can occur on several wire layouts. Only unwrap a
                // unique owner here. Otherwise apply_except_path dispatches on
                // the actual value and retains its constructor and other fields.
                let mut owners = sum_def.variants.iter().filter_map(|(c, vt)| {
                    if let Ty::Struct(stn) = vt
                        && let Some(sd) = self.env.structs.get(stn)
                        && upd_fields.iter().all(|uf| sd.fields.iter().any(|(k, _)| k == uf))
                    {
                        Some((c.clone(), stn.clone()))
                    } else {
                        None
                    }
                });
                if let Some((ctor, st_name)) = owners.next()
                    && owners.next().is_none()
                {
                    let fq = self.env.format_ctor(sn, &ctor);
                    sum_rewrap = Some((fq, st_name.clone(), sn.clone()));
                    base_ty = Some(Ty::Struct(st_name));
                }
            }
        }
        // If `base_ty` is still unknown and updates touch record fields, infer the struct from
        // the updated field names (or `base`'s RecordLit fields)!
        // An optional record retains its concrete field types through
        // EXCEPT. A LET binding may have no expected type at this point.
        let optional_source = self.guess_expr_ty(base, scope).and_then(|ty| match ty {
            Ty::Option(inner) if matches!(*inner, Ty::Struct(_)) => Some(*inner),
            _ => None,
        });
        let option_rewrap = matches!(expected, Some(Ty::Option(inner)) if matches!(inner.as_ref(), Ty::Struct(_)))
            || (optional_source.is_some() && !matches!(expected, Some(Ty::Struct(_))));
        if let Some(record) = &optional_source {
            base_ty = Some(record.clone());
        }
        if !matches!(base_ty, Some(Ty::Struct(_) | Ty::TaggedEnum(_) | Ty::Sum(_))) {
            let upd_fields: Vec<&str> = updates
                .iter()
                .filter_map(|u| match u.path.first() {
                    Some(ExceptStep::Field(f)) => Some(f.as_str()),
                    _ => None,
                })
                .collect();
            if !upd_fields.is_empty() {
                if let ExprKind::RecordLit(rfs) = &base.kind
                    && let Some(sd) = self.env.match_struct(rfs)
                {
                    base_ty = Some(Ty::Struct(sd.name.clone()));
                } else if let Some(sd) =
                    self.env.structs.values().find(|sd| {
                        upd_fields.iter().all(|uf| sd.fields.iter().any(|(k, _)| k == uf))
                    })
                {
                    base_ty = Some(Ty::Struct(sd.name.clone()));
                }
            }
        }
        let base_str = if let Some(record) = optional_source {
            let raw = self.emit_expr(base, scope, None);
            let absent = missing_field_value(&record);
            format!("(match {raw} {{ Some(_record) => _record, None => {absent} }})")
        } else if let Some((ref fq, ref st_name, _)) = sum_rewrap {
            let raw_b = self.emit_expr(base, scope, None);
            format!(
                "(match {raw_b} {{ {fq} {{ val }} => val, _ => {} }})",
                missing_field_value(&Ty::Struct(st_name.clone()))
            )
        } else {
            self.emit_expr(base, scope, base_ty.as_ref().or(expected))
        };

        // Single- or multi-field update on a `TaggedEnum` (`[tkn EXCEPT !.q = ..., !.color = ...]`):
        // match the variant carrying those fields and reconstruct it with updated field values!
        if let Some(Ty::TaggedEnum(te_name)) = &base_ty
            && updates
                .iter()
                .all(|u| u.path.len() == 1 && matches!(u.path[0], ExceptStep::Field(_)))
            && let Some(te) = self.env.tagged_enums.get(te_name)
        {
            let upd_map: HashMap<&str, &Expr> = updates
                .iter()
                .filter_map(|u| match &u.path[0] {
                    ExceptStep::Field(f) => Some((f.as_str(), &u.value)),
                    _ => None,
                })
                .collect();
            if let Some(v) = te
                .variants
                .iter()
                .find(|v| upd_map.keys().all(|uf| v.fields.iter().any(|(k, _)| k == uf)))
            {
                let fq = self.env.format_ctor(&te.name, &v.ctor_name);
                let pat_fields: Vec<String> = v.fields.iter().map(|(k, _)| to_snake(k)).collect();
                let new_fields: Vec<String> = v
                    .fields
                    .iter()
                    .map(|(k, ft)| {
                        let sp_f = to_snake(k);
                        if let Some(val_expr) = upd_map.get(k.as_str()) {
                            let mut inner_scope = scope.clone();
                            inner_scope.at_expr = Some(sp_f.clone());
                            inner_scope.at_ty = Some(ft.clone());
                            let val = self.emit_expr(val_expr, &inner_scope, Some(ft));
                            format!("{sp_f}: {val}")
                        } else {
                            sp_f
                        }
                    })
                    .collect();
                return format!(
                    "(match {base_str} {{ {fq} {{ {} }} => {fq} {{ {} }}, _ => {base_str} }})",
                    pat_fields.join(", "),
                    new_fields.join(", "),
                );
            }
        }

        // Optimization: merge multi-field struct updates `[r EXCEPT !.a = e1, !.b = e2]`
        // into a single `Struct { ..r, a: e1, b: e2 }`!
        if let Some(Ty::Struct(sname)) = &base_ty
            && updates.len() >= 2
            && updates
                .iter()
                .all(|u| u.path.len() == 1 && matches!(u.path[0], ExceptStep::Field(_)))
        {
            let mut field_assigns = Vec::new();
            for upd in updates {
                let ExceptStep::Field(f) = &upd.path[0] else { unreachable!() };
                let sp_f = to_snake(f);
                let fty = self
                    .env
                    .structs
                    .get(sname)
                    .and_then(|sd| sd.fields.iter().find(|(k, _)| k == f))
                    .map(|(_, t)| t.clone());
                // EXCEPT updates only keys in the original function domain.
                if fty.is_none() && self.env.structs.contains_key(sname) {
                    continue;
                }
                let mut inner_scope = scope.clone();
                inner_scope.at_expr = Some(format!("{base_str}.{sp_f}"));
                inner_scope.at_ty = fty.clone();
                let val = self.emit_expr(&upd.value, &inner_scope, fty.as_ref());
                field_assigns.push(format!("{sp_f}: {val}"));
            }
            let updated = if field_assigns.is_empty() {
                base_str
            } else {
                self.spread_struct(sname, &base_str, &field_assigns, scope)
            };
            return if let Some((fq, _, _)) = sum_rewrap {
                format!("{fq} {{ val: {updated} }}")
            } else if option_rewrap {
                format!("Some({updated})")
            } else {
                updated
            };
        }

        let mut cur = base_str;
        // Linearize multi-update `EXCEPT` chains (`[f EXCEPT ![p].a = ..., ![p].b = ...]`)
        // via sequential `let _ex_i = ...;` bindings to avoid O(2^k) nested expression blowup
        // (e.g. shrinks MultiPaxos_MC from 57,828 lines to ~450 lines!).
        if updates.len() >= 2 {
            let mut stmts = Vec::new();
            let mut cur_var = cur;
            let mut tmp_scope = scope.clone();
            for (ui, upd) in updates.iter().enumerate() {
                let next_expr = self.apply_except_path(
                    &cur_var,
                    base_ty.as_ref(),
                    &upd.path,
                    &upd.value,
                    &tmp_scope,
                );
                if ui + 1 < updates.len() {
                    let tmp = fresh_local_name(&format!("_ex_{ui}"), &tmp_scope);
                    tmp_scope.locals.insert(tmp.clone(), tmp.clone());
                    stmts.push(format!("let {tmp} = {next_expr};"));
                    cur_var = tmp;
                } else {
                    cur_var = next_expr;
                }
            }
            cur = format!("{{ {} {cur_var} }}", stmts.join(" "));
        } else {
            for upd in updates {
                cur = self.apply_except_path(&cur, base_ty.as_ref(), &upd.path, &upd.value, scope);
            }
        }
        if let Some((fq, _, _)) = sum_rewrap {
            format!("{fq} {{ val: {cur} }}")
        } else if option_rewrap {
            format!("Some({cur})")
        } else {
            cur
        }
    }

    // A record update `S { ..base, f: v }` needs `base` to be a place
    // expression. A computed base (a `match` or `if` expression) must be
    // bound to a local first, because the update syntax rejects `..(...)`.
    fn spread_struct(&self, name: &str, base: &str, assigns: &[String], scope: &Scope) -> String {
        let simple = !base.is_empty()
            && base
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.' | b'[' | b']'));
        if simple {
            format!("{name} {{ ..{base}, {} }}", assigns.join(", "))
        } else {
            let local = fresh_local_name("_upd_base", scope);
            format!("{{ let {local} = {base}; {name} {{ ..{local}, {} }} }}", assigns.join(", "))
        }
    }

    fn apply_except_path(
        &mut self,
        base_str: &str,
        base_ty: Option<&Ty>,
        path: &[ExceptStep],
        val_expr: &Expr,
        scope: &Scope,
    ) -> String {
        let Some((first, rest)) = path.split_first() else {
            return self.emit_expr(val_expr, scope, base_ty);
        };
        // A path can descend into an optional record stored at a map key.
        // Demand the record only after checking the containing key exists.
        if let Some(Ty::Option(inner)) = base_ty
            && matches!(inner.as_ref(), Ty::Struct(_))
        {
            let record = fresh_local_name("_record", scope);
            let mut child = scope.clone();
            child.locals.insert(record.clone(), record.clone());
            let updated = self.apply_except_path(&record, Some(inner), path, val_expr, &child);
            let absent = missing_field_value(inner);
            return format!(
                "Some(match {base_str} {{ Some({record}) => {updated}, None => {absent} }})"
            );
        }
        match first {
            ExceptStep::Index(args)
                if args.len() == 1
                    && matches!(&args[0].kind, ExprKind::Str(_))
                    && matches!(base_ty, Some(Ty::Struct(_))) =>
            {
                let ExprKind::Str(f) = &args[0].kind else { unreachable!() };
                let Some(Ty::Struct(sn)) = base_ty else { unreachable!() };
                let sp_f = to_snake(f);
                let fty = self
                    .env
                    .structs
                    .get(sn)
                    .and_then(|sd| sd.fields.iter().find(|(k, _)| k == f))
                    .map(|(_, t)| t.clone());
                let cur_field = format!("{base_str}.{sp_f}");
                let mut inner_scope = scope.clone();
                inner_scope.at_expr = Some(cur_field.clone());
                inner_scope.at_ty = fty.clone();
                let new_val = if rest.is_empty() {
                    self.emit_expr(val_expr, &inner_scope, fty.as_ref())
                } else {
                    self.apply_except_path(&cur_field, fty.as_ref(), rest, val_expr, &inner_scope)
                };
                self.spread_struct(sn, base_str, &[format!("{sp_f}: {new_val}")], scope)
            }
            // A computed string indexes a record in TLA+. Bind both operands
            // once and evaluate the update only on the selected field. A key
            // outside DOMAIN is a no-op, even when the RHS would fail.
            ExceptStep::Index(args)
                if let Some(Ty::Struct(sn)) = base_ty
                    && let [arg] = args.as_slice()
                    && let Some(sd) = self.env.structs.get(sn)
                    && sd.projected_type().is_some() =>
            {
                let src = fresh_local_name("_ex_record", scope);
                let key = fresh_local_name("_ex_field", scope);
                let key_expr = self.emit_expr(arg, scope, Some(&Ty::Str));
                let mut inner = scope.clone();
                inner.reserved_locals.extend([src.clone(), key.clone()]);
                let mut result = src.clone();
                for (field, ty) in sd.fields.iter().rev() {
                    let sp = to_snake(field);
                    let at = format!("{src}.{sp}");
                    inner.at_expr = Some(at.clone());
                    inner.at_ty = Some(ty.clone());
                    let value = self.apply_except_path(&at, Some(ty), rest, val_expr, &inner);
                    result = format!(
                        "if {key} == {field:?} {{ {sn} {{ ..{src}, {sp}: {value} }} }} else {{ {result} }}"
                    );
                }
                format!("{{ let {src} = {base_str}; let {key} = {key_expr}; {result} }}")
            }
            // Spock represents fixed-length TLA+ tuples by positional fields.
            ExceptStep::Index(args)
                if let Some(Ty::Tuple(fields)) = base_ty
                    && let [arg] = args.as_slice()
                    && let ExprKind::Int(pos) = arg.kind =>
            {
                if pos < 1 || pos as u64 > fields.len() as u64 {
                    return base_str.to_owned();
                }
                let i = pos as usize - 1;
                let src = fresh_local_name("_ex_tuple", scope);
                let mut values: Vec<_> = (0..fields.len()).map(|j| format!("{src}.{j}")).collect();
                let mut inner = scope.clone();
                inner.locals.insert(src.clone(), src.clone());
                inner.at_expr = Some(values[i].clone());
                inner.at_ty = Some(fields[i].clone());
                values[i] =
                    self.apply_except_path(&values[i], Some(&fields[i]), rest, val_expr, &inner);
                format!("{{ let {src} = {base_str}; ({}) }}", values.join(", "))
            }
            // A computed key can select any field of a homogeneous tuple.
            // Bind the source, key and replacement once. A missing key must
            // not evaluate the RHS, even for a nested EXCEPT path.
            ExceptStep::Index(args)
                if let Some(Ty::Tuple(fields)) = base_ty
                    && let [arg] = args.as_slice()
                    && let Some(ty) = fields.first()
                    && fields.iter().all(|field| field == ty) =>
            {
                let mut inner = scope.clone();
                let src = fresh_local_name("_ex_tuple", &inner);
                let key = fresh_local_name("_ex_index", &inner);
                let new = fresh_local_name("_ex_value", &inner);
                inner.reserved_locals.extend([src.clone(), key.clone(), new.clone()]);
                let key_expr = self.emit_expr(arg, scope, Some(&Ty::Int));
                let fields = (0..fields.len()).map(|i| format!("{src}.{i}")).collect::<Vec<_>>();
                let at = format!("[{}][{key} - 1]", fields.join(", "));
                inner.at_expr = Some(at.clone());
                inner.at_ty = Some(ty.clone());
                let replacement = self.apply_except_path(&at, Some(ty), rest, val_expr, &inner);
                let result = fields
                    .iter()
                    .enumerate()
                    .map(|(i, old)| format!("if {key} == {} {{ {new} }} else {{ {old} }}", i + 1))
                    .collect::<Vec<_>>()
                    .join(", ");
                format!(
                    "{{ let {src} = {base_str}; let {key} = {key_expr}; \
                       if 1 <= {key} && {key} <= {} {{ let {new} = {replacement}; ({result}) }} \
                       else {{ {src} }} }}",
                    fields.len()
                )
            }
            ExceptStep::Index(args) => {
                let is_seq = matches!(base_ty, Some(Ty::Seq(_)));
                let elem_ty = match base_ty {
                    Some(Ty::Map(_, v)) => Some(v.as_ref()),
                    Some(Ty::Seq(t)) => Some(t.as_ref()),
                    _ => None,
                };
                let key_ty = match base_ty {
                    Some(Ty::Map(k, _)) => Some(k.as_ref()),
                    _ => None,
                };
                let key_str = if args.len() == 1 {
                    self.emit_expr(&args[0], scope, key_ty)
                } else {
                    let ps: Vec<String> = args
                        .iter()
                        .enumerate()
                        .map(|(i, a)| {
                            let exp_i = match key_ty {
                                Some(Ty::Tuple(ts)) => ts.get(i),
                                _ => None,
                            };
                            self.emit_expr(a, scope, exp_i)
                        })
                        .collect();
                    format!("({})", ps.join(", "))
                };
                // Unlike Map::update, TLA+ EXCEPT never inserts a key. A missing
                // path also skips its RHS, including any reference to @.
                let mut inner_scope = scope.clone();
                let src = fresh_local_name("_ex_src", scope);
                let key = fresh_local_name("_ex_key", scope);
                inner_scope.locals.insert(src.clone(), src.clone());
                inner_scope.locals.insert(key.clone(), key.clone());
                let (valid, index) = if is_seq {
                    // Check the original one-based index before subtracting.
                    (format!("1 <= {key} && {key} <= {src}.len()"), format!("{key} - 1"))
                } else {
                    (format!("{src}.contains_key({key})"), key.clone())
                };
                let indexed = format!("{src}[{index}]");
                inner_scope.at_expr = Some(indexed.clone());
                inner_scope.at_ty = elem_ty.cloned();
                let new_val = if rest.is_empty() {
                    self.emit_expr(val_expr, &inner_scope, elem_ty)
                } else {
                    self.apply_except_path(&indexed, elem_ty, rest, val_expr, &inner_scope)
                };
                format!(
                    "{{ let {src} = {base_str}; let {key} = {key_str}; if {valid} {{ {src}.update({index}, {new_val}) }} else {{ {src} }} }}"
                )
            }
            ExceptStep::Field(f) => {
                // TLA+ writes `r.foo` for `r["foo"]`, including on a function
                // over string/enum keys (`[keyValueStores EXCEPT !.coloA[...]]`).
                // Translate the field step into the equivalent index step so
                // the map update is emitted instead of a struct literal.
                if let Some(Ty::Map(key, _)) = base_ty
                    && matches!(**key, Ty::Str | Ty::Enum(_))
                {
                    let step =
                        ExceptStep::Index(vec![Expr::new(ExprKind::Str(f.clone()), val_expr.span)]);
                    let mut path = vec![step];
                    path.extend(rest.iter().cloned());
                    return self.apply_except_path(base_str, base_ty, &path, val_expr, scope);
                }
                let sp_f = to_snake(f);
                // If `base_ty` is a `Ty::Sum(sum_n)` wrapping a struct that owns field `f`,
                // unwrap the sum variant, update the struct, and wrap back into the sum variant!
                let sum_rewrap: Option<String> = None;
                let eff_base = base_str.to_string();
                let (sname, fty) = match base_ty {
                    Some(Ty::Struct(sn)) => {
                        let ft = self
                            .env
                            .structs
                            .get(sn)
                            .and_then(|sd| sd.fields.iter().find(|(k, _)| k == f))
                            .map(|(_, t)| t.clone());
                        if ft.is_none() && self.env.structs.contains_key(sn) {
                            return base_str.to_string();
                        }
                        (sn.clone(), ft)
                    }
                    Some(Ty::TaggedEnum(tn)) => {
                        if let Some(te) = self.env.tagged_enums.get(tn).cloned() {
                            let mut arms = Vec::new();
                            for v in &te.variants {
                                let ctor = self.env.format_ctor(&te.name, &v.ctor_name);
                                if let Some((_, fty)) = v.fields.iter().find(|(k, _)| k == f) {
                                    let pat_fields: Vec<String> = v
                                        .fields
                                        .iter()
                                        .map(|(k, _)| format!("_te_{}", to_snake(k)))
                                        .collect();
                                    let pat = format!(
                                        "{ctor} {{ {} }}",
                                        v.fields
                                            .iter()
                                            .zip(&pat_fields)
                                            .map(|((k, _), b)| format!("{}: {b}", to_snake(k)))
                                            .collect::<Vec<_>>()
                                            .join(", ")
                                    );
                                    let accessed = format!("_te_{sp_f}");
                                    let mut inner_scope = scope.clone();
                                    inner_scope.at_expr = Some(accessed.clone());
                                    inner_scope.at_ty = Some(fty.clone());
                                    let new_val = if rest.is_empty() {
                                        self.emit_expr(val_expr, &inner_scope, Some(fty))
                                    } else {
                                        self.apply_except_path(
                                            &accessed,
                                            Some(fty),
                                            rest,
                                            val_expr,
                                            &inner_scope,
                                        )
                                    };
                                    let body_fields: Vec<String> = v
                                        .fields
                                        .iter()
                                        .zip(&pat_fields)
                                        .map(|((k, _), b)| {
                                            let sk = to_snake(k);
                                            if k == f {
                                                format!("{sk}: {new_val}")
                                            } else {
                                                format!("{sk}: {b}")
                                            }
                                        })
                                        .collect();
                                    arms.push(format!(
                                        "{pat} => {ctor} {{ {} }}",
                                        body_fields.join(", ")
                                    ));
                                } else {
                                    let pat = if v.fields.is_empty() {
                                        ctor.clone()
                                    } else {
                                        format!("{ctor} {{ .. }}")
                                    };
                                    arms.push(format!("{pat} => {base_str}"));
                                }
                            }
                            return format!("(match {base_str} {{ {} }})", arms.join(", "));
                        }
                        ("/* TODO: Struct */".into(), None)
                    }
                    Some(Ty::Sum(sum_n)) => {
                        if let Some(sum_def) = self.env.sums.get(sum_n).cloned() {
                            let mut arms = Vec::new();
                            for (ctor, vt) in &sum_def.variants {
                                let fq = self.env.format_ctor(sum_n, ctor);
                                let has_field = match vt {
                                    Ty::Struct(stn) => self
                                        .env
                                        .structs
                                        .get(stn)
                                        .is_some_and(|sd| sd.fields.iter().any(|(k, _)| k == f)),
                                    Ty::TaggedEnum(tn) => {
                                        self.env.tagged_enums.get(tn).is_some_and(|te| {
                                            f == &te.tag_field
                                                || te
                                                    .variants
                                                    .iter()
                                                    .any(|v| v.fields.iter().any(|(k, _)| k == f))
                                        })
                                    }
                                    _ => false,
                                };
                                if has_field {
                                    // If updating a TaggedEnum's tag field inside a Sum that also has
                                    // a Struct variant owning that tag field (e.g. `RegValueVal` updating
                                    // `Request`'s `.op = "Free"` -> `VFreeRegValue { val: FreeRegValue { ... } }`):
                                    if let Ty::TaggedEnum(tn) = vt
                                        && rest.is_empty()
                                        && let Some(te) = self.env.tagged_enums.get(tn).cloned()
                                        && f == &te.tag_field
                                        && let Some((st_ctor, st_name, st_fields)) =
                                            sum_def.variants.iter().find_map(|(sc, svt)| {
                                                if let Ty::Struct(stn) = svt
                                                    && let Some(sd) = self.env.structs.get(stn)
                                                    && sd.fields.iter().any(|(k, _)| k == f)
                                                {
                                                    Some((
                                                        sc.clone(),
                                                        stn.clone(),
                                                        sd.fields.clone(),
                                                    ))
                                                } else {
                                                    None
                                                }
                                            })
                                    {
                                        let st_fq = self.env.format_ctor(sum_n, &st_ctor);
                                        let mut te_arms = Vec::new();
                                        for v in &te.variants {
                                            let vc = self.env.format_ctor(&te.name, &v.ctor_name);
                                            let pfs: Vec<String> =
                                                v.fields.iter().map(|(k, _)| to_snake(k)).collect();
                                            let pat = if pfs.is_empty() {
                                                vc
                                            } else {
                                                format!("{vc} {{ {} }}", pfs.join(", "))
                                            };
                                            let mut inits = Vec::new();
                                            for (sf, sft) in &st_fields {
                                                let sp_sf = to_snake(sf);
                                                if sf == f {
                                                    let vs =
                                                        self.emit_expr(val_expr, scope, Some(sft));
                                                    inits.push(format!("{sp_sf}: {vs}"));
                                                } else if v.fields.iter().any(|(vf, _)| vf == sf) {
                                                    inits.push(sp_sf);
                                                }
                                            }
                                            te_arms.push(format!(
                                                "{pat} => {st_name} {{ {} }}",
                                                inits.join(", ")
                                            ));
                                        }
                                        arms.push(format!(
                                            "{fq} {{ val: _sv }} => {st_fq} {{ val: (match _sv {{ {} }}) }}",
                                            te_arms.join(", ")
                                        ));
                                    } else {
                                        let updated = self.apply_except_path(
                                            "_sv",
                                            Some(vt),
                                            path,
                                            val_expr,
                                            scope,
                                        );
                                        arms.push(format!(
                                            "{fq} {{ val: _sv }} => {fq} {{ val: {updated} }}"
                                        ));
                                    }
                                } else {
                                    arms.push(format!("{fq} {{ .. }} => {base_str}"));
                                }
                            }
                            return format!("(match {base_str} {{ {} }})", arms.join(", "));
                        }
                        ("/* TODO: Struct */".into(), None)
                    }
                    _ => {
                        // Fallback: find a struct in `self.env.structs` that owns field `f`!
                        if let Some(sd) = self
                            .env
                            .structs
                            .values()
                            .find(|sd| sd.fields.iter().any(|(k, _)| k == f))
                        {
                            let ft = sd.fields.iter().find(|(k, _)| k == f).map(|(_, t)| t.clone());
                            (sd.name.clone(), ft)
                        } else {
                            ("/* TODO: Struct */".into(), None)
                        }
                    }
                };
                let accessed = format!("{eff_base}.{sp_f}");
                let mut inner_scope = scope.clone();
                inner_scope.at_expr = Some(accessed.clone());
                inner_scope.at_ty = fty.clone();
                let new_val = if rest.is_empty() {
                    self.emit_expr(val_expr, &inner_scope, fty.as_ref())
                } else {
                    self.apply_except_path(&accessed, fty.as_ref(), rest, val_expr, &inner_scope)
                };
                let updated = format!("{sname} {{ ..{eff_base}, {sp_f}: {new_val} }}");
                if let Some(fq) = sum_rewrap {
                    format!("{fq} {{ val: {updated} }}")
                } else {
                    updated
                }
            }
        }
    }

    fn emit_seq_index(&mut self, expr: &Expr, scope: &Scope) -> String {
        if let ExprKind::Int(n) = expr.kind {
            return (n - 1).to_string();
        }
        let s = self.emit_expr(expr, scope, Some(&Ty::Int));
        format!("{s} - 1")
    }

    /// If `dom` represents a `1..=N` integer range (either `1..N`, `DOMAIN seq`, or an alias /
    /// zero-arg `OpDef` whose definition is `1..N`), return the Spock expression for `N`.
    fn try_seq_upper_bound(&mut self, dom: &Expr, scope: &Scope) -> Option<String> {
        match &dom.kind {
            ExprKind::Infix(InfixOp::Range, lo, hi) if matches!(lo.kind, ExprKind::Int(1)) => {
                Some(self.emit_expr(hi, scope, Some(&Ty::Int)))
            }
            ExprKind::Prefix(PrefixOp::Domain, inner) => match self.guess_expr_ty(inner, scope) {
                Some(Ty::Seq(_)) => {
                    let s = self.emit_expr(inner, scope, None);
                    Some(format!("{}.len()", wrap_recv(&s, inner)))
                }
                Some(Ty::Map(k, _))
                    if matches!(
                        k.as_ref(),
                        Ty::Int | Ty::Nat | Ty::Range { .. } | Ty::Alias(_)
                    ) =>
                {
                    let s = self.emit_expr(inner, scope, None);
                    Some(format!("{}.len()", wrap_recv(&s, inner)))
                }
                _ => None,
            },
            ExprKind::Ident(name) => {
                if let Some(Ty::Range { lo, hi, inclusive }) = self.env.aliases.get(name)
                    && lo == "1"
                {
                    return Some(if *inclusive { hi.clone() } else { format!("({hi} - 1)") });
                }
                if let Some(Ty::Alias(an)) = self.env.set_def_types.get(name)
                    && let Some(Ty::Range { lo, hi, inclusive }) = self.env.aliases.get(an)
                    && lo == "1"
                {
                    return Some(if *inclusive { hi.clone() } else { format!("({hi} - 1)") });
                }
                // A named DOMAIN of a sequence is still exactly 1..Len(seq).
                // Arbitrary integer-keyed maps need not have contiguous keys.
                if !scope.locals.contains_key(name)
                    && !self.env.cfg_overrides.contains_key(name)
                    && let Some(&def) = self.defs.get(name.as_str())
                    && def.params.is_empty()
                    && let ExprKind::Prefix(PrefixOp::Domain, seq) = &def.body.kind
                    && matches!(self.guess_expr_ty(seq, scope), Some(Ty::Seq(_)))
                {
                    let range = self.emit_set_value(dom, scope);
                    return Some(format!("({range}).len()"));
                }
                if let Some(&d) = self.defs.get(name.as_str())
                    && d.params.is_empty()
                    && let ExprKind::Infix(InfixOp::Range, lo, hi) = &d.body.kind
                    && matches!(lo.kind, ExprKind::Int(1))
                {
                    return Some(self.emit_expr(hi, scope, Some(&Ty::Int)));
                }
                None
            }
            _ => None,
        }
    }

    // Turn an `Option<T>` expression into a `T` for a consumer that cannot
    // accept the option. The absent case is a well-typed placeholder; it only
    // matters when the spec actually reads the missing value.
    fn unwrap_option_raw(&self, raw: &str, inner: &Ty) -> String {
        if inner.is_finite_type(self.env) {
            format!(
                "(match {raw} {{ Some(_opt_v) => _opt_v, None => (choose _opt_v: {} {{ false }}) }})",
                inner.render()
            )
        } else {
            let def_s = self.emit_default_val(inner);
            format!("(match {raw} {{ Some(_opt_v) => _opt_v, None => ({def_s}) }})")
        }
    }

    fn emit_default_val(&self, ty: &Ty) -> String {
        match ty {
            Ty::Bool => "false".into(),
            Ty::Int | Ty::Nat => "0".into(),
            Ty::Str => "\"\"".into(),
            Ty::Option(_) => "None".into(),
            Ty::Set(_) => "{}".into(),
            Ty::Seq(_) => "[]".into(),
            Ty::Map(k, v) => {
                let dv = self.emit_default_val(v);
                if k.is_finite_type(self.env) {
                    format!("{{_dk -> {dv} for _dk: {}}}", k.render())
                } else {
                    format!(
                        "{{ let _ek: Set<{}> = {{}}; {{_dk -> {dv} for _dk in _ek}} }}",
                        k.render()
                    )
                }
            }
            Ty::Tuple(ts) => {
                let parts: Vec<String> = ts.iter().map(|t| self.emit_default_val(t)).collect();
                format!("({})", parts.join(", "))
            }
            Ty::Range { lo, .. } => lo.clone(),
            Ty::Struct(sn) => {
                if let Some(sd) = self.env.structs.get(sn) {
                    let fs: Vec<String> = sd
                        .fields
                        .iter()
                        .map(|(k, ft)| format!("{}: {}", to_snake(k), self.emit_default_val(ft)))
                        .collect();
                    format!("{sn} {{ {} }}", fs.join(", "))
                } else {
                    "0".into()
                }
            }
            Ty::TaggedEnum(tn) => {
                if let Some(te) = self.env.tagged_enums.get(tn)
                    && let Some(v) = te.variants.first()
                {
                    let ctor = self.env.format_ctor(tn, &v.ctor_name);
                    if v.fields.is_empty() {
                        ctor
                    } else {
                        let fs: Vec<String> = v
                            .fields
                            .iter()
                            .map(|(k, ft)| {
                                format!("{}: {}", to_snake(k), self.emit_default_val(ft))
                            })
                            .collect();
                        format!("{ctor} {{ {} }}", fs.join(", "))
                    }
                } else {
                    "0".into()
                }
            }
            Ty::Sum(sn) => {
                if let Some(sd) = self.env.sums.get(sn)
                    && let Some((ctor, vt)) = sd.variants.first()
                {
                    let fq = self.env.format_ctor(sn, ctor);
                    format!("{fq} {{ val: {} }}", self.emit_default_val(vt))
                } else {
                    "0".into()
                }
            }
            _ if ty.is_finite_type(self.env) => format!("choose _d: {} {{ false }}", ty.render()),
            _ => "0".into(),
        }
    }

    /// Returns true if `a` and `b` belong to the same Spock value family for set-membership
    /// compatibility (e.g. `Int`, `Nat`, and `Range { .. }` are all integers; `Enum` and `Str`
    /// are compatible; `Alias` resolves through `env.aliases`).
    fn same_value_family(&self, a: &Ty, b: &Ty) -> bool {
        fn peel<'a>(env: &'a TypeEnv, mut ty: &'a Ty) -> &'a Ty {
            for _ in 0..8 {
                if let Ty::Alias(name) = ty
                    && let Some(target) = env.aliases.get(name)
                {
                    ty = target;
                    continue;
                }
                break;
            }
            ty
        }
        let a = peel(self.env, a);
        let b = peel(self.env, b);
        if matches!(a, Ty::Var(_) | Ty::Unknown(_)) || matches!(b, Ty::Var(_) | Ty::Unknown(_)) {
            return true;
        }
        match (a, b) {
            (Ty::Int | Ty::Nat | Ty::Range { .. }, Ty::Int | Ty::Nat | Ty::Range { .. }) => true,
            (Ty::Atom(x), Ty::Atom(y)) => x == y,
            (Ty::Enum(x), Ty::Enum(y)) => x == y,
            (Ty::Struct(x), Ty::Struct(y)) => x == y,
            (Ty::TaggedEnum(x), Ty::TaggedEnum(y)) => x == y,
            (Ty::Str, Ty::Str) => true,
            (Ty::Option(x), Ty::Option(y)) => self.same_value_family(x, y),
            (Ty::Option(x), other) | (other, Ty::Option(x)) => self.same_value_family(x, other),
            (Ty::Set(x), Ty::Set(y)) => self.same_value_family(x, y),
            (Ty::Seq(x), Ty::Seq(y)) => self.same_value_family(x, y),
            (Ty::Map(k1, v1), Ty::Map(k2, v2)) => {
                self.same_value_family(k1, k2) && self.same_value_family(v1, v2)
            }
            (Ty::Tuple(xs), Ty::Tuple(ys)) => {
                xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| self.same_value_family(x, y))
            }
            (Ty::Sum(_), _) | (_, Ty::Sum(_)) => true,
            _ => std::mem::discriminant(a) == std::mem::discriminant(b),
        }
    }

    fn optional_branch(ty: &Ty) -> bool {
        matches!(ty, Ty::Option(_))
            || matches!(ty, Ty::Set(element) if matches!(element.as_ref(), Ty::Option(_)))
    }

    // Binding an arithmetic result must preserve its injection into a
    // heterogeneous record field, just as emitting the inline expression does.
    fn guess_let_ty(&self, body: &Expr, scope: &Scope) -> Option<Ty> {
        self.guess_expr_ty(body, scope)
            .or_else(|| scalar_syntax(body).filter(|t| matches!(t, Ty::Int)))
    }

    // DOMAIN needs the shape of the value returned by LET. Use the
    // same local bindings as expression emission, without evaluating them.
    fn domain_operand_ty(&self, expr: &Expr, scope: &Scope) -> Option<Ty> {
        if let ExprKind::TupleLit(items) = &expr.kind {
            // DOMAIN needs only the arity. Context-dependent elements need
            // no guessed type, but evaluating the tuple must still demand them.
            return Some(Ty::Tuple(vec![Ty::Unknown("element".into()); items.len()]));
        }
        let ExprKind::Let { defs, body } = &expr.kind else {
            return self.guess_expr_ty(expr, scope);
        };
        let mut inner = scope.clone();
        for def in defs.iter().filter(|d| d.params.is_empty()) {
            let ty = self
                .domain_operand_ty(&def.body, &inner)
                .unwrap_or_else(|| Ty::Unknown(def.name.clone()));
            inner.local_tys.insert(def.name.clone(), ty);
        }
        self.domain_operand_ty(body, &inner)
    }

    /// A literal set of strings that all name variants of one synthesized
    /// string-set enum (`{"start","complete"}` -> `Set<Elem>`).
    fn guess_string_set_enum(&self, items: &[Expr]) -> Option<Ty> {
        if items.is_empty() {
            return None;
        }
        let mut found: Option<String> = None;
        for item in items {
            let ExprKind::Str(s) = &item.kind else { return None };
            let (en, _) = self.env.resolve_enum_lit(s, None)?;
            match &found {
                Some(prev) if *prev != en => return None,
                _ => found = Some(en),
            }
        }
        found.map(Ty::Enum)
    }

    fn guess_expr_ty(&self, expr: &Expr, scope: &Scope) -> Option<Ty> {
        match &expr.kind {
            ExprKind::BoolSet => Some(Ty::Set(Box::new(Ty::Bool))),
            ExprKind::Bool(_) => Some(Ty::Bool),
            ExprKind::Int(_) => Some(Ty::Int),
            // Quoted model values and enum constructors need not lower to String.
            ExprKind::Str(s)
                if !self.env.str_atom_members.contains_key(s)
                    && self.env.resolve_enum_lit(s, None).is_none() =>
            {
                Some(Ty::Str)
            }
            ExprKind::SetLit(items) => {
                if let Some(enum_ty) = self.guess_string_set_enum(items) {
                    return Some(Ty::Set(Box::new(enum_ty)));
                }
                items
                    .first()
                    .and_then(|x| self.guess_expr_ty(x, scope))
                    .map(|t| Ty::Set(Box::new(t)))
            }
            ExprKind::PrevFuncVal => scope.at_ty.clone(),
            ExprKind::Ident(n) => {
                if let Some(t) = scope.local_tys.get(n) {
                    return Some(t.clone());
                }
                if let Some(t) = self.env.vars.get(n) {
                    return Some(t.clone());
                }
                if let Some(si) = self.env.sentinels.get(n) {
                    return Some(Ty::Option(Box::new(si.base_ty.clone())));
                }
                if let Some(at) = self.env.atom_members.get(n) {
                    return Some(Ty::Atom(at.clone()));
                }
                if let Some(ci) = self.env.consts.get(n) {
                    return Some(ci.ty.clone());
                }
                if let Some(t) = self.env.set_def_types.get(n) {
                    return Some(Ty::Set(Box::new(t.clone())));
                }
                if let Some(sig) = self.env.ops.get(n) {
                    return Some(sig.ret.clone());
                }
                if matches!(n.as_str(), "Zero" | "One") {
                    return Some(Ty::Tuple(vec![Ty::Int, Ty::Int]));
                }
                None
            }
            ExprKind::Apply { callee, args } => {
                if let ExprKind::Ident(fname) = &callee.kind {
                    let builtin = self.is_builtin_call(fname) && !scope.locals.contains_key(fname);
                    match fname.as_str() {
                        "TLCEval" if builtin && args.len() == 1 => {
                            return self.guess_expr_ty(&args[0], scope);
                        }
                        "SumSet" | "SumFunction" | "Len" | "Cardinality"
                            if builtin && args.len() == 1 =>
                        {
                            return Some(Ty::Int);
                        }
                        "SubBag" if builtin && args.len() == 1 => {
                            return self
                                .guess_expr_ty(&args[0], scope)
                                .map(|b| Ty::Set(Box::new(b)));
                        }
                        "SetToBag" if builtin && args.len() == 1 => {
                            if let Some(Ty::Set(item)) = self.guess_expr_ty(&args[0], scope) {
                                return Some(Ty::Map(item, Box::new(Ty::Int)));
                            }
                        }
                        "BagUnion"
                            if args.len() == 1 && !self.defs.contains_key(fname.as_str()) =>
                        {
                            if let Some(Ty::Set(item)) = self.guess_expr_ty(&args[0], scope) {
                                return Some(*item);
                            }
                        }
                        "$bag_sum" | "$bag_difference" if args.len() == 2 => {
                            return self
                                .guess_expr_ty(&args[0], scope)
                                .or_else(|| self.guess_expr_ty(&args[1], scope));
                        }
                        "IsSuffix" | "Contains" if builtin && args.len() == 2 => {
                            return Some(Ty::Bool);
                        }
                        "SortSeq" if builtin && args.len() == 2 => {
                            return self
                                .sequence_element(&args[0], scope)
                                .map(|t| Ty::Seq(Box::new(t)));
                        }
                        "SetToSortSeq" if builtin && args.len() == 2 => {
                            if let Some(Ty::Set(t)) = self.guess_expr_ty(&args[0], scope) {
                                return Some(Ty::Seq(t));
                            }
                        }
                        "SelectInSeq" | "SelectLastInSeq" if builtin && args.len() == 2 => {
                            return Some(Ty::Int);
                        }
                        "Cons" | "Snoc" if builtin && args.len() == 2 => {
                            return self
                                .guess_expr_ty(&args[0], scope)
                                .map(|t| Ty::Seq(Box::new(t)));
                        }
                        "Head" | "Last" if builtin && args.len() == 1 => {
                            // Match emit_sequence_operand: a function over 1..n
                            // is a sequence here. Its element may already be optional.
                            match self
                                .sequence_type(&args[0], scope)
                                .or_else(|| self.guess_expr_ty(&args[0], scope))
                            {
                                Some(Ty::Seq(inner)) => return Some(*inner),
                                Some(Ty::Tuple(ts)) if !ts.is_empty() => {
                                    return Some(ts[0].clone());
                                }
                                _ => {}
                            }
                        }
                        "Tail" | "Append" | "SelectSeq" | "SubSeq" | "Front" | "Reverse"
                        | "InsertAt"
                            if builtin
                                && !args.is_empty()
                                && one_based_function(&args[0]).is_some() =>
                        {
                            return self.sequence_type(&args[0], scope);
                        }
                        "Append" if builtin && args.len() == 2 => {
                            return match self.guess_expr_ty(&args[0], scope) {
                                Some(Ty::Seq(t)) => Some(Ty::Seq(t)),
                                Some(Ty::Tuple(ts)) if !ts.is_empty() => {
                                    Some(Ty::Seq(Box::new(ts[0].clone())))
                                }
                                Some(other) => Some(other),
                                None => self
                                    .guess_expr_ty(&args[1], scope)
                                    .map(|t| Ty::Seq(Box::new(t))),
                            };
                        }
                        "Tail" | "Append" | "SelectSeq" | "SubSeq" | "Front" | "Reverse"
                        | "InsertAt"
                            if builtin && !args.is_empty() =>
                        {
                            return match self.guess_expr_ty(&args[0], scope) {
                                Some(Ty::Seq(t)) => Some(Ty::Seq(t)),
                                Some(Ty::Tuple(ts)) if !ts.is_empty() => {
                                    Some(Ty::Seq(Box::new(ts[0].clone())))
                                }
                                other => other,
                            };
                        }
                        "MapThenFoldSet" if builtin && args.len() == 5 => return Some(Ty::Int),
                        "kSubset" if builtin && args.len() == 2 => {
                            return self
                                .guess_expr_ty(&args[1], scope)
                                .map(|s| Ty::Set(Box::new(s)));
                        }
                        "Quantify" if builtin && args.len() == 2 => return Some(Ty::Int),
                        "ApaFoldSet" | "ApaFoldSeqLeft"
                            if builtin
                                && args.len() == 3
                                && self.module.extends.iter().any(|m| m == "Apalache") =>
                        {
                            return self
                                .guess_fold_acc_ty(&args[0], &args[1], &args[2], scope, None);
                        }
                        "FoldSet" if args.len() == 3 && !self.defs.contains_key("FoldSet") => {
                            return self
                                .guess_fold_acc_ty(&args[0], &args[1], &args[2], scope, None);
                        }
                        "FoldLeft" if builtin && args.len() == 3 => {
                            return self
                                .guess_fold_acc_ty(&args[0], &args[1], &args[2], scope, None);
                        }
                        "FoldRight" if builtin && args.len() == 3 => {
                            return self
                                .guess_fold_acc_ty(&args[0], &args[2], &args[1], scope, None);
                        }
                        "FoldSeq" if builtin && args.len() == 3 => {
                            return self
                                .guess_fold_acc_ty(&args[0], &args[1], &args[2], scope, None);
                        }
                        "ToSet" if builtin && args.len() == 1 => {
                            if let Some(Ty::Seq(inner)) = self.guess_expr_ty(&args[0], scope) {
                                return Some(Ty::Set(inner));
                            }
                        }
                        "Restrict" if builtin && args.len() == 2 => {
                            let source = self.guess_expr_ty(&args[0], scope)?;
                            return Some(if let Some(elem) = source.indexed_element() {
                                Ty::Map(Box::new(Ty::Int), Box::new(elem))
                            } else {
                                source
                            });
                        }
                        "Range" if builtin && args.len() == 1 => {
                            match self.guess_expr_ty(&args[0], scope) {
                                Some(Ty::Map(_, v)) => return Some(Ty::Set(v)),
                                Some(Ty::Seq(v)) => return Some(Ty::Set(v)),
                                _ => {}
                            }
                        }
                        "Transpose" if builtin && args.len() == 1 => {
                            return self.guess_expr_ty(&args[0], scope);
                        }
                        "Seq" if builtin && args.len() == 1 => {
                            let elem = match self.guess_expr_ty(&args[0], scope) {
                                Some(Ty::Set(et)) => *et,
                                _ => Ty::Int,
                            };
                            return Some(Ty::Set(Box::new(Ty::Seq(Box::new(elem)))));
                        }
                        _ => {
                            let eff_name = self.env.cfg_overrides.get(fname).unwrap_or(fname);
                            if self.env.polymorphic_ops.contains(eff_name)
                                && let Some(def) = self.defs.get(eff_name.as_str())
                                && def.params.len() == args.len()
                            {
                                let mut sub_scope = scope.clone();
                                for (p, a) in def.params.iter().zip(args) {
                                    if let Some(at) = self.guess_expr_ty(a, scope) {
                                        sub_scope.local_tys.insert(p.name.clone(), at);
                                    }
                                }
                                if let Some(bt) = self.guess_expr_ty(&def.body, &sub_scope) {
                                    return Some(bt);
                                }
                            }
                            if let Some(sig) = self.env.ops.get(eff_name) {
                                return Some(sig.ret.clone());
                            }
                        }
                    }
                }
                None
            }
            ExprKind::FuncApply { base, args } => match self.guess_expr_ty(base, scope)? {
                Ty::Map(_, v) => Some(*v),
                Ty::Seq(t) => Some(*t),
                Ty::Sum(sum) => {
                    if let [arg] = args.as_slice()
                        && let ExprKind::Int(n) = arg.kind
                        && n > 0
                    {
                        return self.tuple_sum_field(&sum, (n - 1) as usize);
                    }
                    None
                }
                Ty::Option(inner) => match *inner {
                    Ty::Map(_, v) => Some(*v),
                    Ty::Tuple(ts) => {
                        if args.len() == 1
                            && let ExprKind::Int(n) = args[0].kind
                            && n >= 1
                        {
                            ts.get((n - 1) as usize).cloned()
                        } else {
                            None
                        }
                    }
                    Ty::Seq(t) => Some(*t),
                    Ty::Sum(sn) => {
                        if args.len() == 1
                            && let ExprKind::Int(n) = args[0].kind
                            && n >= 1
                        {
                            let idx = (n - 1) as usize;
                            self.env.sums.get(&sn).and_then(|sd| {
                                sd.variants.iter().find_map(|(_, vty)| match vty {
                                    Ty::Tuple(ts) => ts.get(idx).cloned(),
                                    Ty::Seq(et) if idx == 0 => Some((**et).clone()),
                                    _ => None,
                                })
                            })
                        } else {
                            None
                        }
                    }
                    _ => None,
                },
                Ty::Struct(sn) => {
                    if args.len() == 1
                        && let ExprKind::Str(field) = &args[0].kind
                        && let Some(sd) = self.env.structs.get(&sn)
                        && let Some((_, ft)) = sd.fields.iter().find(|(k, _)| k == field)
                    {
                        return Some(ft.clone());
                    }
                    if args.len() == 1 {
                        return self.env.structs.get(&sn)?.projected_type();
                    }
                    None
                }
                Ty::Tuple(ts) => {
                    if args.len() == 1
                        && let ExprKind::Int(idx) = args[0].kind
                        && idx >= 1
                        && (idx as usize) <= ts.len()
                    {
                        return Some(ts[(idx - 1) as usize].clone());
                    }
                    // A dynamic index into a homogeneous tuple is lowered to a
                    // sequence lookup. Preserve its type through a second access.
                    if args.len() == 1 && ts.iter().all(|t| t == &ts[0]) {
                        return ts.first().cloned();
                    }
                    None
                }
                _ => None,
            },
            ExprKind::RecordLit(fields) => {
                if let Some((te, _)) = self.env.match_tagged_record(fields) {
                    return Some(Ty::TaggedEnum(te.name.clone()));
                }
                if let Some(sd) = self.env.match_struct(fields) {
                    return Some(Ty::Struct(sd.name.clone()));
                }
                None
            }
            ExprKind::FuncSet { domain, codomain } => {
                match (self.guess_expr_ty(domain, scope), self.guess_expr_ty(codomain, scope)) {
                    (Some(Ty::Set(k)), Some(Ty::Set(v))) if matches!(v.as_ref(), Ty::Sum(_)) => {
                        Some(Ty::Set(Box::new(Ty::Map(k, v))))
                    }
                    _ => None,
                }
            }
            ExprKind::Infix(InfixOp::MapTo, key, value) => {
                let key = self.guess_let_ty(key, scope)?;
                let value = self.guess_let_ty(value, scope)?;
                Some(Ty::Map(Box::new(key), Box::new(value)))
            }
            ExprKind::Infix(InfixOp::FuncOverride, left, right) => {
                let lhs = self.guess_expr_ty(left, scope)?;
                let rhs = self.guess_expr_ty(right, scope)?;
                (lhs == rhs && matches!(lhs, Ty::Map(..))).then_some(lhs)
            }
            ExprKind::FuncLit { body, bounds } => {
                // The bound key is in scope in the body, including identity
                // functions such as [i \in {2,1} |-> i] used via a LET alias.
                if let [bound] = bounds.as_slice()
                    && let [BoundPat::Ident(name)] = bound.pats.as_slice()
                    && let Some(Ty::Set(k)) = self.guess_expr_ty(&bound.domain, scope)
                {
                    let mut inner = scope.clone();
                    inner.local_tys.insert(name.clone(), (*k).clone());
                    let value = if is_comparison_expr(body) {
                        Ty::Bool
                    } else {
                        self.guess_let_ty(body, &inner)?
                    };
                    return Some(Ty::Map(k, Box::new(value)));
                }
                self.guess_expr_ty(body, scope).map(|v| Ty::Map(Box::new(Ty::Int), Box::new(v)))
            }
            ExprKind::If { then_br, else_br, .. } => {
                let left = self.guess_expr_ty(then_br, scope);
                let right = self.guess_expr_ty(else_br, scope);
                if matches!(right, Some(Ty::Option(_)))
                    || (matches!(right, Some(Ty::Seq(_))) && one_based_function(then_br).is_some())
                {
                    right
                } else {
                    left.or(right)
                }
            }
            ExprKind::Case { arms, other } => {
                let mut first = None;
                for e in arms.iter().map(|(_, v)| v).chain(other.as_deref()) {
                    if let Some(ty) = self.guess_expr_ty(e, scope) {
                        if Self::optional_branch(&ty) {
                            return Some(ty);
                        }
                        first.get_or_insert(ty);
                    }
                }
                first
            }
            ExprKind::Let { defs, body } => {
                // Len(LET ... IN s) needs the same local types as LET ... IN Len(s).
                let mut inner = scope.clone();
                for def in defs.iter().filter(|d| d.params.is_empty()) {
                    let ty = self
                        .guess_let_ty(&def.body, &inner)
                        .unwrap_or_else(|| Ty::Unknown(def.name.clone()));
                    inner.local_tys.insert(def.name.clone(), ty);
                }
                self.guess_expr_ty(body, &inner)
            }
            ExprKind::Except { base, .. } => self.guess_expr_ty(base, scope),
            ExprKind::SetMap { expr: e, bounds } => {
                let mut inner = scope.clone();
                for b in bounds {
                    if let Some(Ty::Set(element)) = self.guess_expr_ty(&b.domain, scope) {
                        for p in &b.pats {
                            bind_pat_typed(p, &element, &mut inner);
                        }
                    }
                }
                self.guess_expr_ty(e, &inner).map(|t| Ty::Set(Box::new(t)))
            }
            ExprKind::Infix(InfixOp::Concat, a, b) => {
                // SelectSeq needs the element type even when its input is a
                // LET-bound concatenation. An empty literal contributes no type.
                [a, b].into_iter().find_map(|part| {
                    if matches!(&part.kind, ExprKind::TupleLit(xs) if xs.is_empty()) {
                        return None;
                    }
                    match self
                        .sequence_type(part, scope)
                        .or_else(|| self.guess_expr_ty(part, scope))?
                    {
                        ty @ (Ty::Seq(_) | Ty::Str) => Some(ty),
                        Ty::Tuple(ts) if ts.iter().all(|t| t == &ts[0]) => {
                            ts.into_iter().next().map(|t| Ty::Seq(Box::new(t)))
                        }
                        _ => None,
                    }
                })
            }
            ExprKind::Infix(InfixOp::Cup, a, b) => {
                let is_sent = |e: &Expr| -> bool {
                    matches!(&e.kind, ExprKind::SetLit(xs) if xs.len() == 1 && matches!(&xs[0].kind, ExprKind::Ident(n) if self.env.sentinels.contains_key(n)))
                };
                if is_sent(b)
                    && let Some(Ty::Set(et)) = self.guess_expr_ty(a, scope)
                    && !matches!(et.as_ref(), Ty::Option(_))
                {
                    return Some(Ty::Set(Box::new(Ty::Option(et))));
                }
                if is_sent(a)
                    && let Some(Ty::Set(et)) = self.guess_expr_ty(b, scope)
                    && !matches!(et.as_ref(), Ty::Option(_))
                {
                    return Some(Ty::Set(Box::new(Ty::Option(et))));
                }
                let at = self.guess_expr_ty(a, scope);
                let bt = self.guess_expr_ty(b, scope);
                if let (Some(Ty::Set(le)), Some(Ty::Set(re))) = (&at, &bt)
                    && le != re
                    && !(le.is_int_like() && re.is_int_like())
                    && let Some((sn, _)) = self.env.sums.iter().find(|(sn, _)| {
                        (matches!(le.as_ref(), Ty::Sum(s) if s == *sn)
                            || self.env.find_sum_variant(sn, le).is_some())
                            && (matches!(re.as_ref(), Ty::Sum(s) if s == *sn)
                                || self.env.find_sum_variant(sn, re).is_some())
                    })
                {
                    return Some(Ty::Set(Box::new(Ty::Sum(sn.clone()))));
                }
                if let (Some(Ty::Set(le)), Some(Ty::Set(re))) = (&at, &bt)
                    && matches!(re.as_ref(), Ty::Option(inner) if inner == le)
                {
                    return bt;
                }
                at.or(bt)
            }
            ExprKind::Infix(InfixOp::SetMinus | InfixOp::Cap, a, b) => {
                let at = self.guess_expr_ty(a, scope);
                if matches!(at, Some(Ty::Set(_))) {
                    at
                } else {
                    self.guess_expr_ty(b, scope).or(at)
                }
            }
            ExprKind::FieldAccess(base, field) => {
                // Destructuring narrows the variant. A field that is
                // optional in a different variant can be required here.
                if let ExprKind::Ident(n) = &base.kind
                    && let Some(local) =
                        scope.destructured_fields.get(n).and_then(|fs| fs.get(field))
                    && let Some(ty) = scope.local_tys.get(local)
                {
                    return Some(ty.clone());
                }
                match self.guess_expr_ty(base, scope) {
                    Some(Ty::Map(key, value)) if matches!(*key, Ty::Str | Ty::Enum(_)) => {
                        return Some(*value);
                    }
                    Some(Ty::Struct(sn)) => {
                        if let Some(sd) = self.env.structs.get(&sn)
                            && let Some((_, ft)) = sd.fields.iter().find(|(k, _)| k == field)
                        {
                            return Some(ft.clone());
                        }
                        for sv in self.split_vars.values() {
                            for b in sv.tags.values() {
                                if b.struct_name.as_deref() == Some(sn.as_str())
                                    && let Some((_, ft)) = b.fields.iter().find(|(k, _)| k == field)
                                {
                                    return Some(ft.clone());
                                }
                            }
                        }
                    }
                    Some(Ty::Sum(sn)) => {
                        if let Some(name) =
                            self.env.sum_fields.get(&sn).and_then(|fs| fs.get(field))
                        {
                            return Some(Ty::Sum(name.clone()));
                        }
                        if let Some(ty) = self.shared_optional_field(&sn, field) {
                            return Some(ty);
                        }
                        if let Some(sd) = self.env.sums.get(&sn) {
                            let has_te_tag = sd.variants.iter().any(|(_, vt)| {
                                matches!(vt, Ty::TaggedEnum(tn) if self.env.tagged_enums.get(tn).is_some_and(|te| field == &te.tag_field))
                            });
                            if has_te_tag {
                                return Some(Ty::Str);
                            }
                            for (_, vt) in &sd.variants {
                                if let Ty::Struct(stn) = vt
                                    && let Some(st) = self.env.structs.get(stn)
                                    && let Some((_, ft)) =
                                        st.fields.iter().find(|(k, _)| k == field)
                                {
                                    return Some(ft.clone());
                                }
                            }
                        }
                    }
                    Some(Ty::Option(inner)) => {
                        if let Ty::Struct(stn) = inner.as_ref()
                            && let Some(sd) = self.env.structs.get(stn)
                            && let Some((_, ft)) = sd.fields.iter().find(|(k, _)| k == field)
                        {
                            return Some(ft.clone());
                        }
                        if let Ty::TaggedEnum(tn) = inner.as_ref()
                            && let Some(te) = self.env.tagged_enums.get(tn)
                        {
                            if field == &te.tag_field {
                                return Some(Ty::Str);
                            }
                            for v in &te.variants {
                                if let Some((_, ft)) = v.fields.iter().find(|(k, _)| k == field) {
                                    return Some(ft.clone());
                                }
                            }
                        }
                    }
                    Some(Ty::TaggedEnum(tn)) => {
                        if let Some(te) = self.env.tagged_enums.get(&tn) {
                            if field == &te.tag_field {
                                return Some(Ty::Str);
                            }
                            if let Some(ty) = te.shared_optional_field(field) {
                                return Some(ty.clone());
                            }
                            for v in &te.variants {
                                if let Some((_, ft)) = v.fields.iter().find(|(k, _)| k == field) {
                                    return Some(ft.clone());
                                }
                            }
                        }
                    }
                    _ => {}
                }
                None
            }
            ExprKind::Postfix(PostfixOp::Prime, inner) => self.guess_expr_ty(inner, scope),
            ExprKind::Prefix(PrefixOp::Domain, inner) => match self.domain_operand_ty(inner, scope)
            {
                Some(Ty::Map(k, _)) => Some(Ty::Set(k)),
                Some(Ty::Seq(_)) | Some(Ty::Tuple(_)) => Some(Ty::Set(Box::new(Ty::Int))),
                Some(Ty::Struct(_) | Ty::TaggedEnum(_)) => Some(Ty::Set(Box::new(Ty::Str))),
                Some(Ty::Sum(n)) if self.env.record_sum(&n).is_some() => {
                    Some(Ty::Set(Box::new(Ty::Str)))
                }
                _ => None,
            },
            ExprKind::Prefix(PrefixOp::Powerset, inner) => {
                let inner_ty =
                    self.guess_expr_ty(inner, scope).unwrap_or(Ty::Set(Box::new(Ty::Int)));
                Some(Ty::Set(Box::new(inner_ty)))
            }
            ExprKind::Prefix(PrefixOp::Union, inner) => {
                if let ExprKind::SetMap { expr: body, .. } = &inner.kind
                    && let ExprKind::FuncSet { domain, codomain } = &body.kind
                    && matches!(
                        &domain.kind,
                        ExprKind::Infix(InfixOp::Range, lo, _) if matches!(lo.kind, ExprKind::Int(1))
                    )
                {
                    let elem = match self.guess_expr_ty(codomain, scope) {
                        Some(Ty::Set(e)) => *e,
                        _ => Ty::Int,
                    };
                    return Some(Ty::Set(Box::new(Ty::Seq(Box::new(elem)))));
                }
                match self.guess_expr_ty(inner, scope) {
                    Some(Ty::Set(inner_set)) => Some(*inner_set),
                    _ => None,
                }
            }
            ExprKind::Infix(InfixOp::CartProd | InfixOp::GroupedCartProd, a, b) => {
                let mut factors = Vec::new();
                flatten_cart_prod(a, &mut factors);
                flatten_cart_prod(b, &mut factors);
                let elem_tys: Vec<Ty> = factors
                    .iter()
                    .map(|f| match self.guess_expr_ty(f, scope) {
                        Some(Ty::Set(e)) => *e,
                        _ => Ty::Int,
                    })
                    .collect();
                Some(Ty::Set(Box::new(Ty::Tuple(elem_tys))))
            }
            ExprKind::TupleLit(items) => {
                if items.is_empty() {
                    return Some(Ty::Seq(Box::new(Ty::Int)));
                }
                // Unknown components (including context-dependent string
                // literals) must not become Int: that can make membership
                // appear statically disjoint from a valid tuple of states.
                if items.len() == 1 {
                    let et = self.guess_expr_ty(&items[0], scope)?;
                    return Some(Ty::Seq(Box::new(et)));
                }
                let ts =
                    items.iter().map(|it| self.guess_expr_ty(it, scope)).collect::<Option<_>>()?;
                Some(Ty::Tuple(ts))
            }
            ExprKind::Infix(InfixOp::Range, _, _) => Some(Ty::Set(Box::new(Ty::Int))),
            ExprKind::Choose { domain: Some(dom), .. } => match self.guess_expr_ty(dom, scope) {
                Some(Ty::Set(e)) => Some(*e),
                _ => None,
            },
            ExprKind::SetFilter { bound, filter } => {
                if bound.pats.len() == 1
                    && let BoundPat::Ident(mvar) = &bound.pats[0]
                    && let ExprKind::Ident(set_var) = &bound.domain.kind
                    && let Some(sv) = self.split_vars.get(set_var)
                    && let Some((tag, _)) = extract_tag_guard(filter, mvar, &sv.tag_field)
                    && let Some(bucket) = sv.tags.get(&tag)
                    && let Some(sname) = &bucket.struct_name
                {
                    return Some(Ty::Set(Box::new(Ty::Struct(sname.clone()))));
                }
                self.guess_expr_ty(&bound.domain, scope)
            }
            _ => None,
        }
    }

    fn collect_referenced_consts(&self) -> HashSet<String> {
        let mut refs = HashSet::new();
        let skip = self.compute_skipped_ops();
        let reachable = self.compute_reachable_ops(&skip);
        let override_targets: HashSet<&str> =
            self.env.cfg_overrides.values().map(String::as_str).collect();
        for d in &self.module.defs {
            if (skip.contains(&d.name) && self.record_domain(&d.name).is_none())
                || !reachable.contains(&d.name)
                || (d.params.is_empty() && override_targets.contains(d.name.as_str()))
            {
                continue;
            }
            free_idents(&d.body, &mut refs);
        }
        for ci in self.env.consts.values() {
            if let Some(expr) = &ci.derived_expr {
                // A literal map names the atoms directly. Keeping the key
                // constants as well would pin them under SYMMETRY. Other
                // uses, including fairness clauses, still collect their names.
                if crate::infer::literal_atom_map(expr, self.env)
                    .is_some_and(|map| ci.model_value.as_ref() == Some(&map))
                {
                    continue;
                }
                free_idents(expr, &mut refs);
            }
        }
        for a in &self.module.assumes {
            free_idents(&a.expr, &mut refs);
        }
        // Spec itself is skipped. Its fairness may be the only use of a model value.
        for f in &self.spec.fairness {
            refs.extend(f.free_idents());
        }
        refs
    }

    fn is_bare_mv_const(&self, ci: &crate::infer::ConstInfo) -> bool {
        if ci.derived_expr.is_some() {
            // An operator override names a value, possibly another constant.
            // Its rendered identifier does not establish a fresh model atom.
            return false;
        }
        let Some(mv) = &ci.model_value else {
            return false;
        };
        let t = mv.trim();
        !t.is_empty()
            && t.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
            && t.chars().next().is_some_and(|c| c.is_ascii_alphabetic())
            && t != "true"
            && t != "false"
            && !self.env.atom_members.contains_key(t)
    }

    fn is_unused_bare_mv_const(
        &self,
        ci: &crate::infer::ConstInfo,
        used: &HashSet<String>,
    ) -> bool {
        if self.env.str_atom_members.values().any(|(_, mv)| mv == &ci.spock_name) {
            return false;
        }
        !used.contains(&ci.tla_name)
            && (self.is_bare_mv_const(ci)
                || (matches!(ci.ty, Ty::Atom(_)) && ci.model_value.is_some()))
    }

    // Only report vacuity when the empty domain decides the entire
    // selected property. In particular, an empty existential antecedent
    // makes an implication true regardless of its consequent.
    fn vacuous_property(&self, property: &Expr) -> bool {
        let (quantifier, expected) = match &property.kind {
            ExprKind::Infix(InfixOp::Implies, lhs, _) => (lhs.as_ref(), QuantKind::Exists),
            _ => (property, QuantKind::Forall),
        };
        matches!(&quantifier.kind, ExprKind::Quant { kind, bounds, .. }
            if *kind == expected
                && matches!(bounds.as_slice(), [bound]
                    if self.empty_temporal_domain(&bound.domain, &Scope::new(false))))
    }

    fn emit_model(
        &mut self,
        assumption_fns: &[String],
        step_constraints: &[String],
        out: &mut String,
    ) {
        let model_name =
            self.opts.model_name.clone().unwrap_or_else(|| to_snake(&self.module.name));
        out.push_str(&format!("model {model_name} {{\n"));

        for at in self.env.atom_types.values() {
            if !at.model_atoms.is_empty() {
                out.push_str(&format!(
                    "    type {} = {};\n",
                    at.spock_name,
                    self.env.render_atom_set(&at.model_atoms)
                ));
            }
        }
        let used_consts = self.collect_referenced_consts();
        for ci in self.env.consts.values() {
            if self.is_unused_bare_mv_const(ci, &used_consts) {
                continue;
            }
            if let Some(mv) = &ci.model_value {
                if mv.contains("TODO")
                    && let Some(ov_name) = self.env.cfg_overrides.get(&ci.tla_name)
                    && let Some(&ov_def) = self.defs.get(ov_name.as_str())
                {
                    let scope = Scope::new(false);
                    let expr_str = self.emit_expr(&ov_def.body, &scope, Some(&ci.ty));
                    out.push_str(&format!("    const {} = {expr_str};\n", ci.spock_name));
                    continue;
                }
                let rendered_mv = if ci.derived_expr.is_none()
                    && matches!(ci.ty, Ty::Atom(_))
                    && !mv.contains('{')
                    && !mv.contains(' ')
                {
                    self.env.atom_name(mv).to_owned()
                } else {
                    mv.clone()
                };
                out.push_str(&format!("    const {} = {rendered_mv};\n", ci.spock_name));
            }
        }

        out.push_str("    init = State::init;\n");
        out.push_str("    next = State::next;\n");

        if !assumption_fns.is_empty() {
            out.push_str(&format!("    assumptions = [{}];\n", assumption_fns.join(", ")));
        }

        // Invariants (eliding TypeOK ONLY when strictly enforced by State types).
        let mut invs = Vec::new();
        let mut elided_typeoks = Vec::new();
        for inv in &self.cfg.invariants {
            if !self.opts.keep_typeok
                && is_type_invariant_name(inv)
                && self.defs.get(inv.as_str()).is_some_and(|d| self.is_typeok_fully_covered(d))
            {
                elided_typeoks.push(inv.clone());
                continue;
            }
            if let Some(sp) = self.op_names.get(inv) {
                if self.env.ops.get(inv).is_some_and(|s| s.uses_state) {
                    invs.push(format!("State::{sp}"));
                } else {
                    invs.push(sp.clone());
                }
            }
        }
        if !elided_typeoks.is_empty() {
            self.opts_applied.push(format!(
                "TypeOK elision: {} enforced statically by State field types",
                elided_typeoks.join(", ")
            ));
            out.push_str(&format!(
                "    // {} enforced statically by State's types.\n",
                elided_typeoks.join(", ")
            ));
        }
        if !invs.is_empty() {
            out.push_str(&format!("    invariants = [{}];\n", invs.join(", ")));
        }

        // Constraints.
        let mut cons = Vec::new();
        for c in &self.cfg.constraints {
            if let Some(sp) = self.op_names.get(c) {
                cons.push(format!("State::{sp}"));
            }
        }
        if !cons.is_empty() {
            out.push_str(&format!("    constraints = [{}];\n", cons.join(", ")));
        }

        if !step_constraints.is_empty() {
            out.push_str(&format!("    step_constraints = [{}];\n", step_constraints.join(", ")));
        }

        // State-only fairness is an antecedent of each temporal property
        // (see emit_temporal_fn). Keep concrete actions as model fairness.
        let mut f_strs = Vec::new();
        for f in self.spec.fairness.clone() {
            if !self.needs_fairness_formula(&f) {
                f_strs.push(self.emit_fairness(&f));
            }
        }
        if !f_strs.is_empty() {
            out.push_str(&format!("    fairness = [{}];\n", f_strs.join(", ")));
        }

        // Properties: separate step properties (`[][A]_v`) from temporal properties, and skip
        // unported INSTANCE refinement properties with a clear comment.
        let mut step_props = Vec::new();
        let mut props = Vec::new();
        for p in &self.cfg.properties {
            if let Some(def) = self.defs.get(p.as_str())
                && matches!(def.body.kind, ExprKind::ModuleRef { .. })
            {
                out.push_str(&format!(
                    "    // TODO(migrate): refinement property `{p}` (INSTANCE Spec)\n"
                ));
                self.unsupported_errors.push(format!(
                    "unsupported INSTANCE refinement property `{p}` (not yet lowered)"
                ));
                continue;
            }
            if let Some(sp) = self.op_names.get(p) {
                if self.env.ops.get(p).is_some_and(|s| s.is_step_prop) {
                    step_props.push(format!("State::{sp}"));
                } else {
                    if let Some(def) = self.defs.get(p.as_str())
                        && self.vacuous_property(&def.body)
                    {
                        self.diagnostics.push(Diagnostic {
                            message: format!(
                                "property `{p}` is vacuously true over an empty domain. \
                                 Use a nonempty domain to exercise the property."
                            ),
                            span: Some(def.body.span),
                        });
                    }
                    props.push(format!("State::{sp}"));
                }
            }
        }
        if !step_props.is_empty() {
            out.push_str(&format!("    step_properties = [{}];\n", step_props.join(", ")));
        }
        if !props.is_empty() {
            out.push_str(&format!("    properties = [{}];\n", props.join(", ")));
        }

        // Symmetry (RFD0007: liveness properties cannot be checked soundly under symmetry,
        // and RFD0027 forbids symmetry/view on models with `guarantees` / `exists_var` / `forall_var`).
        let has_temporal_ext = self.cfg.properties.iter().any(|p| {
            self.defs.get(p.as_str()).is_some_and(|d| expr_has_temporal_ext(&d.body, &self.defs, 0))
        });
        let has_liveness = !props.is_empty() && !self.spec.fairness.is_empty();
        if !has_liveness
            && !has_temporal_ext
            && let Some(sym_name) = &self.cfg.symmetry
            && let Some(def) = self.defs.get(sym_name.as_str())
        {
            let syms = extract_symmetry_types(&def.body, self.env, &self.defs);
            if !syms.is_empty() {
                out.push_str(&format!("    symmetry = [{}];\n", syms.join(", ")));
            }
        }

        // View.
        if !has_temporal_ext
            && let Some(v) = &self.cfg.view
            && let Some(sp) = self.op_names.get(v)
        {
            out.push_str(&format!("    view = State::{sp};\n"));
        }

        // Deadlock.
        if matches!(self.cfg.check_deadlock, Some(false)) {
            out.push_str("    deadlock = false;\n");
        }

        out.push_str("}\n");
    }

    /// A CHOOSE may have no witness. Substitute it and dependent definitions
    /// at their use sites, before lifting guards or combining sibling actions.
    /// A sibling conjunct is outside the LET and must not be rewritten.
    fn action_let_bindings<'d>(
        &self,
        defs: &'d [OpDef],
        body: &Expr,
        preceding: &[Expr],
    ) -> (Vec<&'d OpDef>, HashMap<String, Expr>) {
        // Work backwards from the action, including guards. An unused
        // definition can hide a failing choice arbitrarily far down a call
        // chain. Dropping it needs no expansion of the callee's body.
        let mut live = HashSet::new();
        free_idents(body, &mut live);
        for def in defs.iter().rev() {
            if live.contains(&def.name) {
                free_idents(&def.body, &mut live);
            }
        }
        // An alias of a state variable denotes an expression, not a snapshot.
        // Resolve primed aliases before scheduling dependent assignments so
        // that alias' reads the same successor field as the variable itself.
        let mut primed = HashSet::new();
        primed_refs(body, &mut primed);
        for def in defs.iter().rev().filter(|d| d.params.is_empty()) {
            primed_refs(&def.body, &mut primed);
            if primed.contains(&def.name)
                && let ExprKind::Ident(name) = &def.body.kind
            {
                primed.insert(name.clone());
            }
        }
        let mut eager = Vec::new();
        let mut lazy = HashMap::new();
        for def in defs.iter().filter(|d| d.params.is_empty() && live.contains(&d.name)) {
            let mut refs = HashSet::new();
            free_idents(&def.body, &mut refs);
            // A state lookup can be undefined until a later guard checks
            // its domain. Substitute the read at its demand sites instead
            // of evaluating it on entry to the action.
            let partial_read = matches!(&def.body.kind,
                ExprKind::FuncApply { base, .. }
                if matches!(&base.kind, ExprKind::Ident(n)
                    if matches!(self.env.vars.get(n), Some(Ty::Map(..) | Ty::Seq(_)))));
            // A successful strict guard already evaluated the same read.
            // Keep its LET binding shared. Inlining every dependent helper
            // can otherwise multiply the size of a handler exponentially.
            let already_read = partial_read
                && preceding.iter().any(|guard| {
                    if is_action_expr(guard, self.env) {
                        return false;
                    }
                    let ExprKind::Infix(InfixOp::Eq | InfixOp::Neq, lhs, _) = &guard.kind else {
                        return false;
                    };
                    let mut read = lhs.as_ref();
                    while let ExprKind::FieldAccess(base, _) = &read.kind {
                        read = base;
                    }
                    fn indexed_name(expr: &Expr) -> Option<(&str, &str)> {
                        let ExprKind::FuncApply { base, args } = &expr.kind else { return None };
                        let [index] = args.as_slice() else { return None };
                        match (&base.kind, &index.kind) {
                            (ExprKind::Ident(map), ExprKind::Ident(key)) => Some((map, key)),
                            _ => None,
                        }
                    }
                    indexed_name(read).is_some_and(|(map, key)| {
                        indexed_name(&def.body) == Some((map, key))
                            && !defs.iter().any(|d| d.name == key || d.name == map)
                    })
                });
            let primed_alias = primed.contains(&def.name)
                && matches!(&def.body.kind, ExprKind::Ident(n) if self.var_set.contains(n.as_str()));
            if primed_alias
                || (partial_read && !already_read)
                || refs.iter().any(|name| lazy.contains_key(name))
                || self.expr_may_choose(&def.body, 0)
            {
                lazy.insert(def.name.clone(), subst_expr(&def.body, &lazy));
            } else {
                eager.push(def);
            }
        }
        (eager, lazy)
    }

    fn expr_may_choose(&self, expr: &Expr, depth: usize) -> bool {
        if depth > 4 {
            return false;
        }
        let nested = |e: &Expr| self.expr_may_choose(e, depth);
        match &expr.kind {
            ExprKind::Choose { .. } => true,
            ExprKind::Ident(n) => self
                .defs
                .get(n.as_str())
                .is_some_and(|d| d.params.is_empty() && self.expr_may_choose(&d.body, depth + 1)),
            ExprKind::Apply { callee, args } => {
                let in_callee = match &callee.kind {
                    ExprKind::Ident(n) if n == "Assert" && !self.defs.contains_key("Assert") => {
                        true
                    }
                    ExprKind::Ident(n) => self
                        .defs
                        .get(n.as_str())
                        .is_some_and(|d| self.expr_may_choose(&d.body, depth + 1)),
                    _ => self.expr_may_choose(callee, depth + 1),
                };
                in_callee || args.iter().any(nested)
            }
            ExprKind::Prefix(_, e)
            | ExprKind::Postfix(_, e)
            | ExprKind::FieldAccess(e, _)
            | ExprKind::ModuleRef { op: e, .. }
            | ExprKind::UnboundedQuant { body: e, .. }
            | ExprKind::TemporalQuant { body: e, .. }
            | ExprKind::Lambda { body: e, .. } => nested(e),
            ExprKind::Infix(_, a, b)
            | ExprKind::FuncSet { domain: a, codomain: b }
            | ExprKind::Fairness { vars: a, action: b, .. }
            | ExprKind::Stutter { action: a, vars: b, .. } => nested(a) || nested(b),
            ExprKind::Case { arms, other } => {
                arms.iter().any(|(g, v)| nested(g) || nested(v))
                    || other.as_deref().is_some_and(nested)
            }
            ExprKind::Quant { bounds, body, .. }
            | ExprKind::SetMap { bounds, expr: body }
            | ExprKind::FuncLit { bounds, body } => {
                bounds.iter().any(|b| nested(&b.domain)) || nested(body)
            }
            ExprKind::SetFilter { bound, filter } => nested(&bound.domain) || nested(filter),
            ExprKind::RecordLit(fields) | ExprKind::RecordSet(fields) => {
                fields.iter().any(|(_, v)| nested(v))
            }
            ExprKind::Except { base, updates } => {
                nested(base)
                    || updates.iter().any(|u| {
                        u.path.iter().any(
                            |step| matches!(step, ExceptStep::Index(ix) if ix.iter().any(nested)),
                        ) || nested(&u.value)
                    })
            }
            ExprKind::If { cond, then_br, else_br } => {
                nested(cond) || nested(then_br) || nested(else_br)
            }
            ExprKind::Let { defs, body } => defs.iter().any(|d| nested(&d.body)) || nested(body),
            ExprKind::FuncApply { base, args } => nested(base) || args.iter().any(nested),
            ExprKind::TupleLit(xs)
            | ExprKind::SetLit(xs)
            | ExprKind::ConjList(xs)
            | ExprKind::DisjList(xs) => xs.iter().any(nested),
            ExprKind::Bool(_)
            | ExprKind::Int(_)
            | ExprKind::Str(_)
            | ExprKind::NatSet
            | ExprKind::IntSet
            | ExprKind::BoolSet
            | ExprKind::StrSet
            | ExprKind::PrevFuncVal
            | ExprKind::Unsupported(_) => false,
        }
    }

    // Each variant has its own arity. Match the value once, even for
    // Len, so a demanded failure in the scrutinee stays observable.
    fn tuple_sum_arms(
        &self,
        sum: &str,
        mut project: impl FnMut(&[Ty]) -> Option<String>,
    ) -> Option<String> {
        let mut arms = Vec::new();
        for (ctor, ty) in &self.env.sums.get(sum)?.variants {
            let Ty::Tuple(items) = ty else { return None };
            let ctor = self.env.format_ctor(sum, ctor);
            arms.push(format!("{ctor} {{ val }} => ({})", project(items)?));
        }
        (!arms.is_empty()).then(|| arms.join(", "))
    }

    // A shorter variant fails only when selected. All variants with
    // this position must agree on the type of a general read.
    fn tuple_sum_field(&self, sum: &str, index: usize) -> Option<Ty> {
        let mut field = None;
        for (_, ty) in &self.env.sums.get(sum)?.variants {
            let Ty::Tuple(items) = ty else { return None };
            let Some(item) = items.get(index) else { continue };
            if field.is_some_and(|other| item != other) {
                return None;
            }
            field = Some(item);
        }
        field.cloned()
    }

    // TLC rejects equality between a sequence and an integer. Use the
    // peer type only for this comparison. An independent read of the
    // same position may legitimately yield a sequence.
    fn emit_equality_operand(&mut self, expr: &Expr, scope: &Scope, target: Option<&Ty>) -> String {
        if target.is_some_and(Ty::is_int_like)
            && let ExprKind::FuncApply { base, args } = &expr.kind
            && let [arg] = args.as_slice()
            && let ExprKind::Int(n) = arg.kind
            && n > 0
            && let Some(Ty::Sum(sum)) = self.guess_expr_ty(base, scope)
        {
            let index = (n - 1) as usize;
            let mut has_integer = false;
            let mut has_sequence = false;
            let arms = self.tuple_sum_arms(&sum, |items| match items.get(index)? {
                ty if ty.is_int_like() => {
                    has_integer = true;
                    Some(format!("val.{index}"))
                }
                Ty::Seq(_) => {
                    has_sequence = true;
                    Some(missing_field_value(&Ty::Int))
                }
                _ => None,
            });
            if has_integer
                && has_sequence
                && let Some(arms) = arms
            {
                let input = self.emit_expr(base, scope, None);
                return format!("(match {input} {{ {arms} }})");
            }
        }
        self.emit_expr(expr, scope, target)
    }

    fn emit_projected_tuple_index(
        &mut self,
        base: &Expr,
        index: &Expr,
        comps: &[Ty],
        tla_index: i64,
        scope: &Scope,
    ) -> String {
        let src = fresh_local_name("_tup", scope);
        let key = fresh_local_name("_idx", scope);
        let base_s = self.emit_expr(base, scope, None);
        let key_s = self.emit_expr(index, scope, Some(&Ty::Int));
        let field = (tla_index - 1) as usize;
        let mut arms = Vec::new();
        for (i, ty) in comps.iter().enumerate() {
            let has = match ty {
                Ty::Tuple(ts) => field < ts.len(),
                Ty::Seq(_) => true,
                _ => false,
            };
            if !has {
                continue;
            }
            let access = match ty {
                Ty::Seq(_) => format!("{src}.{i}[{field}]"),
                _ => format!("{src}.{i}.{field}"),
            };
            arms.push(format!("if {key} == {} {{ {access} }}", i + 1));
        }
        let missing = "choose _missing_index in {} { false }";
        let body = if arms.is_empty() {
            missing.to_string()
        } else {
            format!("{} else {{ {missing} }}", arms.join(" else "))
        };
        format!("{{ let {src} = {base_s}; let {key} = {key_s}; {body} }}")
    }

    fn emit_dynamic_tuple_index(
        &mut self,
        base: &Expr,
        index: &Expr,
        comps: &[Ty],
        scope: &Scope,
    ) -> String {
        let src = fresh_local_name("_tup", scope);
        let key = fresh_local_name("_idx", scope);
        let base_s = self.emit_expr(base, scope, None);
        let key_s = self.emit_expr(index, scope, Some(&Ty::Int));
        let mut arms = Vec::new();
        for (i, _) in comps.iter().enumerate() {
            arms.push(format!("if {key} == {} {{ {src}.{i} }}", i + 1));
        }
        let missing = "choose _missing_index in {} { false }";
        format!(
            "{{ let {src} = {base_s}; let {key} = {key_s}; {} else {{ {missing} }} }}",
            arms.join(" else ")
        )
    }

    fn emit_split_var_value(&self, sv: &SplitTagVar, scope: &Scope) -> String {
        let parts: Vec<String> = sv
            .tags
            .values()
            .filter(|b| b.struct_name.is_some())
            .map(|b| {
                if scope.in_state_method {
                    format!("self.{}", b.field_name)
                } else {
                    b.field_name.clone()
                }
            })
            .collect();
        match parts.as_slice() {
            [] => "{}".into(),
            [one] => one.clone(),
            _ => format!("({}", parts.join(" | ") + ")"),
        }
    }

    fn expand_tuple_operators(&self, expr: &Expr, depth: usize) -> Expr {
        if depth == 0 {
            return expr.clone();
        }
        let expr = if let ExprKind::Ident(name) = &expr.kind
            && let Some(def) = self.defs.get(name.as_str())
            && def.params.is_empty()
            && matches!(def.body.kind, ExprKind::TupleLit(_))
        {
            def.body.clone()
        } else {
            expr.clone()
        };
        match &expr.kind {
            ExprKind::TupleLit(items) => Expr::new(
                ExprKind::TupleLit(
                    items.iter().map(|item| self.expand_tuple_operators(item, depth - 1)).collect(),
                ),
                expr.span,
            ),
            _ => expr,
        }
    }

    fn view_expr<'e>(&self, vars: &'e Expr, scope: &Scope) -> &'e Expr
    where
        'a: 'e,
    {
        if let ExprKind::Ident(n) = &vars.kind
            && !scope.locals.contains_key(n)
            && !scope.temporal_vars.contains_key(n)
            && let Some(&def) = self.defs.get(n.as_str())
            && def.params.is_empty()
        {
            &def.body
        } else {
            vars
        }
    }

    // Only a tuple of bare variables (possibly nested or aliased)
    // can stand for the full state. A computed component can lose
    // information or fault, even alongside every variable.
    fn full_state_view(&self, view: &Expr, scope: &Scope) -> bool {
        let mut pending = vec![view];
        let mut expanded = HashSet::new();
        let mut fields = HashSet::new();
        while let Some(part) = pending.pop() {
            match &part.kind {
                ExprKind::TupleLit(items) => pending.extend(items),
                ExprKind::Ident(n)
                    if !scope.temporal_vars.contains_key(n) && !scope.locals.contains_key(n) =>
                {
                    if self.var_set.contains(n.as_str()) {
                        fields.insert(n);
                    } else if let Some(def) = self.defs.get(n.as_str())
                        && def.params.is_empty()
                        && !def.is_recursive
                        && !self.env.cfg_overrides.contains_key(n)
                    {
                        if expanded.insert(n) {
                            pending.push(&def.body);
                        }
                    } else {
                        return false;
                    }
                }
                _ => return false,
            }
        }
        !fields.is_empty() && fields.len() == self.var_set.len()
    }

    fn emit_view(&mut self, view: &Expr, scope: &Scope) -> String {
        // The empty tuple is a constant view. For other views both operands
        // come from the same expression, so neither supplies an element type.
        if matches!(&view.kind, ExprKind::TupleLit(xs) if xs.is_empty()) {
            return "false".into();
        }
        // A projection of an empty sequence has no possible result. Supply
        // the inferred view type, but leave the operation itself in place:
        // if the action needs the view, evaluating it must still fail.
        fn projects_empty(expr: &Expr, builtin_head: bool) -> bool {
            match &expr.kind {
                ExprKind::Apply { callee, args }
                    if builtin_head
                        && matches!(&callee.kind, ExprKind::Ident(n) if n == "Head") =>
                {
                    matches!(args.as_slice(), [arg] if matches!(&arg.kind, ExprKind::TupleLit(xs) if xs.is_empty()))
                }
                ExprKind::FuncApply { base, .. } => {
                    matches!(&base.kind, ExprKind::TupleLit(xs) if xs.is_empty())
                }
                ExprKind::TupleLit(items) => {
                    items.iter().any(|item| projects_empty(item, builtin_head))
                }
                _ => false,
            }
        }
        let expanded = self.expand_tuple_operators(view, 8);
        let value = self.emit_expr(&expanded, scope, None);
        if projects_empty(view, self.is_builtin_call("Head"))
            && let Some(ty) = self.guess_expr_ty(view, scope)
        {
            let name = fresh_local_name("_view", scope);
            return format!("{{ let {name}: {} = {value}; {name} }}", ty.render());
        }
        value
    }

    // The model's changes function takes only State. If the projection
    // uses a quantifier variable, write the fairness formula inside the
    // quantifier so the witness and the taken step see the same binding.
    fn view_captures_binder(view: &Expr, scope: &Scope) -> bool {
        if scope.locals.is_empty() || matches!(view.kind, ExprKind::Ident(_)) {
            return false;
        }
        let mut ids = HashSet::new();
        free_idents(view, &mut ids);
        // Temporal variables are also locals, but have their own value
        // on the successor. They are not fixed indices.
        ids.iter().any(|n| scope.locals.contains_key(n) && !scope.temporal_vars.contains_key(n))
    }

    fn fairness_changes(&mut self, vars: &Expr, scope: &Scope) -> String {
        let view = self.view_expr(vars, scope);
        if self.full_state_view(view, scope) {
            return String::new();
        }
        // In all i in D { ... }, the value of i is fixed across an edge.
        // Model fairness projections cannot capture the enclosing binder.
        if let ExprKind::Ident(n) = &view.kind
            && scope.locals.contains_key(n)
            && !scope.temporal_vars.contains_key(n)
        {
            return ", changes: fn(st: State) { false }".into();
        }
        let mut current = scope.clone();
        current.in_state_method = true;
        current.in_step_prop = false;
        let value = replace_standalone_self(&self.emit_view(view, &current));
        format!(", changes: fn(st: State) {{ {value} }}")
    }

    // Only use a concrete update when every field is bound on every
    // branch. In particular a reference to x' in a guard is not a binding.
    fn complete_fair_action(&self, action: &Expr) -> bool {
        !self.var_set.is_empty() && self.var_set.iter().all(|v| Self::binds_field(action, v))
    }

    fn binds_field(action: &Expr, field: &str) -> bool {
        fn binds(e: &Expr, v: &str) -> bool {
            match &e.kind {
                ExprKind::Prefix(PrefixOp::Unchanged, vars) => unchanged(vars, v),
                ExprKind::Infix(InfixOp::Eq | InfixOp::In, lhs, _) => {
                    matches!(&lhs.kind, ExprKind::Postfix(PostfixOp::Prime, inner)
                        if matches!(&inner.kind, ExprKind::Ident(n) if n == v))
                }
                ExprKind::ConjList(xs) => xs.iter().any(|x| binds(x, v)),
                ExprKind::DisjList(xs) => !xs.is_empty() && xs.iter().all(|x| binds(x, v)),
                ExprKind::Infix(InfixOp::And, a, b) => binds(a, v) || binds(b, v),
                ExprKind::Infix(InfixOp::Or, a, b) => binds(a, v) && binds(b, v),
                ExprKind::If { then_br, else_br, .. } => binds(then_br, v) && binds(else_br, v),
                ExprKind::Quant { kind: QuantKind::Exists, body, .. } => binds(body, v),
                _ => false,
            }
        }
        fn unchanged(e: &Expr, v: &str) -> bool {
            match &e.kind {
                ExprKind::Ident(n) => n == v,
                ExprKind::TupleLit(xs) => xs.iter().any(|x| unchanged(x, v)),
                _ => false,
            }
        }
        binds(action, field)
    }

    // WF_x(A) and SF_x(A) can refer to just one part of Next. If A
    // binds x, it can witness a change to x independently of fields
    // supplied by another conjunct. A full State update would require
    // those fields too, or accidentally restrict them to stuttering.
    fn projected_action(&self, action: &Expr, vars: &Expr, scope: &Scope) -> bool {
        if self.complete_fair_action(action) {
            return false;
        }
        // A tuple projection requires a witness for every component.
        // Other fields may change on the same edge (e.g. a process step
        // running alongside an independent action of another process).
        let fields = match &vars.kind {
            ExprKind::TupleLit(xs) if !xs.is_empty() => xs.as_slice(),
            _ => std::slice::from_ref(vars),
        };
        // Constants need no successor binding, but may fault. Keep them
        // inside the full tuple comparison after the action has succeeded.
        let mut projected = false;
        fields.iter().all(|item| {
            let ExprKind::Ident(v) = &item.kind else {
                if self.constant_fair_view(item, scope) {
                    return true;
                }
                // A changing field need not change a computed projection
                // (x % 1), and another field (x + y) might be unbound.
                // Compare the actual expressions in the witness search.
                // Only direct variable reads are primed by prime_state_vars.
                let mut refs = HashSet::new();
                free_idents(item, &mut refs);
                if !self.is_step_pred_expr(action)
                    || refs.iter().any(|n| {
                        scope.temporal_vars.contains_key(n)
                            || self.env.ops.get(n).is_some_and(|op| op.uses_state)
                    })
                {
                    return false;
                }
                projected = true;
                return true;
            };
            if !self.var_set.contains(v.as_str()) || scope.locals.contains_key(v) {
                return self.constant_fair_view(item, scope);
            }
            projected = true;
            // For a partial CASE use the exact ENABLED search. A missing OTHER
            // is an error. A disabled branch can never supply a witness.
            if let ExprKind::Case { arms, other } = &action.kind {
                let binds =
                    |e: &Expr| matches!(e.kind, ExprKind::Bool(false)) || Self::binds_field(e, v);
                return arms.iter().all(|(_, a)| binds(a)) && other.as_deref().is_none_or(binds);
            }
            Self::binds_field(action, v)
        }) && projected
    }

    fn bare_fair_view(&self, view: &Expr, scope: &Scope) -> bool {
        let bare = |e: &Expr| {
            matches!(&e.kind, ExprKind::Ident(n)
            if self.var_set.contains(n.as_str()) && !scope.locals.contains_key(n))
        };
        match &view.kind {
            ExprKind::TupleLit(xs) => !xs.is_empty() && xs.iter().all(bare),
            _ => bare(view),
        }
    }

    fn constant_fair_view(&self, view: &Expr, scope: &Scope) -> bool {
        let mut ids = HashSet::new();
        free_idents(view, &mut ids);
        !ids.iter().any(|n| {
            scope.temporal_vars.contains_key(n)
                || (!scope.locals.contains_key(n)
                    && (self.var_set.contains(n.as_str())
                        || self.env.ops.get(n).is_some_and(|op| op.uses_state)))
        })
    }

    // A state-only arm of a disjunction also permits arbitrary successors.
    // A concrete update would lose any changing edge taken through that arm.
    fn needs_fairness_formula(&self, f: &FairnessSpec) -> bool {
        let action = &f.action;
        if f.instance_guard.is_some() || !f.shadowed.is_empty() || !self.is_step_pred_expr(action) {
            return true;
        }
        let expanded = self.inline_step_action(action, 8);
        let mut scope = Scope::new(false);
        for bound in &f.binders {
            for name in bound.pats.iter().flat_map(BoundPat::names) {
                scope.locals.insert(name.to_owned(), to_snake(name));
            }
        }
        if Self::view_captures_binder(&f.vars, &scope)
            || self.projected_action(&expanded, self.view_expr(&f.vars, &scope), &scope)
        {
            return true;
        }
        let arms = split_disjuncts(&expanded);
        arms.len() > 1
            && arms
                .iter()
                .any(|arm| !self.is_step_pred_expr(arm) && !self.has_complete_case_action(arm))
    }

    // A guarded CASE can call named actions without a syntactic prime.
    // Only treat it as a concrete update when every branch binds all fields.
    fn has_complete_case_action(&self, arm: &Expr) -> bool {
        split_conjuncts(arm).iter().any(|clause| {
            let ExprKind::Case { arms, other: Some(other) } = &clause.kind else {
                return false;
            };
            let complete = |e| self.complete_fair_action(&self.inline_step_action(e, 8));
            complete(other) && arms.iter().all(|(_, branch)| complete(branch))
        })
    }

    fn emit_fairness_binders(&mut self, bounds: &[QuantBound], scope: &mut Scope) -> String {
        // Each inner domain may reference earlier binders, e.g. d in Peers(s).
        let mut parts = Vec::new();
        for bound in bounds {
            let mut outer = scope.clone();
            outer.in_state_method = false;
            parts.push(self.emit_binders_into(std::slice::from_ref(bound), &outer, scope));
        }
        parts.join(", ")
    }

    fn emit_guard_assumption(&mut self, f: FairnessSpec) -> String {
        let mut scope = Scope::new(false);
        let bs = self.emit_fairness_binders(&f.binders, &mut scope);
        // A FALSE action has no enabled, nonstuttering step for any
        // subscript. It therefore imposes no weak or strong fairness duty.
        if matches!(f.action.kind, ExprKind::Bool(false)) {
            let clause = "always(fn(st: State) { true })";
            return if f.binders.is_empty() {
                clause.into()
            } else {
                format!("all {bs} {{ {clause} }}")
            };
        }
        let view = self.view_expr(&f.vars, &scope);
        // For a free successor a projected variable can change. A
        // computed view can mention a variable and still be constant.
        // Assuming it can change would remove fair behaviors.
        let selector = |v: &Expr| {
            matches!(&v.kind, ExprKind::Ident(n) if self.var_set.contains(n.as_str())
                && !scope.locals.contains_key(n))
        };
        let expanded = self.inline_step_action(&f.action, 8);
        let witness = self.projected_action(&expanded, view, &scope)
            || (Self::view_captures_binder(&f.vars, &scope)
                && self.complete_fair_action(&expanded));
        if f.instance_guard.is_none()
            && f.shadowed.is_empty()
            && !witness
            && !selector(view)
            && !matches!(&view.kind, ExprKind::TupleLit(xs) if xs.iter().any(selector))
            && !self.constant_fair_view(view, &scope)
        {
            return self.unresolved_expr(
                "fairness assumption with an unprimed action and a computed view needs explicit successor bindings".into(),
            );
        }
        if f.instance_guard.is_none()
            && f.shadowed.is_empty()
            && !witness
            && self.is_step_pred_expr(&f.action)
        {
            // Mixed disjunctions share a single enabledness test. For one
            // projected field each equality or choice determines that test.
            if self.var_set.len() != 1
                || split_disjuncts(&expanded).iter().any(|a| {
                    self.is_step_pred_expr(a)
                        && !matches!(&a.kind,
                        ExprKind::Infix(InfixOp::Eq | InfixOp::In, _, rhs)
                        if self.complete_fair_action(a) && !self.is_step_pred_expr(rhs))
                })
            {
                return self.unresolved_expr(
                    "fairness mixing a state predicate with a compound action needs explicit successor bindings".into()
                );
            }
        }
        let span = f.action.span;
        let fair = Expr::new(
            ExprKind::Fairness {
                strong: f.strong,
                shadowed: f.shadowed,
                instance_guard: f.instance_guard,
                vars: Box::new(f.vars),
                action: Box::new(f.action),
            },
            span,
        );
        let clause = self.emit_temporal_expr_in(&fair, &scope);
        if f.binders.is_empty() { clause } else { format!("all {bs} {{ {clause} }}") }
    }

    fn inline_fairness(&mut self, kw: &str, action: &Expr, vars: &Expr, scope: &Scope) -> String {
        let changes = self.fairness_changes(vars, scope);
        let act = replace_standalone_self(&self.emit_action_expr(action, scope));
        format!("{kw}(fn(st: State) {{ {act} }}{changes})")
    }

    fn emit_fairness(&mut self, f: &FairnessSpec) -> String {
        let kw = if f.strong { "strongly_fair" } else { "weakly_fair" };
        let mut scope = Scope::new(true);
        let bs = self.emit_fairness_binders(&f.binders, &mut scope);
        if f.binders.is_empty()
            && let ExprKind::Ident(n) = &f.action.kind
            && let Some(sp) = self.op_names.get(n)
        {
            // Conditional actions can be inlined into Next without a named
            // method. Only construct a fairness successor if every arm binds
            // every field. A missing assignment is not an implicit UNCHANGED.
            if self.inline_subactions.contains(n) {
                let expanded = self.inline_step_action(&f.action, 8);
                if self.complete_fair_action(&expanded) {
                    return self.inline_fairness(kw, &expanded, &f.vars, &scope);
                }
                return self.unresolved_expr(format!(
                    "inlined fairness action {n} needs explicit successor bindings"
                ));
            }
            let sp = sp.clone();
            let changes = self.fairness_changes(&f.vars, &scope);
            return format!("{kw}(State::{sp}{changes})");
        }
        let clause = self.inline_fairness(kw, &f.action, &f.vars, &scope);
        if f.binders.is_empty() { clause } else { format!("all {bs} {{ {clause} }}") }
    }
}

/// Stands for a set the importer cannot write. It does not typecheck, so no model is checked with
/// the set left empty, and code that tries a set before using it can see the TODO.
fn unwritten_set(what: &str) -> String {
    format!("/* TODO: set of {what} */ _unresolved_tla_expression()")
}

fn replace_standalone_self(src: &str) -> String {
    let s = src.replace("self.", "st.").replace("..self", "..st").replace("Self {", "State {");
    let bytes = s.as_bytes();
    let mut out = String::with_capacity(s.len());
    let mut i = 0;
    while i < bytes.len() {
        if s[i..].starts_with("self") {
            let prev_ok = i == 0 || !(bytes[i - 1].is_ascii_alphanumeric() || bytes[i - 1] == b'_');
            let next_i = i + 4;
            let next_ok = next_i >= bytes.len()
                || !(bytes[next_i].is_ascii_alphanumeric() || bytes[next_i] == b'_');
            if prev_ok && next_ok {
                out.push_str("st");
                i = next_i;
                continue;
            }
        }
        let ch = s[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

// String literals are generally context-sensitive. In a sum that stores
// strings directly they need the string constructor. Arithmetic likewise
// has an integer result even when its operands came from other domains.
fn scalar_syntax(e: &Expr) -> Option<Ty> {
    match e.kind {
        ExprKind::Str(_) => Some(Ty::Str),
        ExprKind::Prefix(PrefixOp::Neg, _)
        | ExprKind::Infix(
            InfixOp::Add | InfixOp::Sub | InfixOp::Mul | InfixOp::Div | InfixOp::Mod | InfixOp::Pow,
            _,
            _,
        ) => Some(Ty::Int),
        _ => None,
    }
}

// A missing record field is a demanded evaluation error. Choosing from
// an empty set keeps that error lazy even when the field type is infinite.
fn missing_field_value(ty: &Ty) -> String {
    format!("{{ let _absent: Set<{}> = {{}}; choose _missing in _absent {{ true }} }}", ty.render())
}

fn contains_action_case(e: &Expr, env: &TypeEnv) -> bool {
    match &e.kind {
        ExprKind::Case { arms, other } => {
            arms.iter().any(|(_, action)| is_action_expr(action, env))
                || other.as_deref().is_some_and(|o| is_action_expr(o, env))
        }
        ExprKind::If { then_br, else_br, .. } => {
            contains_action_case(then_br, env) || contains_action_case(else_br, env)
        }
        ExprKind::Let { body, .. } | ExprKind::Quant { kind: QuantKind::Exists, body, .. } => {
            contains_action_case(body, env)
        }
        ExprKind::ConjList(xs) | ExprKind::DisjList(xs) => {
            xs.iter().any(|x| contains_action_case(x, env))
        }
        ExprKind::Infix(InfixOp::Or | InfixOp::And, a, b) => {
            contains_action_case(a, env) || contains_action_case(b, env)
        }
        _ => false,
    }
}

/// The integer specializations in FiniteSetsExt and Functions both start at zero.
/// Use lexical formals instead of resolving a user operator named Add.
fn integer_sum_args(domain: &Expr) -> [Expr; 3] {
    let span = domain.span;
    let term = |name: &str| Box::new(Expr::new(ExprKind::Ident(name.into()), span));
    let add = ExprKind::Infix(InfixOp::Add, term("$a"), term("$b"));
    let lambda = ExprKind::Lambda {
        params: vec!["$a".into(), "$b".into()],
        body: Box::new(Expr::new(add, span)),
    };
    [Expr::new(lambda, span), Expr::new(ExprKind::Int(0), span), domain.clone()]
}

fn has_unknown(t: &Ty) -> bool {
    match t {
        Ty::Unknown(_) | Ty::Var(_) => true,
        Ty::Set(x) | Ty::Seq(x) | Ty::Option(x) => has_unknown(x),
        Ty::Map(k, v) => has_unknown(k) || has_unknown(v),
        Ty::Tuple(ts) => ts.iter().any(has_unknown),
        _ => false,
    }
}

fn fresh_local_name(raw: &str, scope: &Scope) -> String {
    let base = to_snake(raw);
    // A nested structural check can use the same synthetic name (e.g. _k)
    // while its operand still references the outer binding.
    let collides = |cand: &str| {
        scope.reserved_locals.contains(cand) || scope.locals.values().any(|v| v == cand)
    };
    if !collides(&base) {
        return base;
    }
    let mut cand = format!("{base}_");
    let mut n = 2usize;
    while collides(&cand) {
        cand = format!("{base}_{n}");
        n += 1;
    }
    cand
}

fn bind_pat_into(pat: &BoundPat, scope: &mut Scope) -> String {
    match pat {
        BoundPat::Ident(n) => {
            let sp = fresh_local_name(n, scope);
            scope.locals.insert(n.clone(), sp.clone());
            sp
        }
        BoundPat::Tuple(ns) => {
            let ps: Vec<String> = ns
                .iter()
                .map(|n| {
                    let sp = fresh_local_name(n, scope);
                    scope.locals.insert(n.clone(), sp.clone());
                    sp
                })
                .collect();
            format!("({})", ps.join(", "))
        }
    }
}

fn bind_pat_typed(pat: &BoundPat, ty: &Ty, scope: &mut Scope) -> String {
    match pat {
        BoundPat::Ident(n) => {
            let sp = fresh_local_name(n, scope);
            scope.locals.insert(n.clone(), sp.clone());
            scope.local_tys.insert(n.clone(), ty.clone());
            sp
        }
        BoundPat::Tuple(ns) => {
            let ps: Vec<String> = ns
                .iter()
                .enumerate()
                .map(|(i, n)| {
                    let sp = fresh_local_name(n, scope);
                    scope.locals.insert(n.clone(), sp.clone());
                    if let Ty::Tuple(ts) = ty
                        && let Some(t) = ts.get(i)
                    {
                        scope.local_tys.insert(n.clone(), t.clone());
                    }
                    sp
                })
                .collect();
            format!("({})", ps.join(", "))
        }
    }
}

fn topo_sort_primed_assigns(
    assigns: &[(String, Expr)],
    deps: &[HashSet<String>],
) -> Vec<(String, Expr)> {
    let mut result = Vec::with_capacity(assigns.len());
    let mut emitted: HashSet<String> = HashSet::new();
    let mut remaining: Vec<(String, Expr)> = assigns.to_vec();
    let mut remaining_deps: Vec<HashSet<String>> = deps.to_vec();

    while !remaining.is_empty() {
        let mut progressed = false;
        let mut i = 0;
        while i < remaining.len() {
            let pending_dep = remaining_deps[i]
                .iter()
                .any(|d| remaining.iter().any(|(v, _)| v == d) && !emitted.contains(d));
            if !pending_dep {
                let item = remaining.remove(i);
                remaining_deps.remove(i);
                emitted.insert(item.0.clone());
                result.push(item);
                progressed = true;
            } else {
                i += 1;
            }
        }
        if !progressed {
            // Cycle fallback: emit in original order.
            result.extend(remaining);
            break;
        }
    }
    result
}

fn expr_has_temporal(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Prefix(PrefixOp::Always | PrefixOp::Eventually, _)
        | ExprKind::Infix(InfixOp::LeadsTo | InfixOp::Guarantees, _, _)
        | ExprKind::TemporalQuant { .. }
        | ExprKind::Stutter { .. }
        | ExprKind::Fairness { .. } => true,
        ExprKind::Let { defs, body } if defs.iter().all(|d| d.params.is_empty()) => {
            expr_has_temporal(body)
        }
        ExprKind::Prefix(_, e) => expr_has_temporal(e),
        ExprKind::Infix(_, a, b) => expr_has_temporal(a) || expr_has_temporal(b),
        ExprKind::ConjList(xs) | ExprKind::DisjList(xs) => xs.iter().any(expr_has_temporal),
        ExprKind::Quant { body, .. } | ExprKind::UnboundedQuant { body, .. } => {
            expr_has_temporal(body)
        }
        ExprKind::If { cond, then_br, else_br } => {
            expr_has_temporal(cond) || expr_has_temporal(then_br) || expr_has_temporal(else_br)
        }
        _ => false,
    }
}

fn expr_has_temporal_ext(expr: &Expr, defs: &HashMap<&str, &OpDef>, depth: usize) -> bool {
    if depth > 8 {
        return false;
    }
    match &expr.kind {
        ExprKind::Infix(InfixOp::Guarantees, _, _) | ExprKind::TemporalQuant { .. } => true,
        ExprKind::Ident(n) => defs.get(n.as_str()).is_some_and(|d| {
            d.params.is_empty() && expr_has_temporal_ext(&d.body, defs, depth + 1)
        }),
        ExprKind::Prefix(_, e) => expr_has_temporal_ext(e, defs, depth + 1),
        ExprKind::Infix(_, a, b) => {
            expr_has_temporal_ext(a, defs, depth + 1) || expr_has_temporal_ext(b, defs, depth + 1)
        }
        ExprKind::ConjList(xs) | ExprKind::DisjList(xs) => {
            xs.iter().any(|x| expr_has_temporal_ext(x, defs, depth + 1))
        }
        ExprKind::Quant { body, .. } | ExprKind::UnboundedQuant { body, .. } => {
            expr_has_temporal_ext(body, defs, depth + 1)
        }
        ExprKind::If { cond, then_br, else_br } => {
            expr_has_temporal_ext(cond, defs, depth + 1)
                || expr_has_temporal_ext(then_br, defs, depth + 1)
                || expr_has_temporal_ext(else_br, defs, depth + 1)
        }
        _ => false,
    }
}

fn wrap_recv(rendered: &str, expr: &Expr) -> String {
    let already_wrapped = rendered.starts_with('(') && rendered.ends_with(')') && {
        let mut depth = 0i32;
        let mut wrapped = true;
        for (idx, ch) in rendered.char_indices() {
            match ch {
                '(' => depth += 1,
                ')' => {
                    depth -= 1;
                    if depth == 0 && idx + 1 < rendered.len() {
                        wrapped = false;
                        break;
                    }
                }
                _ => {}
            }
        }
        wrapped
    };
    let needs_wrap = !already_wrapped
        && (matches!(
            expr.kind,
            ExprKind::Infix(..)
                | ExprKind::Prefix(..)
                | ExprKind::If { .. }
                | ExprKind::Case { .. }
                | ExprKind::RecordLit(_)
        ) || (rendered.contains("..") && !rendered.starts_with('{')));
    if needs_wrap { format!("({rendered})") } else { rendered.to_string() }
}

// Sum constructors can introduce a braced record even for a plain TLA+
// identifier. Group the emitted guard so a constructor cannot be parsed
// as the beginning of the arm.
fn group_condition(guard: String) -> String {
    if guard.contains('{') { format!("({guard})") } else { guard }
}

// A computed view or primed expression is one operand of the
// surrounding operator even when it expands to a comparison itself.
fn group_compound(expr: &Expr, rendered: String) -> String {
    if matches!(expr.kind, ExprKind::Infix(..) | ExprKind::ConjList(_) | ExprKind::DisjList(_)) {
        format!("({rendered})")
    } else {
        rendered
    }
}

fn is_comparison_expr(expr: &Expr) -> bool {
    matches!(
        &expr.kind,
        ExprKind::Infix(
            InfixOp::Eq
                | InfixOp::Neq
                | InfixOp::Lt
                | InfixOp::Le
                | InfixOp::Gt
                | InfixOp::Ge
                | InfixOp::In
                | InfixOp::NotIn
                | InfixOp::SubsetEq,
            _,
            _
        )
    )
}

fn literal_integer_set(set: &Expr) -> bool {
    match &set.kind {
        ExprKind::SetLit(items) => !items.is_empty() && items.iter().all(literal_number),
        _ => crate::membership::literal_range_len(set).is_some(),
    }
}

fn literal_number(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Int(n) => i32::try_from(*n).is_ok(),
        ExprKind::Prefix(PrefixOp::Neg, n) => {
            matches!(n.kind, ExprKind::Int(v) if v >= 0 && i32::try_from(v).is_ok())
        }
        _ => false,
    }
}

fn flatten_cart_prod<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    if let ExprKind::Infix(InfixOp::CartProd, a, b) = &expr.kind {
        flatten_cart_prod(a, out);
        flatten_cart_prod(b, out);
    } else {
        out.push(expr);
    }
}

fn collect_type_names(ty: &Ty, out: &mut HashSet<String>) {
    match ty {
        Ty::Atom(n)
        | Ty::Alias(n)
        | Ty::Enum(n)
        | Ty::TaggedEnum(n)
        | Ty::Sum(n)
        | Ty::Struct(n) => {
            out.insert(n.clone());
        }
        Ty::Set(inner) | Ty::Seq(inner) | Ty::Option(inner) => collect_type_names(inner, out),
        Ty::Map(key, value) => {
            collect_type_names(key, out);
            collect_type_names(value, out);
        }
        Ty::Tuple(items) => {
            for item in items {
                collect_type_names(item, out);
            }
        }
        _ => {}
    }
}

// `foo(n-1)!h` is parsed as an identifier `n-1`. Recover a small arithmetic
// expression so the call is `foo_h(n - 1)`, not a free `n_1`.
fn recover_raw_instance_arg(name: &str) -> Option<Expr> {
    let text = name.trim();
    if !text.contains(['+', '-', '*', '/', '%', '(', ')']) {
        return None;
    }
    let (rest, expr) = parse_raw_arith(text)?;
    rest.trim().is_empty().then_some(expr)
}

fn parse_raw_arith(input: &str) -> Option<(&str, Expr)> {
    let (rest, mut expr) = parse_raw_term(input)?;
    let mut rest = rest;
    while let Some(op) = rest.trim_start().chars().next() {
        if op != '+' && op != '-' {
            break;
        }
        let after_op = rest.trim_start()[1..].trim_start();
        let (next, rhs) = parse_raw_term(after_op)?;
        let infix = if op == '+' { InfixOp::Add } else { InfixOp::Sub };
        expr = Expr::new(ExprKind::Infix(infix, Box::new(expr), Box::new(rhs)), raw_span());
        rest = next;
    }
    Some((rest, expr))
}

fn parse_raw_term(input: &str) -> Option<(&str, Expr)> {
    let (rest, mut expr) = parse_raw_atom(input)?;
    let mut rest = rest;
    while let Some(op) = rest.trim_start().chars().next() {
        if op != '*' && op != '/' && op != '%' {
            break;
        }
        let after_op = rest.trim_start()[1..].trim_start();
        let (next, rhs) = parse_raw_atom(after_op)?;
        let infix = match op {
            '*' => InfixOp::Mul,
            '/' => InfixOp::Div,
            _ => InfixOp::Mod,
        };
        expr = Expr::new(ExprKind::Infix(infix, Box::new(expr), Box::new(rhs)), raw_span());
        rest = next;
    }
    Some((rest, expr))
}

fn parse_raw_atom(input: &str) -> Option<(&str, Expr)> {
    let input = input.trim_start();
    if let Some(rest) = input.strip_prefix('(') {
        let (rest, expr) = parse_raw_arith(rest)?;
        let rest = rest.trim_start().strip_prefix(')')?;
        return Some((rest, expr));
    }
    let (neg, input) = if let Some(rest) = input.strip_prefix('-') {
        (true, rest.trim_start())
    } else {
        (false, input)
    };
    if input.starts_with(|c: char| c.is_ascii_digit()) {
        let end = input.find(|c: char| !c.is_ascii_digit()).unwrap_or(input.len());
        let mut n: i64 = input[..end].parse().ok()?;
        if neg {
            n = n.checked_neg()?;
        }
        return Some((&input[end..], Expr::new(ExprKind::Int(n), raw_span())));
    }
    if neg {
        return None;
    }
    let end = input.find(|c: char| !(c.is_ascii_alphanumeric() || c == '_')).unwrap_or(input.len());
    if end == 0 {
        return None;
    }
    Some((&input[end..], Expr::new(ExprKind::Ident(input[..end].to_string()), raw_span())))
}

fn raw_span() -> Span {
    Span { line: 1, col: 1, start: 0, end: 0 }
}

fn collect_referenced_ops(expr: &Expr, defs: &HashMap<String, &OpDef>, out: &mut HashSet<String>) {
    if let ExprKind::ModuleRef { prefix, op } = &expr.kind {
        if let Some(sub) = crate::infer::resolve_subexpr_ref(prefix, op, defs) {
            collect_referenced_ops(sub, defs, out);
        }
        return;
    }
    free_idents(expr, out);
    // Also traverse nested ModuleRef inside expressions.
    walk_module_refs(expr, defs, out);
}

fn walk_module_refs(expr: &Expr, defs: &HashMap<String, &OpDef>, out: &mut HashSet<String>) {
    match &expr.kind {
        ExprKind::ModuleRef { prefix, op } => {
            if let Some(sub) = crate::infer::resolve_subexpr_ref(prefix, op, defs) {
                collect_referenced_ops(sub, defs, out);
            }
        }
        ExprKind::Prefix(_, e) | ExprKind::Postfix(_, e) | ExprKind::FieldAccess(e, _) => {
            walk_module_refs(e, defs, out);
        }
        ExprKind::Infix(_, a, b) => {
            walk_module_refs(a, defs, out);
            walk_module_refs(b, defs, out);
        }
        ExprKind::ConjList(xs)
        | ExprKind::DisjList(xs)
        | ExprKind::SetLit(xs)
        | ExprKind::TupleLit(xs) => {
            for x in xs {
                walk_module_refs(x, defs, out);
            }
        }
        ExprKind::Apply { callee, args } => {
            walk_module_refs(callee, defs, out);
            for a in args {
                walk_module_refs(a, defs, out);
            }
        }
        ExprKind::Quant { bounds, body, .. } => {
            for b in bounds {
                walk_module_refs(&b.domain, defs, out);
            }
            walk_module_refs(body, defs, out);
        }
        ExprKind::If { cond, then_br, else_br } => {
            walk_module_refs(cond, defs, out);
            walk_module_refs(then_br, defs, out);
            walk_module_refs(else_br, defs, out);
        }
        ExprKind::Let { defs: ldefs, body } => {
            for d in ldefs {
                walk_module_refs(&d.body, defs, out);
            }
            walk_module_refs(body, defs, out);
        }
        _ => {}
    }
}

fn needs_unary_parens(expr: &Expr) -> bool {
    matches!(expr.kind, ExprKind::Infix(..) | ExprKind::ConjList(_) | ExprKind::DisjList(_))
}

fn prec(op: &InfixOp) -> u8 {
    match op {
        InfixOp::LeadsTo | InfixOp::Guarantees => 1,
        InfixOp::Implies => 2,
        InfixOp::Iff => 3,
        InfixOp::Or => 4,
        InfixOp::And => 5,
        InfixOp::Eq
        | InfixOp::Neq
        | InfixOp::Lt
        | InfixOp::Le
        | InfixOp::Gt
        | InfixOp::Ge
        | InfixOp::In
        | InfixOp::NotIn
        | InfixOp::SubsetEq => 6,
        InfixOp::Cup | InfixOp::Cap | InfixOp::SetMinus => 7,
        InfixOp::Range => 8,
        InfixOp::Add | InfixOp::Sub | InfixOp::Concat => 9,
        InfixOp::Mul | InfixOp::Div | InfixOp::Mod => 10,
        _ => 11,
    }
}

// A direct read along the strict left edge of a value expression. Stop at
// calls: a TLA+ operator need not evaluate any of its actual arguments.
fn first_value_read(mut expr: &Expr) -> Option<&str> {
    loop {
        expr = match &expr.kind {
            ExprKind::Ident(name) => return Some(name),
            ExprKind::If { cond, .. } => cond,
            ExprKind::FieldAccess(base, _) | ExprKind::FuncApply { base, .. } => base,
            ExprKind::Prefix(PrefixOp::Not, arg) => arg,
            ExprKind::Infix(
                InfixOp::And
                | InfixOp::Or
                | InfixOp::Implies
                | InfixOp::Gt
                | InfixOp::Lt
                | InfixOp::Ge
                | InfixOp::Le,
                left,
                _,
            ) => left,
            ExprKind::ConjList(xs) | ExprKind::DisjList(xs) => xs.first()?,
            _ => return None,
        };
    }
}

fn one_based_function(e: &Expr) -> Option<(&str, &Expr)> {
    if let ExprKind::FuncLit { bounds, body } = &e.kind
        && let [bound] = bounds.as_slice()
        && let [BoundPat::Ident(index)] = bound.pats.as_slice()
        && let ExprKind::Infix(InfixOp::Range, lo, _) = &bound.domain.kind
        && matches!(lo.kind, ExprKind::Int(1))
    {
        return Some((index, body));
    }
    None
}

// `[i \in lo..hi |-> body]` with a single integer key.
fn range_function_parts(e: &Expr) -> Option<(&str, &Expr, &Expr, &Expr)> {
    if let ExprKind::FuncLit { bounds, body } = &e.kind
        && let [bound] = bounds.as_slice()
        && let [BoundPat::Ident(index)] = bound.pats.as_slice()
        && let ExprKind::Infix(InfixOp::Range, lo, hi) = &bound.domain.kind
    {
        return Some((index, body, lo, hi));
    }
    None
}

fn range_function(e: &Expr) -> Option<(&str, &Expr)> {
    range_function_parts(e).map(|(index, body, _, _)| (index, body))
}

fn contains_division(e: &Expr) -> bool {
    let mut found = matches!(e.kind, ExprKind::Infix(InfixOp::Div | InfixOp::Mod, _, _));
    visit_expr_children(e, &mut |c| found |= contains_division(c));
    found
}

fn needs_sequence(e: &Expr, name: &str, env: &TypeEnv) -> bool {
    let local = |x: &Expr| matches!(&x.kind, ExprKind::Ident(n) if n == name);
    let target =
        |x: &Expr| local(x) || matches!(&x.kind, ExprKind::Except { base, .. } if local(base));
    let mut found = match &e.kind {
        ExprKind::Infix(InfixOp::Concat, a, b) => local(a) || local(b),
        ExprKind::Apply { callee, args } if matches!(&callee.kind, ExprKind::Ident(n) if matches!(n.as_str(), "SelectSeq" | "Tail" | "Head" | "Append" | "SubSeq" | "Len" | "Last" | "Front" | "Reverse" | "InsertAt" | "Contains" | "SelectInSeq" | "SelectLastInSeq")) => {
            args.first().is_some_and(local)
        }
        ExprKind::Infix(InfixOp::Eq | InfixOp::Neq, a, b) => {
            (target(a) && matches!(b.kind, ExprKind::TupleLit(_)))
                || (target(b) && matches!(a.kind, ExprKind::TupleLit(_)))
        }
        ExprKind::RecordLit(fields) => env.match_struct(fields).is_some_and(|record| {
            fields.iter().any(|(key, value)| {
                local(value)
                    && record
                        .fields
                        .iter()
                        .any(|(name, ty)| name == key && matches!(ty, Ty::Seq(_)))
            })
        }),
        _ => false,
    };
    visit_expr_children(e, &mut |c| found |= needs_sequence(c, name, env));
    found
}

pub(super) fn visit_expr_children(expr: &Expr, f: &mut impl FnMut(&Expr)) {
    match &expr.kind {
        ExprKind::Bool(_)
        | ExprKind::Int(_)
        | ExprKind::Str(_)
        | ExprKind::NatSet
        | ExprKind::IntSet
        | ExprKind::BoolSet
        | ExprKind::StrSet
        | ExprKind::Ident(_)
        | ExprKind::PrevFuncVal
        | ExprKind::Unsupported(_) => {}
        ExprKind::Apply { callee, args } => {
            f(callee);
            for a in args {
                f(a);
            }
        }
        ExprKind::ModuleRef { op, .. } => f(op),
        ExprKind::Prefix(_, e) | ExprKind::Postfix(_, e) | ExprKind::FieldAccess(e, _) => f(e),
        ExprKind::Infix(_, a, b)
        | ExprKind::FuncSet { domain: a, codomain: b }
        | ExprKind::Fairness { vars: a, action: b, .. }
        | ExprKind::Stutter { action: a, vars: b, .. } => {
            f(a);
            f(b);
        }
        ExprKind::ConjList(xs)
        | ExprKind::DisjList(xs)
        | ExprKind::SetLit(xs)
        | ExprKind::TupleLit(xs) => {
            for x in xs {
                f(x);
            }
        }
        ExprKind::Quant { bounds, body, .. } | ExprKind::FuncLit { bounds, body } => {
            for b in bounds {
                f(&b.domain);
            }
            f(body);
        }
        ExprKind::UnboundedQuant { body, .. }
        | ExprKind::TemporalQuant { body, .. }
        | ExprKind::Lambda { body, .. } => f(body),
        ExprKind::Choose { domain, body, .. } => {
            if let Some(d) = domain {
                f(d);
            }
            f(body);
        }
        ExprKind::If { cond, then_br, else_br } => {
            f(cond);
            f(then_br);
            f(else_br);
        }
        ExprKind::Case { arms, other } => {
            for (g, v) in arms {
                f(g);
                f(v);
            }
            if let Some(o) = other {
                f(o);
            }
        }
        ExprKind::Let { defs, body } => {
            for d in defs {
                f(&d.body);
            }
            f(body);
        }
        ExprKind::SetFilter { bound, filter } => {
            f(&bound.domain);
            f(filter);
        }
        ExprKind::SetMap { expr: e, bounds } => {
            for b in bounds {
                f(&b.domain);
            }
            f(e);
        }
        ExprKind::FuncApply { base, args } => {
            f(base);
            for a in args {
                f(a);
            }
        }
        ExprKind::RecordLit(fs) | ExprKind::RecordSet(fs) => {
            for (_, v) in fs {
                f(v);
            }
        }
        ExprKind::Except { base, updates } => {
            f(base);
            for u in updates {
                for step in &u.path {
                    if let ExceptStep::Index(idxs) = step {
                        for i in idxs {
                            f(i);
                        }
                    }
                }
                f(&u.value);
            }
        }
    }
}

fn expr_contains_if(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::If { .. } | ExprKind::Case { .. } => true,
        ExprKind::Prefix(_, e) | ExprKind::Postfix(_, e) | ExprKind::FieldAccess(e, _) => {
            expr_contains_if(e)
        }
        ExprKind::Infix(_, a, b) => expr_contains_if(a) || expr_contains_if(b),
        ExprKind::ConjList(xs)
        | ExprKind::DisjList(xs)
        | ExprKind::SetLit(xs)
        | ExprKind::TupleLit(xs) => xs.iter().any(expr_contains_if),
        ExprKind::Let { defs, body } => {
            defs.iter().any(|d| expr_contains_if(&d.body)) || expr_contains_if(body)
        }
        ExprKind::Quant { body, .. }
        | ExprKind::UnboundedQuant { body, .. }
        | ExprKind::TemporalQuant { body, .. }
        | ExprKind::SetFilter { filter: body, .. }
        | ExprKind::SetMap { expr: body, .. }
        | ExprKind::FuncLit { body, .. } => expr_contains_if(body),
        ExprKind::Except { base, updates } => {
            expr_contains_if(base) || updates.iter().any(|u| expr_contains_if(&u.value))
        }
        _ => false,
    }
}

fn project_total_tuple_item<'a>(base: &'a Expr, args: &[Expr]) -> Option<&'a Expr> {
    fn scalar(e: &Expr) -> bool {
        matches!(e.kind, ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::Str(_))
    }
    fn literal_set(e: &Expr) -> bool {
        match &e.kind {
            ExprKind::SetLit(items) => items.iter().all(scalar),
            ExprKind::Prefix(PrefixOp::Union, family) => {
                matches!(&family.kind, ExprKind::SetLit(sets) if sets.iter().all(|s| {
                    matches!(s.kind, ExprKind::IntSet | ExprKind::NatSet | ExprKind::StrSet | ExprKind::BoolSet)
                    || matches!(&s.kind, ExprKind::SetLit(items) if items.iter().all(scalar))
                }))
            }
            _ => false,
        }
    }
    let ExprKind::TupleLit(items) = &base.kind else {
        return None;
    };
    let [arg] = args else {
        return None;
    };
    let ExprKind::Int(index) = arg.kind else {
        return None;
    };
    let slot = usize::try_from(index).ok()?.checked_sub(1)?;
    let result = items.get(slot)?;
    let mut has_set = false;
    for (i, item) in items.iter().enumerate() {
        if i != slot && !scalar(item) {
            if !literal_set(item) {
                return None;
            }
            has_set = true;
        }
    }
    has_set.then_some(result)
}

/// TLC keeps functions lazy while evaluating the base of a projection.
/// It still evaluates their domains and every ordinary record/tuple item.
/// Restrict this rewrite to literal projections with a single simple binder.
fn lazy_projection(base: &Expr, args: &[Expr]) -> Option<Expr> {
    fn rewrite(item: &mut Expr, selected: bool) {
        if let ExprKind::Prefix(PrefixOp::Domain, function) = &item.kind
            && let ExprKind::FuncLit { bounds, .. } = &function.kind
            && let [bound] = bounds.as_slice()
            && matches!(&bound.pats[..], [BoundPat::Ident(_)])
        {
            // Retain static validation of the function body.
            item.kind = ExprKind::If {
                cond: Box::new(Expr::new(ExprKind::Bool(true), item.span)),
                then_br: Box::new(bound.domain.clone()),
                else_br: Box::new(item.clone()),
            };
        } else if !selected
            && let ExprKind::FuncLit { bounds, .. } = &mut item.kind
            && let [bound] = bounds.as_mut_slice()
            && matches!(&bound.pats[..], [BoundPat::Ident(_)])
        {
            // An unobserved function must evaluate its domain, but no
            // applications. A filter with no survivors preserves both.
            bound.domain = Expr::new(
                ExprKind::SetFilter {
                    bound: Box::new(bound.clone()),
                    filter: Box::new(Expr::new(ExprKind::Bool(false), item.span)),
                },
                bound.domain.span,
            );
        }
    }

    let [arg] = args else { return None };
    let (inner, primed) = match &base.kind {
        ExprKind::Postfix(PostfixOp::Prime, expr) => (expr.as_ref(), true),
        _ => (base, false),
    };
    let candidate = |e: &Expr| {
        matches!(e.kind, ExprKind::FuncLit { .. } | ExprKind::Prefix(PrefixOp::Domain, _))
    };
    let mut out = match (&inner.kind, &arg.kind) {
        (ExprKind::TupleLit(items), ExprKind::Int(index))
            if *index > 0 && (*index as usize) <= items.len() && items.iter().any(candidate) =>
        {
            let mut items = items.clone();
            for (i, item) in items.iter_mut().enumerate() {
                rewrite(item, i + 1 == *index as usize);
            }
            Expr::new(ExprKind::TupleLit(items), inner.span)
        }
        (ExprKind::RecordLit(fields), ExprKind::Str(name))
            if fields.iter().any(|(k, _)| k == name)
                && fields.iter().any(|(_, e)| candidate(e)) =>
        {
            let mut fields = fields.clone();
            for (k, item) in &mut fields {
                rewrite(item, k == name);
            }
            Expr::new(ExprKind::RecordLit(fields), inner.span)
        }
        _ => return None,
    };
    if primed {
        out = Expr::new(ExprKind::Postfix(PostfixOp::Prime, Box::new(out)), base.span);
    }
    Some(out)
}

/// Read free state variables in a primed expression from the successor.
/// Reuse the capture-avoiding traversal for inlining so nested function
/// constructors and comprehensions retain their binders.
fn prime_state_vars(expr: &Expr, var_set: &HashSet<&str>) -> Expr {
    let mut free = HashSet::new();
    free_idents(expr, &mut free);
    let bindings = free
        .into_iter()
        .filter(|name| var_set.contains(name.as_str()))
        .map(|name| {
            let var = Expr::new(ExprKind::Ident(name.clone()), expr.span);
            let prime = ExprKind::Postfix(PostfixOp::Prime, Box::new(var));
            (name, Expr::new(prime, expr.span))
        })
        .collect();
    subst_expr(expr, &bindings)
}
