//! Relational TLA+ action normalization into functional Spock actions, plus tag-set splitting
//! analysis and semantics-preserving optimizations.

use std::collections::{BTreeMap, HashMap, HashSet};

use crate::ast::*;
use crate::cfg::TlcConfig;
use crate::infer::{TypeEnv, split_conjuncts, split_disjuncts, to_pascal, to_snake};

/// Unpacked specification structure from `SPECIFICATION Spec` or `INIT`/`NEXT`.
#[derive(Clone, Debug, Default)]
pub struct SpecStructure {
    pub init_op: Option<String>,
    pub next_op: Option<String>,
    /// Compound next-state expression when `SPECIFICATION` uses `[][Next \/ Terminate]_vars`.
    pub next_expr: Option<Expr>,
    pub fairness: Vec<FairnessSpec>,
}

#[derive(Clone, Debug)]
pub struct FairnessSpec {
    pub strong: bool,
    pub shadowed: Vec<String>,
    pub instance_guard: Option<Box<Expr>>,
    pub vars: Expr,
    pub action: Expr,
    pub binders: Vec<QuantBound>,
}

impl FairnessSpec {
    pub(crate) fn free_idents(&self) -> HashSet<String> {
        let mut ids = HashSet::new();
        free_idents(&self.action, &mut ids);
        free_idents(&self.vars, &mut ids);
        if let Some(guard) = &self.instance_guard {
            free_idents(guard, &mut ids);
        }
        // A domain may use earlier binders, but not its own names.
        for b in self.binders.iter().rev() {
            for name in b.pats.iter().flat_map(BoundPat::names) {
                ids.remove(name);
            }
            free_idents(&b.domain, &mut ids);
        }
        ids
    }
}

/// Information about a `Set<TaggedEnum>` state variable split into per-tag sets (optimization).
#[derive(Clone, Debug)]
pub struct SplitTagVar {
    /// Original TLA+ variable name (e.g. `msgs`).
    pub tla_var: String,
    /// Tagged enum name (e.g. `Message`).
    pub enum_name: String,
    /// Discriminant field name (e.g. `type`).
    pub tag_field: String,
    /// Map from TLA+ tag string (e.g. `"1a"`) -> split field & struct info.
    pub tags: BTreeMap<String, SplitTagBucket>,
}

#[derive(Clone, Debug)]
pub struct SplitTagBucket {
    pub tla_tag: String,
    /// Spock state field name (e.g. `msgs_1a`).
    pub field_name: String,
    /// Struct name if payload has >= 2 fields (e.g. `M1b`), or `None` if 0 or 1 field!
    /// - 0 fields: `Bool` (whether this unit message was ever sent!) — or `Set<...>`
    /// - 1 field: `Set<FieldTy>` (or struct if clearer; using struct whenever >= 1 fields keeps `.bal` working!)
    pub struct_name: Option<String>,
    pub fields: Vec<(String, crate::infer::Ty)>,
}

/// Resolve inline initial bindings before deciding whether the configured
/// specification supplies a next-state relation. An unrelated Next helper
/// is not a transition of a specification that selects only an initial set.
pub(crate) fn prepare_spec(module: &mut TlaModule, cfg: &TlcConfig) -> Result<(), String> {
    name_inline_init(module, cfg);
    if !module.variables.is_empty()
        && let Some(name) = &cfg.specification
    {
        let spec = unpack_spec(module, cfg);
        if spec.next_op.is_none() && spec.next_expr.is_none() {
            return Err(format!(
                "SPECIFICATION `{name}` in .cfg has no recognized next-state action"
            ));
        }
    }
    Ok(())
}

/// Give a specification's inline initial bindings the same lowering path as
/// a named Init. An unrelated operator named Init must not take precedence.
fn name_inline_init(module: &mut TlaModule, cfg: &TlcConfig) {
    let Some(name) = &cfg.specification else { return };
    if cfg.init.is_some() {
        return;
    }
    let Some(root) = module.defs.iter().position(|d| &d.name == name) else { return };
    let mut body = std::borrow::Cow::Borrowed(&module.defs[root].body);
    let mut seen = HashSet::new();
    // INSTANCE expansion can leave either a nullary alias or an application
    // to the concrete state variables of the importing module.
    loop {
        let (name, args) = match &body.kind {
            ExprKind::Ident(n) => (n, &[][..]),
            ExprKind::Apply { callee, args } => {
                let ExprKind::Ident(n) = &callee.kind else { return };
                (n, args.as_slice())
            }
            _ => break,
        };
        let Some(def) = module.defs.iter().find(|d| d.name == *name) else { return };
        if !seen.insert(&def.name)
            || def.params.len() != args.len()
            || !args
                .iter()
                .all(|a| matches!(&a.kind, ExprKind::Ident(n) if module.variables.contains(n)))
        {
            return;
        }
        let bindings =
            def.params.iter().zip(args).map(|(p, a)| (p.name.clone(), a.clone())).collect();
        body = std::borrow::Cow::Owned(subst_expr(&def.body, &bindings));
    }

    let mut state = Vec::new();
    let mut temporal = Vec::new();
    let mut has_next = false;
    for clause in split_conjuncts(&body) {
        match &clause.kind {
            ExprKind::Prefix(PrefixOp::Always, inner)
                if !has_next
                    && matches!(inner.kind, ExprKind::Stutter { no_stutter: false, .. }) =>
            {
                has_next = true;
                temporal.push(clause.clone());
            }
            ExprKind::Fairness { .. } => temporal.push(clause.clone()),
            ExprKind::Infix(InfixOp::Eq | InfixOp::In, lhs, _)
                if matches!(&lhs.kind, ExprKind::Ident(n) if module.variables.contains(n))
                    && !expr_has_prime(clause) =>
            {
                state.push(clause.clone())
            }
            _ => return,
        }
    }
    if !has_next || state.is_empty() {
        return;
    }
    let mut name = "InlineInit".to_owned();
    while module.defs.iter().any(|d| d.name == name)
        || module.variables.contains(&name)
        || module.constants.iter().any(|c| c.name == name)
    {
        name.push('_');
    }
    let span = body.span;
    module.defs.push(OpDef {
        name: name.clone(),
        params: vec![],
        body: Expr::new(ExprKind::ConjList(state), span),
        is_local: true,
        is_recursive: false,
        is_theorem: false,
        span,
    });
    temporal.insert(0, Expr::new(ExprKind::Ident(name), span));
    module.defs[root].body = Expr::new(ExprKind::ConjList(temporal), span);
}

/// Unpack `SPECIFICATION` (or `INIT`/`NEXT`) from `.cfg` + `.tla`.
pub fn unpack_spec(module: &TlaModule, cfg: &TlcConfig) -> SpecStructure {
    let defs: HashMap<&str, &OpDef> = module.defs.iter().map(|d| (d.name.as_str(), d)).collect();
    let mut out = SpecStructure {
        init_op: cfg.init.clone(),
        next_op: cfg.next.clone(),
        next_expr: None,
        fairness: vec![],
    };

    if let Some(spec_name) = &cfg.specification
        && let Some(def) = defs.get(spec_name.as_str())
    {
        unpack_spec_expr(&def.body, &defs, &mut out);
    }

    // Fallbacks if cfg didn't specify INIT/NEXT explicitly.
    if out.init_op.is_none() {
        out.init_op = module
            .defs
            .iter()
            .find(|d| d.params.is_empty() && (d.name == "Init" || d.name.ends_with("Init")))
            .map(|d| d.name.clone());
    }
    // An explicit behavior needs its own transition. A compound action
    // already supplies one, but the emitter still needs the name of a
    // conventional Next helper when lowering e.g. [Next \/ Terminate]_v.
    if out.next_op.is_none()
        && (cfg.specification.is_none() || out.next_expr.is_some() || module.variables.is_empty())
    {
        out.next_op = module
            .defs
            .iter()
            .find(|d| d.params.is_empty() && (d.name == "Next" || d.name.ends_with("Next")))
            .map(|d| d.name.clone());
    }

    out
}

fn unpack_spec_expr(expr: &Expr, defs: &HashMap<&str, &OpDef>, out: &mut SpecStructure) {
    for c in split_conjuncts(expr) {
        match &c.kind {
            ExprKind::Ident(name) => {
                // Could be a nested spec like `Spec /\ WF_vars(...)` or `spec_123 == LiveSpec` or `Init`.
                if let Some(d) = defs.get(name.as_str())
                    && d.params.is_empty()
                    && contains_temporal_or_stutter(&d.body, defs, 0)
                {
                    unpack_spec_expr(&d.body, defs, out);
                } else if out.init_op.is_none() {
                    out.init_op = Some(name.clone());
                }
            }
            ExprKind::Prefix(PrefixOp::Always, inner) => {
                if let ExprKind::Stutter { action, .. } = &inner.kind {
                    if let ExprKind::Ident(n) = &action.kind {
                        out.next_op = Some(n.clone());
                    } else {
                        out.next_expr = Some((**action).clone());
                    }
                }
            }
            ExprKind::Stutter { action, .. } => {
                if let ExprKind::Ident(n) = &action.kind {
                    out.next_op = Some(n.clone());
                } else {
                    out.next_expr = Some((**action).clone());
                }
            }
            ExprKind::Fairness { .. } | ExprKind::Quant { kind: QuantKind::Forall, .. } => {
                collect_fairness(c, &mut Vec::new(), &mut out.fairness);
            }
            _ => {}
        }
    }
}

/// A nested universal adds a binder to every fairness clause below it.
/// Conjuncts share the enclosing binders, but not each other's inner binders.
fn collect_fairness(expr: &Expr, binders: &mut Vec<QuantBound>, out: &mut Vec<FairnessSpec>) {
    for clause in split_conjuncts(expr) {
        match &clause.kind {
            ExprKind::Fairness { strong, vars, action, shadowed, instance_guard } => {
                out.push(FairnessSpec {
                    strong: *strong,
                    shadowed: shadowed.clone(),
                    instance_guard: instance_guard.clone(),
                    vars: (**vars).clone(),
                    action: (**action).clone(),
                    binders: binders.clone(),
                })
            }
            ExprKind::Quant { kind: QuantKind::Forall, bounds, body } => {
                // A universal over {} contributes no fairness. Only drop
                // an outermost binder, so earlier domains are still demanded.
                if binders.is_empty()
                    && let [b] = bounds.as_slice()
                    && matches!(&b.domain.kind, ExprKind::SetLit(xs) if xs.is_empty())
                {
                    continue;
                }
                let outer = binders.len();
                binders.extend_from_slice(bounds);
                collect_fairness(body, binders, out);
                binders.truncate(outer);
            }
            _ => {}
        }
    }
}

fn contains_temporal_or_stutter(expr: &Expr, defs: &HashMap<&str, &OpDef>, depth: usize) -> bool {
    if depth > 10 {
        return false;
    }
    match &expr.kind {
        ExprKind::Stutter { .. }
        | ExprKind::Fairness { .. }
        | ExprKind::TemporalQuant { .. }
        | ExprKind::Infix(InfixOp::LeadsTo | InfixOp::Guarantees, _, _)
        | ExprKind::Prefix(PrefixOp::Always | PrefixOp::Eventually, _) => true,
        ExprKind::Ident(name) => defs.get(name.as_str()).is_some_and(|d| {
            d.params.is_empty() && contains_temporal_or_stutter(&d.body, defs, depth + 1)
        }),
        ExprKind::ConjList(xs) => {
            xs.iter().any(|x| contains_temporal_or_stutter(x, defs, depth + 1))
        }
        ExprKind::Infix(InfixOp::And, a, b) => {
            contains_temporal_or_stutter(a, defs, depth + 1)
                || contains_temporal_or_stutter(b, defs, depth + 1)
        }
        ExprKind::Quant { body, .. } => contains_temporal_or_stutter(body, defs, depth + 1),
        _ => false,
    }
}

/// Detect sub-actions (like `Send(m) == msgs' = msgs \cup {m}` or `InChan_Rcv` from `INSTANCE Channel`)
/// that only update a strict subset of state variables and never mention `UNCHANGED` for the rest.
/// These should be inlined into their callers when normalizing actions!
pub fn detect_inline_subactions(
    module: &TlaModule,
    env: &TypeEnv,
    spec: &SpecStructure,
) -> HashSet<String> {
    let var_set: HashSet<&str> = module.variables.iter().map(String::as_str).collect();
    let mut out = HashSet::new();
    if var_set.len() <= 1 {
        return out;
    }
    // Collect names called directly as top-level arms of `Next` so we don't inline top-level actions.
    let mut top_next_arms = HashSet::new();
    if let Some(nn) = &spec.next_op
        && let Some(ndef) = module.defs.iter().find(|d| &d.name == nn)
    {
        for arm in split_disjuncts(&ndef.body) {
            if let ExprKind::Ident(n) = &arm.kind {
                top_next_arms.insert(n.clone());
            } else if let ExprKind::Apply { callee, .. } = &arm.kind
                && let ExprKind::Ident(n) = &callee.kind
            {
                top_next_arms.insert(n.clone());
            }
        }
    }

    for def in &module.defs {
        if spec.init_op.as_deref() == Some(&def.name)
            || spec.next_op.as_deref() == Some(&def.name)
            || top_next_arms.contains(&def.name)
        {
            continue;
        }
        if let Some(sig) = env.ops.get(&def.name)
            && sig.is_action
            && !sig.is_temporal
        {
            let mut mentioned = HashSet::new();
            collect_primed_or_unchanged(&def.body, &var_set, &mut mentioned);
            // Also detect partial sub-actions that READ a primed variable `v'` they never assign
            // or UNCHANGED (e.g. `bcastByz`'s `UponNonFaulty` reading `rcvd'[p]` assigned by
            // `ReceiveFromAnySender` in `Step`).
            let mut all_primed = HashSet::new();
            primed_refs(&def.body, &mut all_primed);
            let reads_external_prime =
                all_primed.iter().any(|v| var_set.contains(v.as_str()) && !mentioned.contains(v));
            // If it touches fewer than all state variables, has NO UNCHANGED (meaning caller
            // supplies UNCHANGED for the rest), and has no disjunction/action-calls, it's a
            // partial update helper like `Send(m)` or `InChan_Rcv`!
            if reads_external_prime
                || (!mentioned.is_empty()
                    && mentioned.len() < var_set.len()
                    && !expr_has_unchanged(&def.body)
                    && !has_disj_or_exists_action(&def.body))
            {
                out.insert(def.name.clone());
            }
        }
    }
    // A wrapper around a partial update is itself partial. Emitting it as
    // a standalone action loses the concrete arguments from its caller,
    // including the tag that determines a message record's constructor.
    loop {
        let before = out.len();
        for def in &module.defs {
            if spec.init_op.as_deref() == Some(&def.name)
                || spec.next_op.as_deref() == Some(&def.name)
                || top_next_arms.contains(&def.name)
                || out.contains(&def.name)
                || !env.ops.get(&def.name).is_some_and(|s| s.is_action && !s.is_temporal)
            {
                continue;
            }
            let parts = split_conjuncts(&def.body);
            if let [part] = parts.as_slice()
                && let ExprKind::Apply { callee, .. } = &part.kind
                && let ExprKind::Ident(name) = &callee.kind
                && out.contains(name)
            {
                out.insert(def.name.clone());
            }
        }
        if out.len() == before {
            break;
        }
    }
    out
}

fn expr_has_unchanged(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Prefix(PrefixOp::Unchanged, _) => true,
        ExprKind::ConjList(xs) => xs.iter().any(expr_has_unchanged),
        ExprKind::Infix(InfixOp::And, a, b) => expr_has_unchanged(a) || expr_has_unchanged(b),
        _ => false,
    }
}

fn collect_primed_or_unchanged(expr: &Expr, vars: &HashSet<&str>, out: &mut HashSet<String>) {
    match &expr.kind {
        ExprKind::Postfix(PostfixOp::Prime, inner) => {
            if let ExprKind::Ident(v) = &inner.kind
                && vars.contains(v.as_str())
            {
                out.insert(v.clone());
            }
        }
        ExprKind::Prefix(PrefixOp::Unchanged, inner) => {
            collect_unchanged_vars(inner, vars, out);
        }
        ExprKind::ConjList(xs) => {
            for x in xs {
                collect_primed_or_unchanged(x, vars, out);
            }
        }
        ExprKind::Infix(_, a, b) => {
            collect_primed_or_unchanged(a, vars, out);
            collect_primed_or_unchanged(b, vars, out);
        }
        _ => {}
    }
}

pub fn collect_unchanged_vars(expr: &Expr, vars: &HashSet<&str>, out: &mut HashSet<String>) {
    match &expr.kind {
        ExprKind::Ident(v) => {
            if vars.contains(v.as_str()) {
                out.insert(v.clone());
            }
        }
        ExprKind::TupleLit(xs) => {
            for x in xs {
                collect_unchanged_vars(x, vars, out);
            }
        }
        _ => {}
    }
}

fn has_disj_or_exists_action(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::DisjList(_) | ExprKind::Infix(InfixOp::Or, _, _) => true,
        ExprKind::Quant { kind: QuantKind::Exists, body, .. } => expr_has_prime(body),
        ExprKind::ConjList(xs) => xs.iter().any(has_disj_or_exists_action),
        ExprKind::Infix(InfixOp::And, a, b) => {
            has_disj_or_exists_action(a) || has_disj_or_exists_action(b)
        }
        _ => false,
    }
}

pub fn expr_has_prime(expr: &Expr) -> bool {
    match &expr.kind {
        // ENABLED binds its own successor and exposes a state predicate.
        ExprKind::Prefix(PrefixOp::Enabled, _) => false,
        ExprKind::Postfix(PostfixOp::Prime, _) | ExprKind::Prefix(PrefixOp::Unchanged, _) => true,
        ExprKind::Prefix(_, e) | ExprKind::FieldAccess(e, _) => expr_has_prime(e),
        ExprKind::Infix(_, a, b) => expr_has_prime(a) || expr_has_prime(b),
        ExprKind::ConjList(xs)
        | ExprKind::DisjList(xs)
        | ExprKind::SetLit(xs)
        | ExprKind::TupleLit(xs) => xs.iter().any(expr_has_prime),
        ExprKind::Apply { callee, args } => {
            expr_has_prime(callee) || args.iter().any(expr_has_prime)
        }
        ExprKind::Quant { bounds, body, .. } => {
            bounds.iter().any(|b| expr_has_prime(&b.domain)) || expr_has_prime(body)
        }
        ExprKind::UnboundedQuant { body, .. } | ExprKind::TemporalQuant { body, .. } => {
            expr_has_prime(body)
        }
        ExprKind::Choose { domain, body, .. } => {
            domain.as_deref().is_some_and(expr_has_prime) || expr_has_prime(body)
        }
        ExprKind::If { cond, then_br, else_br } => {
            expr_has_prime(cond) || expr_has_prime(then_br) || expr_has_prime(else_br)
        }
        ExprKind::Case { arms, other } => {
            arms.iter().any(|(a, b)| expr_has_prime(a) || expr_has_prime(b))
                || other.as_deref().is_some_and(expr_has_prime)
        }
        ExprKind::Let { defs, body } => {
            defs.iter().any(|d| expr_has_prime(&d.body)) || expr_has_prime(body)
        }
        ExprKind::SetFilter { bound, filter } => {
            expr_has_prime(&bound.domain) || expr_has_prime(filter)
        }
        ExprKind::SetMap { expr, bounds } | ExprKind::FuncLit { bounds, body: expr } => {
            expr_has_prime(expr) || bounds.iter().any(|b| expr_has_prime(&b.domain))
        }
        ExprKind::FuncApply { base, args } => {
            expr_has_prime(base) || args.iter().any(expr_has_prime)
        }
        ExprKind::RecordLit(fs) => fs.iter().any(|(_, v)| expr_has_prime(v)),
        ExprKind::Except { base, updates } => {
            expr_has_prime(base) || updates.iter().any(|u| expr_has_prime(&u.value))
        }
        _ => false,
    }
}

/// Substitute parameter bindings in an expression (used for inlining sub-actions like `Send(m)`).
/// Capture-avoiding substitution of identifier bindings into an expression.
/// If an inner binder (`Quant`, `SetFilter`, `SetMap`, `FuncLit`, `Choose`) binds a name that
/// occurs free in any replacement expression, that binder is alpha-renamed before recursing so
/// inlining an operator like `ReplicateCheckpointRequest(n)` into `[n \in Node |-> ...]` never
/// captures the outer `n`!
pub fn subst_expr(expr: &Expr, bindings: &HashMap<String, Expr>) -> Expr {
    if bindings.is_empty() {
        return expr.clone();
    }
    let mut rhs_frees = HashSet::new();
    for v in bindings.values() {
        free_idents(v, &mut rhs_frees);
    }
    subst_expr_inner(expr, bindings, &rhs_frees)
}

/// Rename binders before moving sibling action conjuncts under them.
/// Fresh names must also avoid free references in the original expression.
pub(crate) fn avoid_action_capture(expr: &Expr, mut reserved: HashSet<String>) -> Expr {
    free_idents(expr, &mut reserved);
    subst_expr_inner(expr, &HashMap::new(), &reserved)
}

fn alpha_rename_pat(
    pat: &BoundPat,
    inner: &mut HashMap<String, Expr>,
    rhs_frees: &HashSet<String>,
    sp: Span,
) -> BoundPat {
    match pat {
        BoundPat::Ident(n) => {
            if rhs_frees.contains(n) {
                let mut fresh = format!("{n}_a");
                while rhs_frees.contains(&fresh) || inner.contains_key(&fresh) {
                    fresh.push('_');
                }
                inner.insert(n.clone(), Expr::new(ExprKind::Ident(fresh.clone()), sp));
                BoundPat::Ident(fresh)
            } else {
                inner.remove(n);
                BoundPat::Ident(n.clone())
            }
        }
        BoundPat::Tuple(ps) => BoundPat::Tuple(
            ps.iter()
                .map(|n| {
                    if rhs_frees.contains(n) {
                        let mut fresh = format!("{n}_a");
                        while rhs_frees.contains(&fresh) || inner.contains_key(&fresh) {
                            fresh.push('_');
                        }
                        inner.insert(n.clone(), Expr::new(ExprKind::Ident(fresh.clone()), sp));
                        fresh
                    } else {
                        inner.remove(n);
                        n.clone()
                    }
                })
                .collect(),
        ),
    }
}

fn subst_expr_inner(
    expr: &Expr,
    bindings: &HashMap<String, Expr>,
    rhs_frees: &HashSet<String>,
) -> Expr {
    let sp = expr.span;
    let kind = match &expr.kind {
        ExprKind::Ident(n) => {
            if let Some(repl) = bindings.get(n) {
                return repl.clone();
            }
            ExprKind::Ident(n.clone())
        }
        ExprKind::Prefix(op, e) => {
            ExprKind::Prefix(*op, Box::new(subst_expr_inner(e, bindings, rhs_frees)))
        }
        ExprKind::Postfix(op, e) => {
            ExprKind::Postfix(*op, Box::new(subst_expr_inner(e, bindings, rhs_frees)))
        }
        ExprKind::Infix(op, a, b) => ExprKind::Infix(
            op.clone(),
            Box::new(subst_expr_inner(a, bindings, rhs_frees)),
            Box::new(subst_expr_inner(b, bindings, rhs_frees)),
        ),
        ExprKind::ConjList(xs) => ExprKind::ConjList(
            xs.iter().map(|x| subst_expr_inner(x, bindings, rhs_frees)).collect(),
        ),
        ExprKind::DisjList(xs) => ExprKind::DisjList(
            xs.iter().map(|x| subst_expr_inner(x, bindings, rhs_frees)).collect(),
        ),
        ExprKind::Apply { callee, args } => ExprKind::Apply {
            callee: Box::new(subst_expr_inner(callee, bindings, rhs_frees)),
            args: args.iter().map(|a| subst_expr_inner(a, bindings, rhs_frees)).collect(),
        },
        ExprKind::SetLit(xs) => {
            ExprKind::SetLit(xs.iter().map(|x| subst_expr_inner(x, bindings, rhs_frees)).collect())
        }
        ExprKind::TupleLit(xs) => ExprKind::TupleLit(
            xs.iter().map(|x| subst_expr_inner(x, bindings, rhs_frees)).collect(),
        ),
        ExprKind::RecordLit(fs) => ExprKind::RecordLit(
            fs.iter().map(|(k, v)| (k.clone(), subst_expr_inner(v, bindings, rhs_frees))).collect(),
        ),
        ExprKind::FieldAccess(b, f) => {
            ExprKind::FieldAccess(Box::new(subst_expr_inner(b, bindings, rhs_frees)), f.clone())
        }
        ExprKind::FuncApply { base, args } => ExprKind::FuncApply {
            base: Box::new(subst_expr_inner(base, bindings, rhs_frees)),
            args: args.iter().map(|a| subst_expr_inner(a, bindings, rhs_frees)).collect(),
        },
        ExprKind::Except { base, updates } => ExprKind::Except {
            base: Box::new(subst_expr_inner(base, bindings, rhs_frees)),
            updates: updates
                .iter()
                .map(|u| ExceptUpdate {
                    path: u
                        .path
                        .iter()
                        .map(|s| match s {
                            ExceptStep::Index(args) => ExceptStep::Index(
                                args.iter()
                                    .map(|a| subst_expr_inner(a, bindings, rhs_frees))
                                    .collect(),
                            ),
                            ExceptStep::Field(f) => ExceptStep::Field(f.clone()),
                        })
                        .collect(),
                    value: subst_expr_inner(&u.value, bindings, rhs_frees),
                })
                .collect(),
        },
        ExprKind::If { cond, then_br, else_br } => ExprKind::If {
            cond: Box::new(subst_expr_inner(cond, bindings, rhs_frees)),
            then_br: Box::new(subst_expr_inner(then_br, bindings, rhs_frees)),
            else_br: Box::new(subst_expr_inner(else_br, bindings, rhs_frees)),
        },
        ExprKind::Quant { kind, bounds, body } => {
            let mut inner = bindings.clone();
            let mut inner_frees = rhs_frees.clone();
            let new_bounds = bounds
                .iter()
                .map(|b| {
                    let dom = subst_expr_inner(&b.domain, &inner, &inner_frees);
                    let pats = b
                        .pats
                        .iter()
                        .map(|p| alpha_rename_pat(p, &mut inner, &inner_frees, sp))
                        .collect();
                    for v in inner.values() {
                        free_idents(v, &mut inner_frees);
                    }
                    QuantBound { pats, domain: dom }
                })
                .collect();
            ExprKind::Quant {
                kind: *kind,
                bounds: new_bounds,
                body: Box::new(subst_expr_inner(body, &inner, &inner_frees)),
            }
        }
        ExprKind::Let { defs, body } => {
            let mut inner = bindings.clone();
            let mut inner_frees = rhs_frees.clone();
            let new_defs = defs
                .iter()
                .map(|d| {
                    let mut nd = d.clone();
                    nd.body = subst_expr_inner(&d.body, &inner, &inner_frees);
                    if inner_frees.contains(&d.name) {
                        let mut fresh = format!("{}_", d.name);
                        while inner_frees.contains(&fresh) || inner.contains_key(&fresh) {
                            fresh.push('_');
                        }
                        inner.insert(
                            d.name.clone(),
                            Expr::new(ExprKind::Ident(fresh.clone()), d.span),
                        );
                        inner_frees.insert(fresh.clone());
                        nd.name = fresh;
                    } else {
                        inner.remove(&d.name);
                    }
                    nd
                })
                .collect();
            ExprKind::Let {
                defs: new_defs,
                body: Box::new(subst_expr_inner(body, &inner, &inner_frees)),
            }
        }
        ExprKind::SetFilter { bound, filter } => {
            let mut inner = bindings.clone();
            let mut inner_frees = rhs_frees.clone();
            let dom = subst_expr_inner(&bound.domain, &inner, &inner_frees);
            let pats = bound
                .pats
                .iter()
                .map(|p| alpha_rename_pat(p, &mut inner, &inner_frees, sp))
                .collect();
            for v in inner.values() {
                free_idents(v, &mut inner_frees);
            }
            ExprKind::SetFilter {
                bound: Box::new(QuantBound { pats, domain: dom }),
                filter: Box::new(subst_expr_inner(filter, &inner, &inner_frees)),
            }
        }
        ExprKind::SetMap { expr: e, bounds } => {
            let mut inner = bindings.clone();
            let mut inner_frees = rhs_frees.clone();
            let new_bounds = bounds
                .iter()
                .map(|b| {
                    let dom = subst_expr_inner(&b.domain, &inner, &inner_frees);
                    let pats = b
                        .pats
                        .iter()
                        .map(|p| alpha_rename_pat(p, &mut inner, &inner_frees, sp))
                        .collect();
                    for v in inner.values() {
                        free_idents(v, &mut inner_frees);
                    }
                    QuantBound { pats, domain: dom }
                })
                .collect();
            ExprKind::SetMap {
                expr: Box::new(subst_expr_inner(e, &inner, &inner_frees)),
                bounds: new_bounds,
            }
        }
        ExprKind::FuncLit { bounds, body } => {
            let mut inner = bindings.clone();
            let mut inner_frees = rhs_frees.clone();
            let new_bounds = bounds
                .iter()
                .map(|b| {
                    let dom = subst_expr_inner(&b.domain, &inner, &inner_frees);
                    let pats = b
                        .pats
                        .iter()
                        .map(|p| alpha_rename_pat(p, &mut inner, &inner_frees, sp))
                        .collect();
                    for v in inner.values() {
                        free_idents(v, &mut inner_frees);
                    }
                    QuantBound { pats, domain: dom }
                })
                .collect();
            ExprKind::FuncLit {
                bounds: new_bounds,
                body: Box::new(subst_expr_inner(body, &inner, &inner_frees)),
            }
        }
        ExprKind::FuncSet { domain, codomain } => ExprKind::FuncSet {
            domain: Box::new(subst_expr_inner(domain, bindings, rhs_frees)),
            codomain: Box::new(subst_expr_inner(codomain, bindings, rhs_frees)),
        },
        ExprKind::RecordSet(fs) => ExprKind::RecordSet(
            fs.iter().map(|(k, v)| (k.clone(), subst_expr_inner(v, bindings, rhs_frees))).collect(),
        ),
        ExprKind::Case { arms, other } => ExprKind::Case {
            arms: arms
                .iter()
                .map(|(g, v)| {
                    (
                        subst_expr_inner(g, bindings, rhs_frees),
                        subst_expr_inner(v, bindings, rhs_frees),
                    )
                })
                .collect(),
            other: other.as_ref().map(|o| Box::new(subst_expr_inner(o, bindings, rhs_frees))),
        },
        ExprKind::Choose { pat, domain, body } => {
            let mut inner = bindings.clone();
            let mut inner_frees = rhs_frees.clone();
            let new_dom =
                domain.as_ref().map(|d| Box::new(subst_expr_inner(d, &inner, &inner_frees)));
            let new_pat = alpha_rename_pat(pat, &mut inner, &inner_frees, sp);
            for v in inner.values() {
                free_idents(v, &mut inner_frees);
            }
            ExprKind::Choose {
                pat: new_pat,
                domain: new_dom,
                body: Box::new(subst_expr_inner(body, &inner, &inner_frees)),
            }
        }
        ExprKind::UnboundedQuant { kind, vars, body } => {
            let mut inner = bindings.clone();
            for v in vars {
                inner.remove(v);
            }
            ExprKind::UnboundedQuant {
                kind: *kind,
                vars: vars.clone(),
                body: Box::new(subst_expr_inner(body, &inner, rhs_frees)),
            }
        }
        ExprKind::TemporalQuant { kind, vars, body } => {
            let mut inner = bindings.clone();
            for v in vars {
                inner.remove(v);
            }
            ExprKind::TemporalQuant {
                kind: *kind,
                vars: vars.clone(),
                body: Box::new(subst_expr_inner(body, &inner, rhs_frees)),
            }
        }
        ExprKind::Stutter { no_stutter, action, vars } => ExprKind::Stutter {
            no_stutter: *no_stutter,
            action: Box::new(subst_expr_inner(action, bindings, rhs_frees)),
            vars: Box::new(subst_expr_inner(vars, bindings, rhs_frees)),
        },
        ExprKind::Fairness { strong, vars, action, shadowed, instance_guard } => {
            ExprKind::Fairness {
                strong: *strong,
                shadowed: shadowed.clone(),
                instance_guard: instance_guard
                    .as_ref()
                    .map(|e| Box::new(subst_expr_inner(e, bindings, rhs_frees))),
                vars: Box::new(subst_expr_inner(vars, bindings, rhs_frees)),
                action: Box::new(subst_expr_inner(action, bindings, rhs_frees)),
            }
        }
        ExprKind::Lambda { params, body } => {
            let mut inner = bindings.clone();
            for p in params {
                inner.remove(p);
            }
            ExprKind::Lambda {
                params: params.clone(),
                body: Box::new(subst_expr_inner(body, &inner, rhs_frees)),
            }
        }
        other => other.clone(),
    };
    Expr::new(kind, sp)
}

/// Analyze whether any `Set<TaggedEnum>` state variable benefits from **Tag-Set Splitting**
/// (e.g., splitting Paxos's `msgs: Set<Message>` into per-tag typed sets `msgs_1a`, `msgs_1b`,
/// `msgs_2a`, `msgs_2b`, matching hand-crafted `specs/paxos.spock`).
pub fn analyze_tag_set_splitting(
    module: &TlaModule,
    env: &TypeEnv,
    optimize: bool,
) -> HashMap<String, SplitTagVar> {
    let mut splits = HashMap::new();
    if !optimize {
        return splits;
    }

    for (var_name, ty) in &env.vars {
        let crate::infer::Ty::Set(inner) = ty else {
            continue;
        };
        let crate::infer::Ty::TaggedEnum(enum_name) = inner.as_ref() else {
            continue;
        };
        let Some(te) = env.tagged_enums.get(enum_name) else {
            continue;
        };
        // Only split if at least 2 variants have non-empty payload fields (e.g. Paxos messages)
        // AND all variant tag strings are distinct (unlike VoucherCancel's two "Prepared" variants).
        let payload_variants = te.variants.iter().filter(|v| !v.fields.is_empty()).count();
        let unique_tags: HashSet<&str> = te.variants.iter().map(|v| v.tla_tag.as_str()).collect();
        if payload_variants < 2 || unique_tags.len() != te.variants.len() {
            continue;
        }
        // Do not split if a helper operator returns a filtered subset of `var_name` directly
        // (e.g. `p1aMessages == {m \in messages : m.type = "P1a"}`), since its return type
        // `Set<Message>` would mismatch the split per-tag struct bucket `Set<MessageP1a>`.
        fn has_unsplit_use(e: &Expr, var: &str) -> bool {
            match &e.kind {
                // A computed message can refer to any variant. Membership
                // cannot be tested by unioning sets of distinct payload types.
                ExprKind::Infix(InfixOp::In | InfixOp::NotIn, item, set)
                    if matches!(&set.kind, ExprKind::Ident(name) if name == var)
                        && !matches!(&item.kind, ExprKind::RecordLit(_)) =>
                {
                    true
                }
                // Multi-element set literal union `msgs' = msgs \cup {m1, m2}`
                ExprKind::Infix(InfixOp::Cup, a, b) => {
                    let is_multi_add = |v_e: &Expr, s_e: &Expr| {
                        matches!(&v_e.kind, ExprKind::Ident(n) if n == var)
                            && matches!(&s_e.kind, ExprKind::SetLit(xs) if xs.len() >= 2)
                    };
                    is_multi_add(a, b)
                        || is_multi_add(b, a)
                        || has_unsplit_use(a, var)
                        || has_unsplit_use(b, var)
                }
                ExprKind::Infix(_, a, b) => has_unsplit_use(a, var) || has_unsplit_use(b, var),
                ExprKind::Prefix(_, a) | ExprKind::Postfix(_, a) | ExprKind::FieldAccess(a, _) => {
                    has_unsplit_use(a, var)
                }
                ExprKind::ConjList(xs)
                | ExprKind::DisjList(xs)
                | ExprKind::SetLit(xs)
                | ExprKind::TupleLit(xs) => xs.iter().any(|x| has_unsplit_use(x, var)),
                ExprKind::Quant { bounds, body, .. }
                | ExprKind::SetMap { bounds, expr: body }
                | ExprKind::FuncLit { bounds, body } => {
                    bounds.iter().any(|b| has_unsplit_use(&b.domain, var))
                        || has_unsplit_use(body, var)
                }
                ExprKind::SetFilter { bound, filter } => {
                    has_unsplit_use(&bound.domain, var) || has_unsplit_use(filter, var)
                }
                ExprKind::If { cond, then_br, else_br } => {
                    has_unsplit_use(cond, var)
                        || has_unsplit_use(then_br, var)
                        || has_unsplit_use(else_br, var)
                }
                ExprKind::Let { defs, body } => {
                    defs.iter().any(|d| has_unsplit_use(&d.body, var)) || has_unsplit_use(body, var)
                }
                ExprKind::Apply { callee, args } => {
                    has_unsplit_use(callee, var) || args.iter().any(|a| has_unsplit_use(a, var))
                }
                _ => false,
            }
        }
        let returned_by_helper = module.defs.iter().any(|d| {
            matches!(&d.body.kind, ExprKind::SetFilter { bound, .. }
                if matches!(&bound.domain.kind, ExprKind::Ident(n) if n == var_name))
                || has_unsplit_use(&d.body, var_name)
        });
        if returned_by_helper {
            continue;
        }

        let mut tags = BTreeMap::new();
        for v in &te.variants {
            let field_name = to_snake(&format!("{}_{}", var_name, v.tla_tag));
            let struct_name = if v.fields.is_empty() {
                None
            } else {
                Some(to_pascal(&format!("{}_{}", enum_name, v.ctor_name)))
            };
            tags.insert(
                v.tla_tag.clone(),
                SplitTagBucket {
                    tla_tag: v.tla_tag.clone(),
                    field_name,
                    struct_name,
                    fields: v.fields.clone(),
                },
            );
        }
        splits.insert(
            var_name.clone(),
            SplitTagVar {
                tla_var: var_name.clone(),
                enum_name: enum_name.clone(),
                tag_field: te.tag_field.clone(),
                tags,
            },
        );
    }

    let _ = module;
    splits
}

/// Extract a tag filter `m.tag_field = "Tag"` from a conjunction, returning `(tag, remaining_conjuncts)`.
pub fn extract_tag_guard<'a>(
    expr: &'a Expr,
    var_name: &str,
    tag_field: &str,
) -> Option<(String, Vec<&'a Expr>)> {
    let conjs = split_conjuncts(expr);
    let mut found_tag = None;
    let mut rest = Vec::new();
    for c in conjs {
        if found_tag.is_none()
            && let ExprKind::Infix(InfixOp::Eq, lhs, rhs) = &c.kind
        {
            if let ExprKind::FieldAccess(base, f) = &lhs.kind
                && matches!(&base.kind, ExprKind::Ident(n) if n == var_name)
                && f == tag_field
                && let ExprKind::Str(tag) = &rhs.kind
            {
                found_tag = Some(tag.clone());
                continue;
            }
            if let ExprKind::FieldAccess(base, f) = &rhs.kind
                && matches!(&base.kind, ExprKind::Ident(n) if n == var_name)
                && f == tag_field
                && let ExprKind::Str(tag) = &lhs.kind
            {
                found_tag = Some(tag.clone());
                continue;
            }
        }
        rest.push(c);
    }
    found_tag.map(|t| (t, rest))
}

/// Extract the free variable names referenced in an expression (for guard hoisting & topo-sorting).
pub fn free_idents(expr: &Expr, out: &mut HashSet<String>) {
    match &expr.kind {
        ExprKind::Ident(n) => {
            out.insert(n.clone());
        }
        ExprKind::Prefix(_, e) | ExprKind::Postfix(_, e) | ExprKind::FieldAccess(e, _) => {
            free_idents(e, out);
        }
        ExprKind::Infix(_, a, b) => {
            free_idents(a, out);
            free_idents(b, out);
        }
        ExprKind::ConjList(xs)
        | ExprKind::DisjList(xs)
        | ExprKind::SetLit(xs)
        | ExprKind::TupleLit(xs) => {
            for x in xs {
                free_idents(x, out);
            }
        }
        ExprKind::Apply { callee, args } => {
            free_idents(callee, out);
            for a in args {
                free_idents(a, out);
            }
        }
        ExprKind::Quant { bounds, body, .. } => {
            let mut bound_names = HashSet::new();
            for b in bounds {
                free_idents(&b.domain, out);
                for p in &b.pats {
                    for n in p.names() {
                        bound_names.insert(n.to_string());
                    }
                }
            }
            let mut inner = HashSet::new();
            free_idents(body, &mut inner);
            for n in inner {
                if !bound_names.contains(&n) {
                    out.insert(n);
                }
            }
        }
        ExprKind::If { cond, then_br, else_br } => {
            free_idents(cond, out);
            free_idents(then_br, out);
            free_idents(else_br, out);
        }
        ExprKind::Case { arms, other } => {
            for (g, v) in arms {
                free_idents(g, out);
                free_idents(v, out);
            }
            if let Some(o) = other {
                free_idents(o, out);
            }
        }
        ExprKind::Let { defs, body } => {
            let mut inner = HashSet::new();
            let mut bound = HashSet::new();
            for d in defs {
                free_idents(&d.body, &mut inner);
                bound.insert(d.name.clone());
            }
            free_idents(body, &mut inner);
            for n in inner {
                if !bound.contains(&n) {
                    out.insert(n);
                }
            }
        }
        ExprKind::SetFilter { bound, filter } => {
            free_idents(&bound.domain, out);
            let mut inner = HashSet::new();
            free_idents(filter, &mut inner);
            for p in &bound.pats {
                for n in p.names() {
                    inner.remove(n);
                }
            }
            out.extend(inner);
        }
        ExprKind::SetMap { expr: e, bounds } | ExprKind::FuncLit { bounds, body: e } => {
            let mut bound_names = HashSet::new();
            for b in bounds {
                free_idents(&b.domain, out);
                for p in &b.pats {
                    for n in p.names() {
                        bound_names.insert(n.to_string());
                    }
                }
            }
            let mut inner = HashSet::new();
            free_idents(e, &mut inner);
            for n in inner {
                if !bound_names.contains(&n) {
                    out.insert(n);
                }
            }
        }
        ExprKind::FuncApply { base, args } => {
            free_idents(base, out);
            for a in args {
                free_idents(a, out);
            }
        }
        ExprKind::RecordLit(fs) => {
            for (_, v) in fs {
                free_idents(v, out);
            }
        }
        ExprKind::Choose { pat, domain, body } => {
            if let Some(d) = domain {
                free_idents(d, out);
            }
            let mut inner = HashSet::new();
            free_idents(body, &mut inner);
            for n in pat.names() {
                inner.remove(n);
            }
            out.extend(inner);
        }
        ExprKind::UnboundedQuant { vars, body, .. }
        | ExprKind::TemporalQuant { vars, body, .. } => {
            let mut inner = HashSet::new();
            free_idents(body, &mut inner);
            for v in vars {
                inner.remove(v);
            }
            out.extend(inner);
        }
        ExprKind::FuncSet { domain, codomain } => {
            free_idents(domain, out);
            free_idents(codomain, out);
        }
        ExprKind::RecordSet(fs) => {
            for (_, d) in fs {
                free_idents(d, out);
            }
        }
        ExprKind::ModuleRef { prefix, op } => {
            if let ExprKind::Ident(op_name) = &op.kind {
                out.insert(format!("{}_{}", prefix.join("_"), op_name));
            }
            free_idents(op, out);
        }
        ExprKind::Lambda { params, body } => {
            let mut inner = HashSet::new();
            free_idents(body, &mut inner);
            for p in params {
                inner.remove(p);
            }
            out.extend(inner);
        }
        ExprKind::Stutter { action, vars, .. } => {
            free_idents(action, out);
            free_idents(vars, out);
        }
        ExprKind::Fairness { vars, action, .. } => {
            free_idents(vars, out);
            free_idents(action, out);
        }
        ExprKind::Except { base, updates } => {
            free_idents(base, out);
            for u in updates {
                for s in &u.path {
                    if let ExceptStep::Index(args) = s {
                        for a in args {
                            free_idents(a, out);
                        }
                    }
                }
                free_idents(&u.value, out);
            }
        }
        _ => {}
    }
}

/// Collect primed state variable names referenced in an expression (`x'`).
pub fn primed_refs(expr: &Expr, out: &mut HashSet<String>) {
    match &expr.kind {
        // ENABLED binds its own successor and exposes a state predicate.
        ExprKind::Prefix(PrefixOp::Enabled, _) => {}
        ExprKind::Postfix(PostfixOp::Prime, inner) => match &inner.kind {
            ExprKind::Ident(n) => {
                out.insert(n.clone());
            }
            ExprKind::Apply { callee, args } => {
                if let ExprKind::Ident(n) = &callee.kind {
                    out.insert(n.clone());
                }
                for a in args {
                    primed_refs(a, out);
                }
            }
            // `res'[r]` primes `res`, not the index `r`. A parameter used only
            // as that index must not look like `p'`.
            ExprKind::FuncApply { base, args } => {
                match &base.kind {
                    ExprKind::Ident(n) => {
                        out.insert(n.clone());
                    }
                    _ => primed_refs(base, out),
                }
                for a in args {
                    primed_refs(a, out);
                }
            }
            _ => {
                // Compound primed expr like `r.f'`: collect all free idents
                // inside `inner` so any referenced state variable is bound as `let v_next = ...`!
                free_idents(inner, out);
            }
        },
        ExprKind::Prefix(_, e) | ExprKind::FieldAccess(e, _) => primed_refs(e, out),
        ExprKind::Infix(_, a, b) => {
            primed_refs(a, out);
            primed_refs(b, out);
        }
        ExprKind::ConjList(xs)
        | ExprKind::DisjList(xs)
        | ExprKind::SetLit(xs)
        | ExprKind::TupleLit(xs) => {
            for x in xs {
                primed_refs(x, out);
            }
        }
        ExprKind::Apply { callee, args } => {
            primed_refs(callee, out);
            for a in args {
                primed_refs(a, out);
            }
        }
        ExprKind::If { cond, then_br, else_br } => {
            primed_refs(cond, out);
            primed_refs(then_br, out);
            primed_refs(else_br, out);
        }
        ExprKind::Case { arms, other } => {
            for (g, v) in arms {
                primed_refs(g, out);
                primed_refs(v, out);
            }
            if let Some(o) = other {
                primed_refs(o, out);
            }
        }
        ExprKind::Let { defs, body } => {
            for d in defs {
                primed_refs(&d.body, out);
            }
            primed_refs(body, out);
        }
        ExprKind::Quant { bounds, body, .. } => {
            for b in bounds {
                primed_refs(&b.domain, out);
            }
            primed_refs(body, out);
        }
        ExprKind::UnboundedQuant { body, .. } => primed_refs(body, out),
        ExprKind::TemporalQuant { vars, body, .. } => {
            let mut inner = HashSet::new();
            primed_refs(body, &mut inner);
            for v in vars {
                inner.remove(v);
            }
            out.extend(inner);
        }
        ExprKind::Choose { domain, body, .. } => {
            if let Some(d) = domain {
                primed_refs(d, out);
            }
            primed_refs(body, out);
        }
        ExprKind::SetFilter { bound, filter } => {
            primed_refs(&bound.domain, out);
            primed_refs(filter, out);
        }
        ExprKind::SetMap { expr: e, bounds } | ExprKind::FuncLit { bounds, body: e } => {
            for b in bounds {
                primed_refs(&b.domain, out);
            }
            primed_refs(e, out);
        }
        ExprKind::FuncSet { domain, codomain } => {
            primed_refs(domain, out);
            primed_refs(codomain, out);
        }
        ExprKind::RecordLit(fs) | ExprKind::RecordSet(fs) => {
            for (_, v) in fs {
                primed_refs(v, out);
            }
        }
        ExprKind::FuncApply { base, args } => {
            primed_refs(base, out);
            for a in args {
                primed_refs(a, out);
            }
        }
        ExprKind::Except { base, updates } => {
            primed_refs(base, out);
            for u in updates {
                primed_refs(&u.value, out);
            }
        }
        _ => {}
    }
}

/// Check if an expression is a pure disjunctive action dispatcher (like `Next == A \/ B \/ \E x \in S : C(x)`).
pub fn is_action_disjunction(expr: &Expr, env: &TypeEnv) -> bool {
    let arms = split_disjuncts(expr);
    arms.len() >= 2 && arms.iter().any(|a| is_action_expr(a, env))
}

pub fn is_action_expr(expr: &Expr, env: &TypeEnv) -> bool {
    if expr_has_prime(expr) {
        return true;
    }
    match &expr.kind {
        ExprKind::Ident(n) => env.ops.get(n).is_some_and(|s| s.is_action),
        ExprKind::Apply { callee, .. } => {
            matches!(&callee.kind, ExprKind::Ident(n) if env.ops.get(n).is_some_and(|s| s.is_action))
        }
        ExprKind::Quant { kind: QuantKind::Exists, body, .. } => is_action_expr(body, env),
        ExprKind::DisjList(xs) | ExprKind::ConjList(xs) => {
            xs.iter().any(|x| is_action_expr(x, env))
        }
        ExprKind::Infix(InfixOp::Or | InfixOp::And | InfixOp::Implies, a, b) => {
            is_action_expr(a, env) || is_action_expr(b, env)
        }
        ExprKind::Prefix(PrefixOp::Unchanged, _) => true,
        ExprKind::Let { body, .. } => is_action_expr(body, env),
        ExprKind::If { then_br, else_br, .. } => {
            is_action_expr(then_br, env) || is_action_expr(else_br, env)
        }
        ExprKind::Case { arms, other } => {
            arms.iter().any(|(_, v)| is_action_expr(v, env))
                || other.as_ref().is_some_and(|o| is_action_expr(o, env))
        }
        _ => false,
    }
}

/// Extract symmetry atom type names from a TLA+ symmetry operator like
/// `Permutations(Acceptor) \cup Permutations(Value)`.
pub fn extract_symmetry_types(
    expr: &Expr,
    env: &TypeEnv,
    defs: &HashMap<&str, &OpDef>,
) -> Vec<String> {
    let mut out = Vec::new();
    collect_symmetry_types(expr, env, defs, &mut out, 0);
    out
}

fn collect_symmetry_types(
    expr: &Expr,
    env: &TypeEnv,
    defs: &HashMap<&str, &OpDef>,
    out: &mut Vec<String>,
    depth: usize,
) {
    if depth > 6 {
        return;
    }
    match &expr.kind {
        ExprKind::Apply { callee, args } => {
            if let ExprKind::Ident(f) = &callee.kind {
                if f == "Permutations"
                    && args.len() == 1
                    && let ExprKind::Ident(arg) = &args[0].kind
                {
                    // Resolve `MCAcceptor` -> `Acceptor` via cfg_overrides if needed.
                    let base_name = env
                        .cfg_overrides
                        .iter()
                        .find_map(|(k, v)| if v == arg { Some(k.as_str()) } else { None })
                        .unwrap_or(arg.as_str());
                    if let Some(at) = env.atom_types.get(base_name)
                        && !out.contains(&at.spock_name)
                    {
                        out.push(at.spock_name.clone());
                    }
                } else if let Some(&d) = defs.get(f.as_str())
                    && d.params.len() == args.len()
                {
                    // Follow symmetry wrappers like `ConditionalPerm(Replicas)` in MultiPaxos_MC!
                    let bindings: HashMap<String, Expr> = d
                        .params
                        .iter()
                        .zip(args.iter())
                        .map(|(p, a)| (p.name.clone(), a.clone()))
                        .collect();
                    let sub = subst_expr(&d.body, &bindings);
                    collect_symmetry_types(&sub, env, defs, out, depth + 1);
                }
            }
        }
        ExprKind::Ident(n) => {
            if let Some(&d) = defs.get(n.as_str())
                && d.params.is_empty()
            {
                collect_symmetry_types(&d.body, env, defs, out, depth + 1);
            }
        }
        ExprKind::If { then_br, else_br, .. } => {
            collect_symmetry_types(then_br, env, defs, out, depth + 1);
            collect_symmetry_types(else_br, env, defs, out, depth + 1);
        }
        ExprKind::Infix(InfixOp::Cup, a, b) => {
            collect_symmetry_types(a, env, defs, out, depth + 1);
            collect_symmetry_types(b, env, defs, out, depth + 1);
        }
        _ => {}
    }
}
