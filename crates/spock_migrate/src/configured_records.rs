//! Specialize a record constructor whose layout is selected by the model.
//! Both arms have already gone through parsing and root validation. Only
//! discard an arm consisting of well-scoped, first-order data values.

use crate::action::{expr_has_prime, free_idents, subst_expr};
use crate::ast::{
    AssumeDecl, BoundPat, Expr, ExprKind, InfixOp, OpDef, PostfixOp, PrefixOp, QuantBound,
    TlaModule,
};
use crate::cfg::{AssignKind, CfgVal, TlcConfig};
use crate::parse::map_expr_children_mut;
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

pub(super) fn specialize<'a>(module: &'a TlaModule, cfg: &TlcConfig) -> Cow<'a, TlaModule> {
    let mut result = Cow::Borrowed(module);
    let mut flags = BTreeMap::new();
    for c in &module.constants {
        if c.arity != 0 {
            continue;
        }
        let mut bindings = cfg.constants.iter().filter(|b| b.name == c.name);
        let Some(binding) = bindings.next() else { continue };
        if binding.module.is_some() || bindings.next().is_some() {
            continue;
        }
        if let AssignKind::Value(CfgVal::Bool(value)) = binding.kind {
            flags.insert(c.name.clone(), value);
        }
        let AssignKind::Value(CfgVal::Str(value)) = &binding.kind else { continue };
        for def in &module.defs {
            if !def.params.is_empty() || cfg.constants.iter().any(|b| b.name == def.name) {
                continue;
            }
            if let ExprKind::Infix(op @ (InfixOp::Eq | InfixOp::Neq), lhs, rhs) = &def.body.kind
                && let (ExprKind::Ident(name), ExprKind::Str(literal)) = (&lhs.kind, &rhs.kind)
                && name == &c.name
            {
                flags.insert(def.name.clone(), (literal == value) == matches!(op, InfixOp::Eq));
            }
        }
    }
    if flags.is_empty() {
        return prepare_sequence_expressions(result);
    }

    let mut pinned = BTreeSet::new();
    let globals: BTreeSet<_> =
        module.constants.iter().filter(|c| c.arity == 0).map(|c| &c.name).collect();
    for (index, def) in module.defs.iter().enumerate() {
        let ExprKind::If { cond, then_br, else_br } = &def.body.kind else { continue };
        let ExprKind::Ident(name) = &cond.kind else { continue };
        let Some(&enabled) = flags.get(name) else { continue };
        if def.params.iter().any(|p| &p.name == name) {
            continue;
        }
        let (live, dead) = if enabled { (then_br, else_br) } else { (else_br, then_br) };
        let (ExprKind::RecordLit(lhs), ExprKind::RecordLit(rhs)) = (&live.kind, &dead.kind) else {
            continue;
        };
        if lhs.len() == rhs.len() && lhs.iter().all(|(key, _)| rhs.iter().any(|(k, _)| k == key)) {
            continue;
        }
        let mut fields = BTreeSet::new();
        if !rhs.iter().all(|(key, expr)| {
            fields.insert(key)
                && match &expr.kind {
                    ExprKind::Int(_) | ExprKind::Str(_) | ExprKind::Bool(_) => true,
                    ExprKind::SetLit(xs) | ExprKind::TupleLit(xs) => xs.is_empty(),
                    ExprKind::Ident(n) => def
                        .params
                        .iter()
                        .find(|p| &p.name == n)
                        .map_or_else(|| globals.contains(n), |p| p.arity == 0),
                    _ => false,
                }
        }) {
            continue;
        }

        // A later edit of the generated model's constants must not select
        // a layout different from the one chosen at migration time.
        if pinned.insert(name.clone()) {
            let span = cond.span;
            let expr = Expr::new(
                ExprKind::Infix(
                    InfixOp::Eq,
                    cond.clone(),
                    Box::new(Expr::new(ExprKind::Bool(enabled), span)),
                ),
                span,
            );
            result.to_mut().assumes.push(AssumeDecl { name: None, expr, span });
        }
        result.to_mut().defs[index].body = (**live).clone();
    }
    prepare_sequence_expressions(result)
}

/// Put a `1..n` function where emission already knows whether a sequence is expected.
/// A `LET` binding is emitted with no expected type, so `SelectSeq`, `\o` and a
/// `Seq` field see a map. Inlining leaves the literal at the use, which passes
/// `Seq` only when that use wants a sequence. A one-element bag stays a map.
fn prepare_sequence_expressions<'a>(module: Cow<'a, TlaModule>) -> Cow<'a, TlaModule> {
    let records = record_assignments(module.as_ref());
    let mut changed = false;
    let defs: Vec<OpDef> = module
        .defs
        .iter()
        .map(|def| {
            let body = rewrite_sequence_expr(&def.body, &records, &mut changed);
            let mut next = def.clone();
            next.body = body;
            next
        })
        .collect();
    let assumes: Vec<AssumeDecl> = module
        .assumes
        .iter()
        .map(|assume| {
            let expr = rewrite_sequence_expr(&assume.expr, &records, &mut changed);
            let mut next = assume.clone();
            next.expr = expr;
            next
        })
        .collect();
    let sequence_ops = sequence_shaped_ops(&defs);
    let tuple_ops = tuple_shaped_ops(&defs);
    let force = ops_used_as_sequences(&defs, &assumes, &sequence_ops, &tuple_ops);
    let mut defs = defs;
    for def in &mut defs {
        if force.contains(&def.name)
            && let Some(body) = wrap_sequence_tail(&def.body)
        {
            def.body = body;
            changed = true;
        }
    }
    if !changed {
        return module;
    }
    let mut owned = module.into_owned();
    owned.defs = defs;
    owned.assumes = assumes;
    Cow::Owned(owned)
}

fn sequence_shaped_ops(defs: &[OpDef]) -> HashSet<String> {
    defs.iter()
        .filter(|def| {
            def.params.iter().all(|p| p.arity == 0) && tail_is_sequence_function(&def.body)
        })
        .map(|def| def.name.clone())
        .collect()
}

fn tuple_shaped_ops(defs: &[OpDef]) -> HashSet<String> {
    defs.iter()
        .filter(
            |def| matches!(tail_expr(&def.body).kind, ExprKind::TupleLit(ref xs) if xs.len() != 1),
        )
        .map(|def| def.name.clone())
        .collect()
}

fn ops_used_as_sequences(
    defs: &[OpDef],
    assumes: &[AssumeDecl],
    sequence_ops: &HashSet<String>,
    tuple_ops: &HashSet<String>,
) -> HashSet<String> {
    let mut found = HashSet::new();
    for def in defs {
        collect_sequence_uses(&def.body, sequence_ops, tuple_ops, &mut found);
    }
    for assume in assumes {
        collect_sequence_uses(&assume.expr, sequence_ops, tuple_ops, &mut found);
    }
    found
}

fn collect_sequence_uses(
    expr: &Expr,
    sequence_ops: &HashSet<String>,
    tuple_ops: &HashSet<String>,
    found: &mut HashSet<String>,
) {
    if let ExprKind::Infix(InfixOp::Eq | InfixOp::Neq, lhs, rhs) = &expr.kind {
        let left_seq = sequence_operand(lhs, sequence_ops);
        let right_seq = sequence_operand(rhs, sequence_ops);
        let left_tuple = tuple_operand(lhs, tuple_ops);
        let right_tuple = tuple_operand(rhs, tuple_ops);
        if left_seq.is_some() && (right_tuple || right_seq.is_some()) {
            found.extend(left_seq.clone());
        }
        if right_seq.is_some() && (left_tuple || left_seq.is_some()) {
            found.extend(right_seq);
        }
    }
    map_expr_children_mut(expr, &mut |child| {
        collect_sequence_uses(child, sequence_ops, tuple_ops, found);
        Expr::new(ExprKind::Bool(false), child.span)
    });
}

fn sequence_operand(expr: &Expr, sequence_ops: &HashSet<String>) -> Option<String> {
    match &expr.kind {
        ExprKind::Ident(name) if sequence_ops.contains(name) => Some(name.clone()),
        ExprKind::Apply { callee, .. } => match &callee.kind {
            ExprKind::Ident(name) if sequence_ops.contains(name) => Some(name.clone()),
            _ => None,
        },
        _ => None,
    }
}

fn tuple_operand(expr: &Expr, tuple_ops: &HashSet<String>) -> bool {
    match &expr.kind {
        ExprKind::TupleLit(items) => items.len() != 1,
        ExprKind::Ident(name) => tuple_ops.contains(name),
        ExprKind::Apply { callee, .. } => {
            matches!(&callee.kind, ExprKind::Ident(name) if tuple_ops.contains(name))
        }
        _ => false,
    }
}

fn tail_expr(expr: &Expr) -> &Expr {
    match &expr.kind {
        ExprKind::Let { body, .. } => tail_expr(body),
        _ => expr,
    }
}

fn tail_is_sequence_function(expr: &Expr) -> bool {
    sequence_function(tail_expr(expr)).is_some()
}

/// `SelectSeq(s, LAMBDA x: TRUE)` is `s` when `s` is a sequence, and tells inference
/// the operator returns `Seq` rather than the map a bare function literal reports.
fn wrap_sequence_tail(expr: &Expr) -> Option<Expr> {
    match &expr.kind {
        ExprKind::Let { defs, body } => {
            let wrapped = wrap_sequence_tail(body)?;
            Some(Expr::new(
                ExprKind::Let { defs: defs.clone(), body: Box::new(wrapped) },
                expr.span,
            ))
        }
        ExprKind::FuncLit { .. } if sequence_function(expr).is_some() => Some(select_all(expr)),
        _ => None,
    }
}

fn select_all(seq: &Expr) -> Expr {
    let span = seq.span;
    Expr::new(
        ExprKind::Apply {
            callee: Box::new(Expr::new(ExprKind::Ident("SelectSeq".into()), span)),
            args: vec![
                seq.clone(),
                Expr::new(
                    ExprKind::Lambda {
                        params: vec!["_keep".into()],
                        body: Box::new(Expr::new(ExprKind::Bool(true), span)),
                    },
                    span,
                ),
            ],
        },
        span,
    )
}

fn rewrite_sequence_expr(
    expr: &Expr,
    records: &HashMap<String, BTreeSet<BTreeSet<String>>>,
    changed: &mut bool,
) -> Expr {
    let walked =
        map_expr_children_mut(expr, &mut |child| rewrite_sequence_expr(child, records, changed));
    if let Some(record) = rewrite_record_function(&walked, records) {
        *changed = true;
        return record;
    }
    if let Some(inlined) = inline_sequence_let(&walked) {
        *changed = true;
        return inlined;
    }
    if let Some(normalized) = normalize_sequence_domain(&walked) {
        *changed = true;
        return normalized;
    }
    walked
}

/// `x = [a |-> 1, b |-> 2]` and `x' = [i \in {"a", "b"} |-> e]` are the same record.
/// A string-domain function stays a map unless a record assignment names those fields.
fn rewrite_record_function(
    expr: &Expr,
    records: &HashMap<String, BTreeSet<BTreeSet<String>>>,
) -> Option<Expr> {
    let ExprKind::Infix(op @ (InfixOp::Eq | InfixOp::Neq), lhs, rhs) = &expr.kind else {
        return None;
    };
    let (left_is_var, var) = if let Some(name) = assigned_var(lhs) {
        (true, name)
    } else if let Some(name) = assigned_var(rhs) {
        (false, name)
    } else {
        return None;
    };
    let func = if left_is_var { rhs.as_ref() } else { lhs.as_ref() };
    let record = string_domain_record(func, records.get(&var)?)?;
    let (left, right) =
        if left_is_var { ((**lhs).clone(), record) } else { (record, (**rhs).clone()) };
    Some(Expr::new(ExprKind::Infix(op.clone(), Box::new(left), Box::new(right)), expr.span))
}

fn assigned_var(expr: &Expr) -> Option<String> {
    match &expr.kind {
        ExprKind::Ident(name) => Some(name.clone()),
        ExprKind::Postfix(PostfixOp::Prime, inner) => match &inner.kind {
            ExprKind::Ident(name) => Some(name.clone()),
            _ => None,
        },
        _ => None,
    }
}

fn string_domain_record(expr: &Expr, known: &BTreeSet<BTreeSet<String>>) -> Option<Expr> {
    let ExprKind::FuncLit { bounds, body } = &expr.kind else { return None };
    let [bound] = bounds.as_slice() else { return None };
    let [BoundPat::Ident(index)] = bound.pats.as_slice() else { return None };
    let tags = string_set_literal(&bound.domain)?;
    let fields: BTreeSet<String> = tags.iter().cloned().collect();
    if !known.contains(&fields) {
        return None;
    }
    let rec_fields = tags
        .into_iter()
        .map(|tag| {
            let subst =
                HashMap::from([(index.clone(), Expr::new(ExprKind::Str(tag.clone()), expr.span))]);
            (tag, subst_expr(body, &subst))
        })
        .collect();
    Some(Expr::new(ExprKind::RecordLit(rec_fields), expr.span))
}

fn string_set_literal(domain: &Expr) -> Option<Vec<String>> {
    let ExprKind::SetLit(items) = &domain.kind else { return None };
    let mut tags = Vec::new();
    for item in items {
        let ExprKind::Str(tag) = &item.kind else { return None };
        if !tags.contains(tag) {
            tags.push(tag.clone());
        }
    }
    (!tags.is_empty()).then_some(tags)
}

fn record_assignments(module: &TlaModule) -> HashMap<String, BTreeSet<BTreeSet<String>>> {
    let mut out = HashMap::new();
    for def in &module.defs {
        collect_record_assignments(&def.body, &mut out);
    }
    for assume in &module.assumes {
        collect_record_assignments(&assume.expr, &mut out);
    }
    out
}

fn collect_record_assignments(expr: &Expr, out: &mut HashMap<String, BTreeSet<BTreeSet<String>>>) {
    if let ExprKind::Infix(InfixOp::Eq, lhs, rhs) = &expr.kind {
        let var = assigned_var(lhs).or_else(|| assigned_var(rhs));
        let fields = record_field_names(lhs).or_else(|| record_field_names(rhs));
        if let (Some(var), Some(fields)) = (var, fields) {
            out.entry(var).or_default().insert(fields);
        }
    }
    map_expr_children_mut(expr, &mut |child| {
        collect_record_assignments(child, out);
        Expr::new(ExprKind::Bool(false), child.span)
    });
}

fn record_field_names(expr: &Expr) -> Option<BTreeSet<String>> {
    let ExprKind::RecordLit(fields) = &expr.kind else { return None };
    let names: BTreeSet<String> = fields.iter().map(|(name, _)| name.clone()).collect();
    (names.len() == fields.len() && !names.is_empty()).then_some(names)
}

fn inline_sequence_let(expr: &Expr) -> Option<Expr> {
    let ExprKind::Let { defs, body } = &expr.kind else { return None };
    let mut subst = HashMap::new();
    let mut keep = Vec::new();
    let mut changed = false;
    for def in defs {
        let body = if subst.is_empty() { def.body.clone() } else { subst_expr(&def.body, &subst) };
        if def.params.is_empty() && !def.is_recursive && sequence_function(&body).is_some() {
            subst.insert(def.name.clone(), body);
            changed = true;
        } else {
            let mut next = def.clone();
            next.body = body;
            keep.push(next);
        }
    }
    if !changed {
        return None;
    }
    let body = subst_expr(body, &subst);
    Some(if keep.is_empty() {
        body
    } else {
        Expr::new(ExprKind::Let { defs: keep, body: Box::new(body) }, expr.span)
    })
}

fn normalize_sequence_domain(expr: &Expr) -> Option<Expr> {
    let ExprKind::FuncLit { bounds, body } = &expr.kind else { return None };
    let [bound] = bounds.as_slice() else { return None };
    let upper = integer_set_upper(&bound.domain)?;
    let domain = Expr::new(
        ExprKind::Infix(
            InfixOp::Range,
            Box::new(Expr::new(ExprKind::Int(1), expr.span)),
            Box::new(upper),
        ),
        bound.domain.span,
    );
    Some(Expr::new(
        ExprKind::FuncLit {
            bounds: vec![QuantBound { pats: bound.pats.clone(), domain }],
            body: body.clone(),
        },
        expr.span,
    ))
}

/// A function over `1..e` or `{1, 2, ..., n}`. Primed bodies stay in the action.
fn sequence_function(expr: &Expr) -> Option<()> {
    let ExprKind::FuncLit { bounds, .. } = &expr.kind else { return None };
    let [bound] = bounds.as_slice() else { return None };
    if !matches!(bound.pats.as_slice(), [BoundPat::Ident(_)]) || expr_has_prime(expr) {
        return None;
    }
    range_upper_bound(&bound.domain).or_else(|| integer_set_upper(&bound.domain)).map(|_| ())
}

fn range_upper_bound(domain: &Expr) -> Option<Expr> {
    if let ExprKind::Infix(InfixOp::Range, lo, hi) = &domain.kind
        && matches!(lo.kind, ExprKind::Int(1))
    {
        return Some((**hi).clone());
    }
    None
}

fn integer_set_upper(domain: &Expr) -> Option<Expr> {
    let ExprKind::SetLit(items) = &domain.kind else { return None };
    if items.is_empty() {
        return None;
    }
    let mut nums = Vec::with_capacity(items.len());
    for item in items {
        let ExprKind::Int(n) = item.kind else { return None };
        nums.push(n);
    }
    nums.sort_unstable();
    nums.dedup();
    if nums.first() != Some(&1) || nums.windows(2).any(|w| w[1] != w[0] + 1) {
        return None;
    }
    Some(Expr::new(ExprKind::Int(*nums.last()?), domain.span))
}

fn permutations(expr: &Expr, cfg: &TlcConfig) -> bool {
    use ExprKind::*;
    match &expr.kind {
        Apply { callee, args } if matches!(&callee.kind, Ident(n) if n == "Permutations") => {
            let [Expr { kind: Ident(set), .. }] = args.as_slice() else { return false };
            cfg.constants.iter().any(|c| {
                let AssignKind::Value(CfgVal::Set(xs)) = &c.kind else { return false };
                &c.name == set && xs.iter().all(|x| matches!(x, CfgVal::ModelValue(_)))
            })
        }
        Infix(InfixOp::Cup, a, b) => permutations(a, cfg) && permutations(b, cfg),
        SetFilter { bound, .. } => permutations(&bound.domain, cfg),
        _ => false,
    }
}

fn alternate_records(expr: &Expr) -> bool {
    let ExprKind::If { then_br, else_br, .. } = &expr.kind else { return false };
    matches!((&then_br.kind, &else_br.kind), (ExprKind::RecordLit(l), ExprKind::RecordLit(r)) if l.len() != r.len())
}

/// Retry inference for a single configured specification whose alternative
/// record layouts pull in mutually incompatible helper operators.
pub(super) fn slice(module: &TlaModule, cfg: &TlcConfig) -> Option<TlaModule> {
    let spec = cfg.specification.as_ref()?;
    if let Some(sym) = &cfg.symmetry {
        let def = module.defs.iter().find(|d| d.name == *sym)?;
        if !permutations(&def.body, cfg) {
            return None;
        }
    }
    if cfg.view.is_some()
        || cfg.alias.is_some()
        || !module.instances.is_empty()
        || !module.defs.iter().any(|d| alternate_records(&d.body))
    {
        return None;
    }
    let mut flags = HashMap::new();
    let mut seen = HashSet::new();
    let mut modified = module.clone();
    for a in &cfg.constants {
        let AssignKind::Value(v) = &a.kind else { return None };
        if a.module.is_some() || !seen.insert(&a.name) {
            return None;
        }
        let c = module.constants.iter().find(|c| c.name == a.name && c.arity == 0)?;
        let value = match v {
            CfgVal::Bool(b) => ExprKind::Bool(*b),
            CfgVal::Str(s) => ExprKind::Str(s.clone()),
            _ => continue,
        };
        flags.insert(a.name.clone(), v.clone());
        let span = c.span;
        let expr = Expr::new(
            ExprKind::Infix(
                InfixOp::Eq,
                Box::new(Expr::new(ExprKind::Ident(a.name.clone()), span)),
                Box::new(Expr::new(value, span)),
            ),
            span,
        );
        modified.assumes.push(AssumeDecl { name: None, expr, span });
    }
    if flags.is_empty() {
        return None;
    }
    let mut globals = HashMap::new();
    for name in module.variables.iter().chain(module.constants.iter().map(|c| &c.name)) {
        if globals.insert(name.clone(), 0).is_some() {
            return None;
        }
    }
    for d in &module.defs {
        if globals.insert(d.name.clone(), d.params.len()).is_some() {
            return None;
        }
    }
    if module.extends.iter().any(|m| m == "TLC") {
        globals.insert("Permutations".into(), 1);
    }
    if module.extends.iter().any(|m| m == "FiniteSets") {
        globals.insert("Cardinality".into(), 1);
        globals.insert("IsFiniteSet".into(), 1);
    }
    let mut selected_layout = false;
    for d in &mut modified.defs {
        let mut names = HashSet::new();
        free_idents(&d.body, &mut names);
        for p in &d.params {
            if globals.contains_key(&p.name) || p.arity != 0 {
                return None;
            }
            names.remove(&p.name);
        }
        if names.iter().any(|name| !globals.contains_key(name)) {
            return None;
        }
        let folded = fold(&d.body, &flags, &globals)?;
        selected_layout |=
            alternate_records(&d.body) && matches!(&folded.kind, ExprKind::RecordLit(_));
        d.body = folded;
        if d.params.is_empty()
            && let ExprKind::Bool(v) = &d.body.kind
        {
            flags.insert(d.name.clone(), CfgVal::Bool(*v));
        }
    }
    if !selected_layout {
        return None;
    }
    // Only unreferenced helpers may be discarded. ASSUME and every active
    // cfg root survive; compute transitive references before filtering.
    let mut live = HashSet::from([spec.clone()]);
    live.extend(
        cfg.init
            .iter()
            .chain(&cfg.next)
            .chain(&cfg.invariants)
            .chain(&cfg.properties)
            .chain(&cfg.action_constraints)
            .chain(&cfg.constraints)
            .cloned(),
    );
    for a in &modified.assumes {
        free_idents(&a.expr, &mut live);
    }
    loop {
        let old = live.len();
        for def in &modified.defs {
            if live.contains(&def.name) {
                free_idents(&def.body, &mut live);
            }
        }
        if old == live.len() {
            break;
        }
    }
    modified.defs.retain(|d| live.contains(&d.name));
    Some(modified)
}

fn fold(
    e: &Expr,
    flags: &HashMap<String, CfgVal>,
    globals: &HashMap<String, usize>,
) -> Option<Expr> {
    use ExprKind::*;
    // Refuse shadowing, unknown calls and unsupported syntax before folding,
    // even in a branch the selected configuration cannot evaluate.
    let bound =
        |b: &QuantBound| b.pats.iter().flat_map(|p| p.names()).any(|n| globals.contains_key(n));
    if let Apply { callee, args } = &e.kind {
        let Ident(n) = &callee.kind else { return None };
        if globals.get(n) != Some(&args.len()) {
            return None;
        }
        let args = args.iter().map(|a| fold(a, flags, globals)).collect::<Option<_>>()?;
        return Some(Expr::new(Apply { callee: callee.clone(), args }, e.span));
    }
    if match &e.kind {
        Ident(n) => globals.get(n).is_some_and(|arity| *arity != 0),
        RecordLit(fields) | RecordSet(fields) => {
            let mut names = HashSet::new();
            fields.iter().any(|(name, _)| !names.insert(name))
        }
        Let { defs, .. } => {
            defs.iter().any(|d| globals.contains_key(&d.name) || !d.params.is_empty())
        }
        Quant { bounds, .. } | FuncLit { bounds, .. } | SetMap { bounds, .. } => {
            bounds.iter().any(bound)
        }
        SetFilter { bound: b, .. } => bound(b),
        Choose { pat, .. } => pat.names().iter().any(|n| globals.contains_key(*n)),
        Unsupported(_)
        | ModuleRef { .. }
        | Lambda { .. }
        | UnboundedQuant { .. }
        | TemporalQuant { .. }
        | Infix(InfixOp::Other(_), ..) => true,
        _ => false,
    } {
        return None;
    }
    let mut valid = true;
    let e = map_expr_children_mut(e, &mut |x| {
        fold(x, flags, globals).unwrap_or_else(|| {
            valid = false;
            x.clone()
        })
    });
    if !valid {
        return None;
    }
    let constant = |x: &Expr| match &x.kind {
        Ident(n) => flags.get(n).cloned(),
        Str(s) => Some(CfgVal::Str(s.clone())),
        Bool(b) => Some(CfgVal::Bool(*b)),
        _ => None,
    };
    let b = |x: &Expr| match constant(x) {
        Some(CfgVal::Bool(v)) => Some(v),
        _ => None,
    };
    let boolean = |v| Expr::new(Bool(v), e.span);
    Some(match &e.kind {
        Prefix(PrefixOp::Not, x) if b(x).is_some() => boolean(b(x) == Some(false)),
        Infix(op @ (InfixOp::Eq | InfixOp::Neq), a, c)
            if matches!(
                (constant(a), constant(c)),
                (Some(CfgVal::Str(_)), Some(CfgVal::Str(_)))
                    | (Some(CfgVal::Bool(_)), Some(CfgVal::Bool(_)))
            ) =>
        {
            boolean((constant(a) == constant(c)) == matches!(op, InfixOp::Eq))
        }
        Infix(InfixOp::And, a, c) if b(a).is_some() => {
            if b(a) == Some(true) {
                *c.clone()
            } else {
                boolean(false)
            }
        }
        // An action disjunction enumerates alternatives. TRUE does not
        // suppress the assignments or errors of another alternative.
        Infix(InfixOp::Or, a, c) if b(a) == Some(false) => *c.clone(),
        Infix(InfixOp::Implies, a, c) if b(a).is_some() => {
            if b(a) == Some(true) {
                *c.clone()
            } else {
                boolean(true)
            }
        }
        // IF demands a single Boolean condition. Here, unlike a positive
        // action guard, a true left operand makes the rest unreachable.
        If { cond, then_br, .. } if matches!(&cond.kind, Infix(InfixOp::Or, lhs, _) if b(lhs) == Some(true)) => {
            *then_br.clone()
        }
        If { cond, then_br, else_br } if b(cond).is_some() => {
            if b(cond) == Some(true) {
                *then_br.clone()
            } else {
                *else_br.clone()
            }
        }
        Case { arms, other } => {
            let keep =
                arms.iter().filter(|(g, _)| b(g) != Some(false)).cloned().collect::<Vec<_>>();
            if keep.is_empty() {
                if let Some(other) = other { *other.clone() } else { e }
            } else {
                Expr::new(Case { arms: keep, other: other.clone() }, e.span)
            }
        }
        ConjList(xs) | DisjList(xs) => {
            let all = matches!(e.kind, ConjList(_));
            let mut keep = Vec::new();
            for x in xs {
                if b(x) == Some(all) {
                    continue;
                }
                keep.push(x.clone());
                if all && b(x) == Some(false) {
                    break;
                }
            }
            match keep.len() {
                0 => boolean(all),
                1 => keep.pop().unwrap(),
                _ => Expr::new(if all { ConjList(keep) } else { DisjList(keep) }, e.span),
            }
        }
        _ => e,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sequence_comparison_keeps_the_function_a_sequence() {
        let source = r#"---- MODULE SeqCmp ----
EXTENDS Sequences, Integers
VARIABLE step
Filter(h) ==
    LET positions == [i \in 1..Len(h) |-> i]
        kept == SelectSeq(positions, LAMBDA i: TRUE)
    IN [i \in 1..Len(kept) |-> h[kept[i]]]
Expected == <<1, 2>>
Init == step = 0
Next == step' = 1
Inv == Filter(<<1, 2>>) = Expected
===="#;
        let module = crate::parse::parse_tla(source).unwrap();
        let cfg = crate::cfg::parse_cfg("INIT Init\nNEXT Next\nINVARIANT Inv\n").unwrap();
        let selected = specialize(&module, &cfg);
        let filter = selected.defs.iter().find(|d| d.name == "Filter").unwrap();
        let inv = selected.defs.iter().find(|d| d.name == "Inv").unwrap();
        let rendered = format!("{:?}", filter.body);
        assert!(rendered.contains("_keep"), "filter={rendered}\ninv={:?}", inv.body);
    }

    #[test]
    fn action_alternatives_after_a_true_flag_are_still_live() {
        for next in [r"On \/ Step", " \n    \\/ On\n    \\/ Off\n    \\/ Step"] {
            let source = format!(
                r#"---- MODULE Branches ----
CONSTANT On, Off
VARIABLE item
Make(i) == [value |-> i]
Idle == IF On THEN [n |-> 0] ELSE [n |-> 0, detail |-> Make(1)]
Init == item = Idle
Step == item' = [item EXCEPT !.n = 1]
Guard == IF On \/ Off THEN TRUE ELSE FALSE
Next == {next}
Spec == Init /\ [][Next]_item
===="#
            );
            let module = crate::parse::parse_tla(&source).unwrap();
            let cfg =
                crate::cfg::parse_cfg("CONSTANTS On = TRUE Off = FALSE\nSPECIFICATION Spec\n")
                    .unwrap();
            let selected = slice(&module, &cfg).unwrap();
            let condition = module.defs.iter().find(|d| d.name == "Guard").unwrap();
            let flags = HashMap::from([("On".to_string(), CfgVal::Bool(true))]);
            assert!(matches!(
                fold(&condition.body, &flags, &HashMap::new()).unwrap().kind,
                ExprKind::Bool(true)
            ));
            let action = selected.defs.iter().find(|d| d.name == "Next").unwrap();
            let mut refs = HashSet::new();
            free_idents(&action.body, &mut refs);
            assert!(refs.contains("Step"), "{:?}", action.body);
            assert!(refs.contains("On"));
            assert!(!refs.contains("Off"));
            assert!(selected.defs.iter().any(|d| d.name == "Step"));
        }
    }
}
