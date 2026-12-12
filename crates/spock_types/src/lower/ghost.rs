//! Non-interference checker for `#field` ghost fields.
//!
//! Ghost fields (`struct S { #history: Seq<Event> }`) are auxiliary / specification state:
//! - Invariants, temporal properties, `spec fn`s, and ghost-field initializers/updates may freely
//!   read ghost fields.
//! - Inside `action`s, ghost state must NEVER influence observable (non-ghost) state or action
//!   enabling: guards (`require`, `require let`), control flow (`if`, `match`), choice domains
//!   (`any`, `one_of`, `random`), and non-ghost struct field values must all be ghost-free.

use std::collections::{HashMap, HashSet};

use spock_ir::{
    self as ir, ActionId, BinOp, Expr, ExprKind as K, FnId, LocalId, PathStep, Pattern, Program,
    Step, Ty, Type, TypeDefKind, TypeId,
};
use spock_syntax::{Diagnostic, Span};

use super::Lowerer;

impl<'a> Lowerer<'a> {
    /// Checks that no action lets a `#field` ghost field influence guards, control flow,
    /// choice domains, or non-ghost state fields.
    pub(super) fn check_ghost_noninterference(&self) -> Result<(), Diagnostic> {
        // Fast path: if no struct in the program declares a ghost field, nothing to check.
        let has_any_ghost = self.program.types.iter().any(|td| match &td.kind {
            TypeDefKind::Struct(fields) => fields.iter().any(ir::Field::is_ghost),
            _ => false,
        });
        if !has_any_ghost {
            return Ok(());
        }

        let ghost_info = compute_ghost_info(&self.program);
        let steps_to_ids: HashSet<ActionId> = self.steps_to.values().copied().collect();

        for (idx, action) in self.program.actions.iter().enumerate() {
            let aid = ActionId(idx as u32);
            if steps_to_ids.contains(&aid) {
                continue;
            }
            let mut tainted = HashSet::new();
            check_step(&self.program, &ghost_info, &action.body, &mut tainted)?;
        }
        Ok(())
    }
}

fn ghost_err(p: &Program, span: ir::Span, msg: impl Into<String>) -> Diagnostic {
    let d = Diagnostic::new(Span { lo: span.lo, hi: span.hi }, msg.into());
    match p.files.get(span.file as usize) {
        Some(file) => d.in_file(file),
        None => d,
    }
}

/// Returns `true` if `ty` is a struct containing a ghost field or contains one transitively.
fn ty_has_ghost(p: &Program, ty: Ty, seen: &mut HashSet<Ty>) -> bool {
    if !seen.insert(ty) {
        return false;
    }
    match p.ty(ty) {
        Type::Set(e) | Type::Seq(e) => ty_has_ghost(p, *e, seen),
        Type::Map(k, v) => ty_has_ghost(p, *k, seen) || ty_has_ghost(p, *v, seen),
        Type::Tuple(es) => es.iter().any(|&e| ty_has_ghost(p, e, seen)),
        Type::Def(id) => match &p.def(*id).kind {
            TypeDefKind::Struct(fields) => {
                fields.iter().any(|f| f.is_ghost() || ty_has_ghost(p, f.ty, seen))
            }
            TypeDefKind::Variant(ctors) => {
                ctors.iter().any(|c| c.fields.iter().any(|f| ty_has_ghost(p, f.ty, seen)))
            }
            TypeDefKind::Atoms(_) | TypeDefKind::Abstract => false,
        },
        _ => false,
    }
}

fn field_is_ghost(p: &Program, ty: Ty, index: u32) -> bool {
    if let Type::Def(id) = *p.ty(ty)
        && let TypeDefKind::Struct(fields) = &p.def(id).kind
    {
        return fields.get(index as usize).is_some_and(ir::Field::is_ghost);
    }
    false
}

fn struct_fields_of(p: &Program, id: TypeId) -> Option<&[ir::Field]> {
    match &p.def(id).kind {
        TypeDefKind::Struct(fields) => Some(fields),
        _ => None,
    }
}

struct GhostInfo {
    /// Regular (non-`__apply_*`) functions whose bodies read a ghost field (transitively).
    fn_reads_ghost: HashSet<FnId>,
    /// Defunctionalized closure / fn-ref constructors `(type_id, ctor_idx)` whose arm body in
    /// `__apply_*` reads a ghost field (transitively). Tracked per arm so a clean closure of
    /// the same `fn(...)` signature is never tainted by an invariant's ghost-reading closure.
    ghost_ctors: HashSet<(TypeId, u32)>,
}

type CtorKey = (TypeId, u32);
type GhostEdges = (Vec<FnId>, Vec<CtorKey>);

fn compute_ghost_info(p: &Program) -> GhostInfo {
    let mut fn_reads_ghost: HashSet<FnId> = HashSet::new();
    let mut ghost_ctors: HashSet<CtorKey> = HashSet::new();
    let mut fn_edges: HashMap<FnId, GhostEdges> = HashMap::new();
    let mut ctor_edges: HashMap<CtorKey, GhostEdges> = HashMap::new();

    for (i, f) in p.fns.iter().enumerate() {
        let fid = FnId(i as u32);
        if f.name.starts_with("__apply_") {
            if let K::Match { arms, .. } = &f.body.kind {
                for (pat, arm_body) in arms {
                    if let Pattern::Ctor(tid, ci, _) = pat {
                        let mut reads = false;
                        let mut calls = Vec::new();
                        let mut ctors = Vec::new();
                        scan_fn_expr(p, arm_body, &mut reads, &mut calls, &mut ctors);
                        if reads {
                            ghost_ctors.insert((*tid, *ci));
                        }
                        ctor_edges.insert((*tid, *ci), (calls, ctors));
                    }
                }
            } else if let Some(fn_param) = f.locals.first()
                && let Type::Def(tid) = *p.ty(fn_param.ty)
            {
                // Single-arm 0-capture collapsed `__apply_N`: its lone constructor is `(tid, 0)`.
                let mut reads = false;
                let mut calls = Vec::new();
                let mut ctors = Vec::new();
                scan_fn_expr(p, &f.body, &mut reads, &mut calls, &mut ctors);
                if reads {
                    ghost_ctors.insert((tid, 0));
                }
                ctor_edges.insert((tid, 0), (calls, ctors));
            }
            continue;
        }
        let mut reads = false;
        let mut calls = Vec::new();
        let mut ctors = Vec::new();
        scan_fn_expr(p, &f.body, &mut reads, &mut calls, &mut ctors);
        if reads {
            fn_reads_ghost.insert(fid);
        }
        fn_edges.insert(fid, (calls, ctors));
    }

    let mut changed = true;
    while changed {
        changed = false;
        for (&fid, (cs, cts)) in &fn_edges {
            if !fn_reads_ghost.contains(&fid)
                && (cs.iter().any(|c| fn_reads_ghost.contains(c))
                    || cts.iter().any(|ct| ghost_ctors.contains(ct)))
            {
                fn_reads_ghost.insert(fid);
                changed = true;
            }
        }
        for (&ct_key, (cs, cts)) in &ctor_edges {
            if !ghost_ctors.contains(&ct_key)
                && (cs.iter().any(|c| fn_reads_ghost.contains(c))
                    || cts.iter().any(|ct| ghost_ctors.contains(ct)))
            {
                ghost_ctors.insert(ct_key);
                changed = true;
            }
        }
    }
    GhostInfo { fn_reads_ghost, ghost_ctors }
}

fn scan_fn_expr(
    p: &Program,
    e: &Expr,
    reads: &mut bool,
    calls: &mut Vec<FnId>,
    ctors: &mut Vec<(TypeId, u32)>,
) {
    e.visit(&mut |sub| match &sub.kind {
        K::Field(base, idx) => {
            if field_is_ghost(p, base.ty, *idx) {
                *reads = true;
            }
        }
        K::Call(fid, _) => calls.push(*fid),
        K::Ctor(tid, ci, _) => ctors.push((*tid, *ci)),
        K::Binary(
            BinOp::Eq | BinOp::Ne | BinOp::In | BinOp::Subset | BinOp::Union | BinOp::Intersect
            | BinOp::Diff,
            lhs,
            rhs,
        ) => {
            if ty_has_ghost(p, lhs.ty, &mut HashSet::new())
                || ty_has_ghost(p, rhs.ty, &mut HashSet::new())
            {
                *reads = true;
            }
        }
        K::Set(_) | K::SetOf { .. } => {
            if matches!(p.ty(sub.ty), Type::Set(elem) if ty_has_ghost(p, *elem, &mut HashSet::new()))
            {
                *reads = true;
            }
        }
        K::Map(_) | K::MapOf { .. } => {
            if matches!(p.ty(sub.ty), Type::Map(k, _) if ty_has_ghost(p, *k, &mut HashSet::new()))
            {
                *reads = true;
            }
        }
        K::Index(container, _) => {
            if matches!(p.ty(container.ty), Type::Map(k, _) if ty_has_ghost(p, *k, &mut HashSet::new()))
            {
                *reads = true;
            }
        }
        K::Choose { .. } => {
            if ty_has_ghost(p, sub.ty, &mut HashSet::new()) {
                *reads = true;
            }
        }
        K::Builtin(b, args) => {
            if builtin_inspects_ghost(p, *b, args) {
                *reads = true;
            }
        }
        K::Match { arms, .. } => {
            for (pat, _) in arms {
                if pattern_reads_ghost(p, pat) {
                    *reads = true;
                }
            }
        }
        _ => {}
    });
}

fn pattern_reads_ghost(p: &Program, pat: &Pattern) -> bool {
    match pat {
        Pattern::Struct(id, subs) => {
            if let Some(fields) = struct_fields_of(p, *id) {
                for (f, sub) in fields.iter().zip(subs.iter()) {
                    if f.is_ghost() && !matches!(sub, Pattern::Wild) {
                        return true;
                    }
                    if pattern_reads_ghost(p, sub) {
                        return true;
                    }
                }
            }
            false
        }
        Pattern::Ctor(_, _, subs) | Pattern::Tuple(subs) | Pattern::Or(subs) => {
            subs.iter().any(|s| pattern_reads_ghost(p, s))
        }
        _ => false,
    }
}

/// Collects locals bound inside ghost fields of a struct pattern (so they are marked tainted).
fn collect_pattern_ghost_bindings(
    p: &Program,
    pat: &Pattern,
    in_ghost: bool,
    out: &mut HashSet<LocalId>,
) {
    match pat {
        Pattern::Bind(lid) => {
            if in_ghost {
                out.insert(*lid);
            }
        }
        Pattern::Struct(id, subs) => {
            if let Some(fields) = struct_fields_of(p, *id) {
                for (f, sub) in fields.iter().zip(subs.iter()) {
                    collect_pattern_ghost_bindings(p, sub, in_ghost || f.is_ghost(), out);
                }
            }
        }
        Pattern::Ctor(_, _, subs) | Pattern::Tuple(subs) | Pattern::Or(subs) => {
            for s in subs {
                collect_pattern_ghost_bindings(p, s, in_ghost, out);
            }
        }
        _ => {}
    }
}

/// Returns `true` if evaluating `e` depends on any ghost field (given currently `tainted` locals).
///
/// Crucially, constructing or updating a struct's own `#ghost` fields does NOT mark the resulting
/// struct value tainted as a whole — only its non-ghost fields must stay ghost-free, while any
/// subsequent read of `s.#ghost` is inherently tainted by `field_is_ghost`.
/// Returns `true` if `b(args)` inspects structural equality / ordering of a ghost-bearing
/// set element or map key (e.g. `Set<Inner>::len()`, `Union`, `Subsets`, `Map<Inner, V>::keys()`).
fn builtin_inspects_ghost(p: &Program, b: ir::Builtin, args: &[Expr]) -> bool {
    use ir::Builtin as B;
    match b {
        B::Len => args.iter().any(|a| match p.ty(a.ty) {
            Type::Set(elem) => ty_has_ghost(p, *elem, &mut HashSet::new()),
            Type::Map(k, _) => ty_has_ghost(p, *k, &mut HashSet::new()),
            _ => false,
        }),
        B::UnionAll | B::Subsets => args.iter().any(|a| {
            matches!(p.ty(a.ty), Type::Set(elem) if ty_has_ghost(p, *elem, &mut HashSet::new()))
        }),
        B::Elements => args.iter().any(|a| {
            matches!(p.ty(a.ty), Type::Seq(elem) if ty_has_ghost(p, *elem, &mut HashSet::new()))
        }),
        B::Keys | B::HasKey | B::Remove => args.iter().any(|a| {
            matches!(p.ty(a.ty), Type::Map(k, _) if ty_has_ghost(p, *k, &mut HashSet::new()))
        }),
        B::Maps => args.first().is_some_and(|a| {
            matches!(p.ty(a.ty), Type::Set(k) if ty_has_ghost(p, *k, &mut HashSet::new()))
        }),
        _ => false,
    }
}

/// Walks an update path `(steps, val)` starting at `base_ty` and returns `Some((span, msg))`
/// if any index before a ghost field or the final value of a non-ghost field is tainted.
fn check_update_path(
    p: &Program,
    info: &GhostInfo,
    mut cur_ty: Ty,
    steps: &[PathStep],
    val: &Expr,
    tainted: &HashSet<LocalId>,
) -> Option<(ir::Span, &'static str)> {
    for step in steps {
        match step {
            PathStep::Field(idx) => {
                if field_is_ghost(p, cur_ty, *idx) {
                    return None;
                }
                if let Type::Def(id) = *p.ty(cur_ty)
                    && let Some(fields) = struct_fields_of(p, id)
                    && let Some(f) = fields.get(*idx as usize)
                {
                    cur_ty = f.ty;
                }
            }
            PathStep::Component(idx) => {
                if let Type::Tuple(es) = p.ty(cur_ty)
                    && let Some(&et) = es.get(*idx as usize)
                {
                    cur_ty = et;
                }
            }
            PathStep::Index(idx) => {
                let map_key_ghost = matches!(
                    p.ty(cur_ty),
                    Type::Map(k, _) if ty_has_ghost(p, *k, &mut HashSet::new())
                );
                if map_key_ghost || expr_is_tainted(p, info, idx, tainted) {
                    return Some((
                        idx.span,
                        "index expression of a non-ghost field update cannot depend on a ghost `#field`",
                    ));
                }
                cur_ty = match *p.ty(cur_ty) {
                    Type::Map(_, v) | Type::Seq(v) => v,
                    _ => cur_ty,
                };
            }
        }
    }
    if expr_is_tainted(p, info, val, tainted) {
        return Some((val.span, "non-ghost field update cannot depend on a ghost `#field`"));
    }
    None
}

fn expr_is_tainted(p: &Program, info: &GhostInfo, e: &Expr, tainted: &HashSet<LocalId>) -> bool {
    match &e.kind {
        K::Bool(_)
        | K::Int(_)
        | K::BitVec(_)
        | K::Float(_)
        | K::Rational(_)
        | K::Char(_)
        | K::Str(_)
        | K::Atom(_, _)
        | K::Const(_) => false,
        K::Local(lid) => tainted.contains(lid),
        K::Field(base, idx) => {
            field_is_ghost(p, base.ty, *idx) || expr_is_tainted(p, info, base, tainted)
        }
        K::Component(base, _) | K::Unary(_, base) => expr_is_tainted(p, info, base, tainted),
        K::Index(a, b) => {
            let map_key_ghost = matches!(
                p.ty(a.ty),
                Type::Map(k, _) if ty_has_ghost(p, *k, &mut HashSet::new())
            );
            map_key_ghost
                || expr_is_tainted(p, info, a, tainted)
                || expr_is_tainted(p, info, b, tainted)
        }
        K::Binary(op, a, b) => {
            if matches!(
                op,
                BinOp::Eq
                    | BinOp::Ne
                    | BinOp::In
                    | BinOp::Subset
                    | BinOp::Union
                    | BinOp::Intersect
                    | BinOp::Diff
            ) && (ty_has_ghost(p, a.ty, &mut HashSet::new())
                || ty_has_ghost(p, b.ty, &mut HashSet::new()))
            {
                return true;
            }
            expr_is_tainted(p, info, a, tainted) || expr_is_tainted(p, info, b, tainted)
        }
        K::Ctor(tid, ci, xs) => {
            info.ghost_ctors.contains(&(*tid, *ci))
                || xs.iter().any(|x| expr_is_tainted(p, info, x, tainted))
        }
        K::Set(xs) => {
            matches!(p.ty(e.ty), Type::Set(elem) if ty_has_ghost(p, *elem, &mut HashSet::new()))
                || xs.iter().any(|x| expr_is_tainted(p, info, x, tainted))
        }
        K::Builtin(b, xs) => {
            builtin_inspects_ghost(p, *b, xs)
                || xs.iter().any(|x| expr_is_tainted(p, info, x, tainted))
        }
        K::Tuple(xs) | K::Seq(xs) | K::Enabled(_, xs) => {
            xs.iter().any(|x| expr_is_tainted(p, info, x, tainted))
        }
        K::Struct(id, field_exprs) => {
            // Only non-ghost fields can taint the observable part of a struct value.
            let Some(fields) = struct_fields_of(p, *id) else {
                return field_exprs.iter().any(|x| expr_is_tainted(p, info, x, tainted));
            };
            fields
                .iter()
                .zip(field_exprs.iter())
                .any(|(f, fe)| !f.is_ghost() && expr_is_tainted(p, info, fe, tainted))
        }
        K::Update { base, updates } => {
            if expr_is_tainted(p, info, base, tainted) {
                return true;
            }
            updates.iter().any(|(steps, val)| {
                check_update_path(p, info, base.ty, steps, val, tainted).is_some()
            })
        }
        K::Map(ps) => {
            matches!(p.ty(e.ty), Type::Map(k, _) if ty_has_ghost(p, *k, &mut HashSet::new()))
                || ps.iter().any(|(k, v)| {
                    expr_is_tainted(p, info, k, tainted) || expr_is_tainted(p, info, v, tainted)
                })
        }
        K::Call(fid, args) => {
            info.fn_reads_ghost.contains(fid)
                || args.iter().any(|a| expr_is_tainted(p, info, a, tainted))
        }
        K::If { cond, then, otherwise } => {
            expr_is_tainted(p, info, cond, tainted)
                || expr_is_tainted(p, info, then, tainted)
                || expr_is_tainted(p, info, otherwise, tainted)
        }
        K::Let { local, value, body } => {
            let mut next = tainted.clone();
            if expr_is_tainted(p, info, value, tainted) {
                next.insert(*local);
            }
            expr_is_tainted(p, info, body, &next)
        }
        K::Match { scrutinee, arms } => {
            if expr_is_tainted(p, info, scrutinee, tainted) {
                return true;
            }
            for (pat, body) in arms {
                if pattern_reads_ghost(p, pat) {
                    return true;
                }
                let mut next = tainted.clone();
                collect_pattern_ghost_bindings(p, pat, false, &mut next);
                if expr_is_tainted(p, info, body, &next) {
                    return true;
                }
            }
            false
        }
        K::Quant { binders, body, .. } => {
            binders.iter().any(|(_, d)| domain_is_tainted(p, info, d, tainted))
                || expr_is_tainted(p, info, body, tainted)
        }
        K::Choose { domain, body, .. } => {
            ty_has_ghost(p, e.ty, &mut HashSet::new())
                || domain_is_tainted(p, info, domain, tainted)
                || expr_is_tainted(p, info, body, tainted)
        }
        K::SetOf { binders, filter, value } => {
            matches!(p.ty(e.ty), Type::Set(elem) if ty_has_ghost(p, *elem, &mut HashSet::new()))
                || binders.iter().any(|(_, d)| domain_is_tainted(p, info, d, tainted))
                || filter.as_deref().is_some_and(|f| expr_is_tainted(p, info, f, tainted))
                || expr_is_tainted(p, info, value, tainted)
        }
        K::MapOf { domain, value, .. } => {
            matches!(p.ty(e.ty), Type::Map(k, _) if ty_has_ghost(p, *k, &mut HashSet::new()))
                || domain_is_tainted(p, info, domain, tainted)
                || expr_is_tainted(p, info, value, tainted)
        }
    }
}

fn domain_is_tainted(
    p: &Program,
    info: &GhostInfo,
    d: &ir::Domain,
    tainted: &HashSet<LocalId>,
) -> bool {
    match d {
        ir::Domain::Set(e) => expr_is_tainted(p, info, e, tainted),
        ir::Domain::Type(_) => false,
    }
}

/// Checks a state-producing expression in `Step::Return(expr)`:
/// - Non-ghost fields of returned structs/updates must NOT depend on ghost state.
/// - Ghost fields (`#field`) MAY freely read both non-ghost and ghost state.
/// - Branch conditions (`if`, `match`) deciding the returned state must NOT depend on ghost state.
fn check_return_expr(
    p: &Program,
    info: &GhostInfo,
    e: &Expr,
    tainted: &HashSet<LocalId>,
) -> Result<(), Diagnostic> {
    match &e.kind {
        K::Struct(id, field_exprs) => {
            if let Some(fields) = struct_fields_of(p, *id) {
                for (f, fe) in fields.iter().zip(field_exprs.iter()) {
                    if !f.is_ghost() && expr_is_tainted(p, info, fe, tainted) {
                        return Err(ghost_err(
                            p,
                            fe.span,
                            format!(
                                "non-ghost field `{}` cannot depend on a ghost `#field`",
                                f.name
                            ),
                        ));
                    }
                }
            }
            Ok(())
        }
        K::Update { base, updates } => {
            check_return_expr(p, info, base, tainted)?;
            for (steps, val) in updates {
                if let Some((span, msg)) = check_update_path(p, info, base.ty, steps, val, tainted)
                {
                    return Err(ghost_err(p, span, msg));
                }
            }
            Ok(())
        }
        K::Let { local, value, body } => {
            let mut next = tainted.clone();
            if expr_is_tainted(p, info, value, tainted) {
                next.insert(*local);
            }
            check_return_expr(p, info, body, &next)
        }
        K::If { cond, then, otherwise } => {
            if expr_is_tainted(p, info, cond, tainted) {
                return Err(ghost_err(
                    p,
                    cond.span,
                    "action `if` condition cannot depend on a ghost `#field`",
                ));
            }
            check_return_expr(p, info, then, tainted)?;
            check_return_expr(p, info, otherwise, tainted)
        }
        K::Match { scrutinee, arms } => {
            if expr_is_tainted(p, info, scrutinee, tainted) {
                return Err(ghost_err(
                    p,
                    scrutinee.span,
                    "action `match` scrutinee cannot depend on a ghost `#field`",
                ));
            }
            for (pat, body) in arms {
                if pattern_reads_ghost(p, pat) {
                    return Err(ghost_err(
                        p,
                        body.span,
                        "action `match` pattern cannot inspect a ghost `#field`",
                    ));
                }
                let mut next = tainted.clone();
                collect_pattern_ghost_bindings(p, pat, false, &mut next);
                check_return_expr(p, info, body, &next)?;
            }
            Ok(())
        }
        _ => {
            if expr_is_tainted(p, info, e, tainted) {
                return Err(ghost_err(
                    p,
                    e.span,
                    "action result cannot depend on a ghost `#field`",
                ));
            }
            Ok(())
        }
    }
}

fn check_step(
    p: &Program,
    info: &GhostInfo,
    step: &Step,
    tainted: &mut HashSet<LocalId>,
) -> Result<(), Diagnostic> {
    match step {
        Step::Yield(e) => check_return_expr(p, info, e, tainted),
        Step::Stop => Ok(()),
        Step::Let { local, value, then } => {
            let was_tainted = tainted.contains(local);
            if expr_is_tainted(p, info, value, tainted) {
                tainted.insert(*local);
            }
            let res = check_step(p, info, then, tainted);
            if !was_tainted {
                tainted.remove(local);
            }
            res
        }
        Step::OneOf { domain, then, .. } => {
            if domain_is_tainted(p, info, domain, tainted) {
                return Err(ghost_err(
                    p,
                    step_span(then),
                    "action `any` / `one_of` domain cannot depend on a ghost `#field`",
                ));
            }
            check_step(p, info, then, tainted)
        }
        Step::Any(arms) => {
            for arm in arms {
                check_step(p, info, arm, tainted)?;
            }
            Ok(())
        }
        Step::If { cond, then, otherwise } => {
            if expr_is_tainted(p, info, cond, tainted) {
                return Err(ghost_err(
                    p,
                    cond.span,
                    "action guard or `if` condition cannot depend on a ghost `#field`",
                ));
            }
            check_step(p, info, then, tainted)?;
            check_step(p, info, otherwise, tainted)
        }
        Step::Match { scrutinee, arms } => {
            if expr_is_tainted(p, info, scrutinee, tainted) {
                return Err(ghost_err(
                    p,
                    scrutinee.span,
                    "action `match` / `require let` scrutinee cannot depend on a ghost `#field`",
                ));
            }
            for (pat, arm) in arms {
                if pattern_reads_ghost(p, pat) {
                    return Err(ghost_err(
                        p,
                        scrutinee.span,
                        "action `match` / `require let` pattern cannot inspect a ghost `#field`",
                    ));
                }
                check_step(p, info, arm, tainted)?;
            }
            Ok(())
        }
        Step::Bind { args, then, .. } => {
            for a in args {
                if expr_is_tainted(p, info, a, tainted) {
                    return Err(ghost_err(
                        p,
                        a.span,
                        "action call argument cannot depend on a ghost `#field`",
                    ));
                }
            }
            check_step(p, info, then, tainted)
        }
        Step::Random { domain, outcome, .. } => {
            if domain_is_tainted(p, info, domain, tainted) {
                return Err(ghost_err(
                    p,
                    outcome.span,
                    "action `random` domain cannot depend on a ghost `#field`",
                ));
            }
            check_return_expr(p, info, outcome, tainted)
        }
    }
}

fn step_span(step: &Step) -> ir::Span {
    match step {
        Step::Yield(e) => e.span,
        Step::Stop => ir::Span::default(),
        Step::Let { value, .. } => value.span,
        Step::OneOf { then, .. } => step_span(then),
        Step::Any(arms) => arms.first().map_or_else(ir::Span::default, step_span),
        Step::If { cond, .. } => cond.span,
        Step::Match { scrutinee, .. } => scrutinee.span,
        Step::Bind { args, then, .. } => args.first().map_or_else(|| step_span(then), |a| a.span),
        Step::Random { outcome, .. } => outcome.span,
    }
}
