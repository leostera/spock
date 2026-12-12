//! Pure-Rust in-process EPR (Effectively Propositional) prover built on [`crate::cdcl`].
//!
//! Discharges inductive invariant proofs for relational distributed protocols (`TCommit`,
//! `TwoPhase`, `SimpleAllocator`, `KeyValueStore`, lock servers, etc.) in microseconds with
//! zero external solver subprocesses — even on machines without `z3` installed.
//!
//! ## Soundness guarantee
//!
//! By the Bernays–Schönfinkel (EPR) finite-model theorem, a stratified first-order formula
//! with no function symbols returning an uninterpreted (`Abstract`) sort and no `∀∃`
//! quantifier alternation over an `Abstract` sort is satisfiable over *some* non-empty domain
//! iff it is satisfiable over a domain of size `1..=bound`, where `bound` is the number of
//! existential / ground constants of that sort in the negated obligation.
//!
//! Each `Abstract` sort `S` is encoded over slots `0..bound` with monotonic `active[i]` flags
//! (`active[0] = true`, `active[i + 1] => active[i]`), so a single SAT query simultaneously
//! covers every domain size `1, 2, ..., bound`. Every `Unsat` verdict is checked in-process
//! by [`crate::cdcl::verify_rup`] before returning [`EprStatus::Proved`].
//!
//! Any obligation outside this fragment (integers, sequences, `choose`, recursive functions,
//! `∀∃` alternation over abstract sorts, maps returning abstract sorts, or `Sat` results
//! needing CTI decoding) returns [`EprStatus::Fallback`] and is handled seamlessly by the
//! SMT-LIB2 backend.

use rustc_hash::{FxHashMap, FxHashSet};
use spock_ir::{
    ActionId, BinOp, Builtin, ConstId, Domain, Expr, ExprKind, FnId, LocalId, PathStep, Pattern,
    Program, Step, Ty, Type, TypeDefKind, TypeId, UnOp,
};

use crate::cdcl::{Cnf, Lit, SatResult};

/// Cap on concrete enumerated keys per `Set`/`Map` to avoid CNF blowup on large finite enums.
const MAX_KEYS: usize = 64;
/// Cap on the Herbrand domain bound of a single `Abstract` sort per VC.
const MAX_ABSTRACT_BOUND: usize = 6;

/// Outcome of attempting to discharge a proof in-process.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum EprStatus {
    /// Every obligation was proved in-process and RUP-verified.
    Proved { obligations: usize, proved_total_maps: Vec<String> },
    /// Outside the EPR fragment or a counterexample was found; fall back to SMT-LIB2.
    Fallback,
}

/// Attempts to prove `program`'s model completely in-process via EPR + CDCL + RUP.
pub(crate) fn try_prove(program: &Program, check_vacuity: bool) -> EprStatus {
    // Temporal properties (liveness/refinement lowering) fall back to SMT for now.
    if !program.model.properties.is_empty()
        || crate::encode::bitvec_eligibility(program).is_err()
        || crate::encode::probability_eligibility(program).is_err()
    {
        return EprStatus::Fallback;
    }

    // Collect inductive conjuncts (same splitting semantics as `encode.rs`).
    let ind_fns = if program.model.inductive.is_empty() {
        &program.model.invariants
    } else {
        &program.model.inductive
    };
    let mut inductive: Vec<(&str, FnId, &Expr)> = Vec::new();
    for &fid in ind_fns {
        let f = &program.fns[fid.index()];
        collect_conjuncts(&f.name, fid, &f.body, &mut inductive);
    }

    // Quick fragment check on the program's state, consts, actions, and predicates.
    if !program_in_epr(program, &inductive) {
        return EprStatus::Fallback;
    }

    // Expand `init` and `next` into symbolic action branches.
    let Some(init_branches) = expand_action(program, program.model.init, false) else {
        return EprStatus::Fallback;
    };
    let Some(next_branches) = expand_action(program, program.model.next, true) else {
        return EprStatus::Fallback;
    };

    // 1. Vacuity check: if assumptions exist, verify they are SAT in EPR.
    if check_vacuity && !program.model.assumptions.is_empty() {
        let mut bounds = FxHashMap::default();
        if !count_consts_bounds(program, &mut bounds) {
            return EprStatus::Fallback;
        }
        for &aid in &program.model.assumptions {
            let f = &program.fns[aid.index()];
            if !count_expr_bounds(program, &f.body, true, false, &mut bounds) {
                return EprStatus::Fallback;
            }
        }
        match check_assumptions_sat(program, &bounds) {
            Some(true) => {}
            _ => return EprStatus::Fallback,
        }
    }

    // 2. Automatically prove total-map domain invariants on `State` map fields.
    let state_fields = match &program.types[program.state.index()].kind {
        TypeDefKind::Struct(fields) => fields.as_slice(),
        _ => return EprStatus::Fallback,
    };
    let mut map_fields: Vec<(usize, String)> = Vec::new();
    for (i, f) in state_fields.iter().enumerate() {
        if matches!(program.tys[f.ty.index()], Type::Map(_, _)) {
            map_fields.push((i, f.name.clone()));
        }
    }
    let Some((proved_total_indices, proved_total_maps)) =
        prove_total_maps_epr(program, &init_branches, &next_branches, &map_fields)
    else {
        return EprStatus::Fallback;
    };
    // EPR map indexing treats every map lookup as total (no key-presence well-definedness check).
    // Only stay in EPR when every map index in the program targets a proved-total `State` field.
    if !all_map_indices_proved_total(program, &proved_total_indices) {
        return EprStatus::Fallback;
    }

    let mut obligations = 0usize;

    // 3. Initiation: for each `init` branch and inductive conjunct, prove `Init => Ind`.
    for b in &init_branches {
        for &(_, fid, conj) in &inductive {
            obligations += 1;
            match check_init_vc(program, b, fid, conj) {
                Some(true) => {}
                _ => return EprStatus::Fallback,
            }
        }
    }

    // 4. Consecution: for each `next` branch, prove `Ind /\ Next => Ind'` and step properties.
    for b in &next_branches {
        for &(_, fid, conj) in &inductive {
            obligations += 1;
            match check_step_inductive_vc(program, b, &inductive, &proved_total_indices, fid, conj)
            {
                Some(true) => {}
                _ => return EprStatus::Fallback,
            }
        }
        for &sp_id in &program.model.step_properties {
            obligations += 1;
            match check_step_property_vc(program, b, &inductive, &proved_total_indices, sp_id) {
                Some(true) => {}
                _ => return EprStatus::Fallback,
            }
        }
    }

    // 5. Safety implication: `Ind => Inv` for every invariant.
    for &inv_id in &program.model.invariants {
        obligations += 1;
        // Fast path: if `inv_id` is already in `ind_fns`, it is identically implied.
        if ind_fns.contains(&inv_id) {
            continue;
        }
        match check_safety_vc(program, &inductive, &proved_total_indices, inv_id) {
            Some(true) => {}
            _ => return EprStatus::Fallback,
        }
    }

    EprStatus::Proved { obligations, proved_total_maps }
}

fn collect_conjuncts<'a>(
    name: &'a str,
    fid: FnId,
    e: &'a Expr,
    out: &mut Vec<(&'a str, FnId, &'a Expr)>,
) {
    if let ExprKind::Binary(BinOp::And, a, b) = &e.kind {
        collect_conjuncts(name, fid, a, out);
        collect_conjuncts(name, fid, b, out);
    } else {
        out.push((name, fid, e));
    }
}

fn expr_has_index(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Index(_, _) => true,
        ExprKind::Bool(_)
        | ExprKind::Int(_)
        | ExprKind::BitVec(_)
        | ExprKind::Float(_)
        | ExprKind::Rational(_)
        | ExprKind::Char(_)
        | ExprKind::Str(_)
        | ExprKind::Atom(..)
        | ExprKind::Const(_)
        | ExprKind::Local(_) => false,
        ExprKind::Field(x, _) | ExprKind::Component(x, _) | ExprKind::Unary(_, x) => {
            expr_has_index(x)
        }
        ExprKind::Binary(_, a, b) => expr_has_index(a) || expr_has_index(b),
        ExprKind::Builtin(_, xs)
        | ExprKind::Call(_, xs)
        | ExprKind::Struct(_, xs)
        | ExprKind::Tuple(xs)
        | ExprKind::Set(xs)
        | ExprKind::Seq(xs)
        | ExprKind::Ctor(_, _, xs) => xs.iter().any(expr_has_index),
        ExprKind::Map(ps) => {
            ps.len() >= 2 || ps.iter().any(|(k, v)| expr_has_index(k) || expr_has_index(v))
        }
        ExprKind::Update { base, updates } => {
            expr_has_index(base)
                || updates.iter().any(|(path, v)| {
                    expr_has_index(v)
                        || path.iter().any(|s| matches!(s, PathStep::Index(i) if expr_has_index(i)))
                })
        }
        ExprKind::If { cond, then, otherwise } => {
            expr_has_index(cond) || expr_has_index(then) || expr_has_index(otherwise)
        }
        ExprKind::Match { scrutinee, arms } => {
            expr_has_index(scrutinee) || arms.iter().any(|(_, b)| expr_has_index(b))
        }
        ExprKind::Let { value, body, .. } => expr_has_index(value) || expr_has_index(body),
        ExprKind::Quant { binders, body, .. } => {
            binders.iter().any(|(_, d)| matches!(d, Domain::Set(s) if expr_has_index(s)))
                || expr_has_index(body)
        }
        ExprKind::Choose { domain, body, .. } => {
            matches!(domain.as_ref(), Domain::Set(s) if expr_has_index(s)) || expr_has_index(body)
        }
        ExprKind::SetOf { binders, filter, value } => {
            binders.iter().any(|(_, d)| matches!(d, Domain::Set(s) if expr_has_index(s)))
                || filter.as_ref().is_some_and(|f| expr_has_index(f))
                || expr_has_index(value)
        }
        ExprKind::MapOf { domain, value, .. } => {
            matches!(domain.as_ref(), Domain::Set(s) if expr_has_index(s)) || expr_has_index(value)
        }
        ExprKind::Enabled(..) => false,
    }
}

/// Returns true when every reachable map index (`m[k]` or nested `m[k]...` update) only indexes
/// a verified `State` parameter's proved-total field (`self.<fi>`), never an arbitrary
/// `State`-typed value (such as `State { ..self, m: {} }` or a helper's return value).
fn all_map_indices_proved_total(program: &Program, proved_total_indices: &[usize]) -> bool {
    fn is_state_param(e: &Expr, state_params: &FxHashSet<LocalId>) -> bool {
        matches!(&e.kind, ExprKind::Local(lid) if state_params.contains(lid))
    }
    fn is_proved_state_field(
        m: &Expr,
        proved: &[usize],
        state_params: &FxHashSet<LocalId>,
    ) -> bool {
        matches!(
            &m.kind,
            ExprKind::Field(base, fi)
                if is_state_param(base, state_params) && proved.contains(&(*fi as usize))
        )
    }
    fn pat_locals(pat: &spock_ir::Pattern, out: &mut Vec<LocalId>) {
        match pat {
            spock_ir::Pattern::Wild
            | spock_ir::Pattern::Bool(_)
            | spock_ir::Pattern::Int(_)
            | spock_ir::Pattern::BitVec(_)
            | spock_ir::Pattern::Float(_)
            | Pattern::Rational(_)
            | spock_ir::Pattern::Char(_)
            | spock_ir::Pattern::Str(_)
            | spock_ir::Pattern::Atom(..) => {}
            spock_ir::Pattern::Bind(lid) => out.push(*lid),
            spock_ir::Pattern::Struct(_, ps)
            | spock_ir::Pattern::Tuple(ps)
            | spock_ir::Pattern::Ctor(_, _, ps)
            | spock_ir::Pattern::Or(ps) => {
                for p in ps {
                    pat_locals(p, out);
                }
            }
        }
    }
    fn expr_ok(
        program: &Program,
        e: &Expr,
        proved: &[usize],
        state_params: &FxHashSet<LocalId>,
        depth: usize,
    ) -> bool {
        if depth >= 16 {
            return false;
        }
        match &e.kind {
            ExprKind::BitVec(_)
            | ExprKind::Float(_)
            | ExprKind::Rational(_)
            | ExprKind::Char(_)
            | ExprKind::Str(_) => false,
            ExprKind::Bool(_)
            | ExprKind::Int(_)
            | ExprKind::Atom(..)
            | ExprKind::Const(_)
            | ExprKind::Local(_) => true,
            ExprKind::Field(b, _) | ExprKind::Component(b, _) | ExprKind::Unary(_, b) => {
                expr_ok(program, b, proved, state_params, depth)
            }
            ExprKind::Index(m, k) => {
                let map_ok = !matches!(program.tys[m.ty.index()], Type::Map(_, _))
                    || is_proved_state_field(m, proved, state_params);
                map_ok
                    && expr_ok(program, m, proved, state_params, depth)
                    && expr_ok(program, k, proved, state_params, depth)
            }
            ExprKind::Binary(_, a, b) => {
                expr_ok(program, a, proved, state_params, depth)
                    && expr_ok(program, b, proved, state_params, depth)
            }
            ExprKind::Call(fid, xs) => {
                if !xs.iter().all(|x| expr_ok(program, x, proved, state_params, depth)) {
                    return false;
                }
                let callee = &program.fns[fid.index()];
                let mut callee_params = FxHashSet::default();
                for (i, a) in xs.iter().enumerate() {
                    if is_state_param(a, state_params) {
                        callee_params.insert(LocalId(i as u32));
                    }
                }
                expr_ok(program, &callee.body, proved, &callee_params, depth + 1)
            }
            ExprKind::Builtin(_, xs)
            | ExprKind::Struct(_, xs)
            | ExprKind::Ctor(_, _, xs)
            | ExprKind::Tuple(xs)
            | ExprKind::Set(xs)
            | ExprKind::Seq(xs) => {
                xs.iter().all(|x| expr_ok(program, x, proved, state_params, depth))
            }
            ExprKind::Map(pairs) => pairs.iter().all(|(k, v)| {
                expr_ok(program, k, proved, state_params, depth)
                    && expr_ok(program, v, proved, state_params, depth)
            }),
            ExprKind::If { cond, then, otherwise } => {
                expr_ok(program, cond, proved, state_params, depth)
                    && expr_ok(program, then, proved, state_params, depth)
                    && expr_ok(program, otherwise, proved, state_params, depth)
            }
            ExprKind::Match { scrutinee, arms } => {
                expr_ok(program, scrutinee, proved, state_params, depth)
                    && arms.iter().all(|(pat, body)| {
                        let mut bound = Vec::new();
                        pat_locals(pat, &mut bound);
                        let mut inner = state_params.clone();
                        for lid in bound {
                            inner.remove(&lid);
                        }
                        expr_ok(program, body, proved, &inner, depth)
                    })
            }
            ExprKind::Update { base, updates } => {
                expr_ok(program, base, proved, state_params, depth)
                    && updates.iter().all(|(path, v)| {
                        expr_ok(program, v, proved, state_params, depth)
                            && path.iter().enumerate().all(|(pi, step)| match step {
                                PathStep::Index(k) => {
                                    let nested_map_ok = pi + 1 == path.len()
                                        || match path.first() {
                                            Some(PathStep::Field(fi))
                                                if pi == 1
                                                    && is_state_param(base, state_params) =>
                                            {
                                                proved.contains(&(*fi as usize))
                                            }
                                            _ => false,
                                        };
                                    nested_map_ok
                                        && expr_ok(program, k, proved, state_params, depth)
                                }
                                PathStep::Field(_) | PathStep::Component(_) => true,
                            })
                    })
            }
            ExprKind::Let { local, value, body } => {
                if !expr_ok(program, value, proved, state_params, depth) {
                    return false;
                }
                let mut inner = state_params.clone();
                if is_state_param(value, state_params) {
                    inner.insert(*local);
                } else {
                    inner.remove(local);
                }
                expr_ok(program, body, proved, &inner, depth)
            }
            ExprKind::Quant { binders, body, .. } => {
                let mut inner = state_params.clone();
                for (lid, d) in binders {
                    if let Domain::Set(s) = d
                        && !expr_ok(program, s, proved, &inner, depth)
                    {
                        return false;
                    }
                    inner.remove(lid);
                }
                expr_ok(program, body, proved, &inner, depth)
            }
            ExprKind::Choose { local, domain, body } => {
                if let Domain::Set(s) = domain.as_ref()
                    && !expr_ok(program, s, proved, state_params, depth)
                {
                    return false;
                }
                let mut inner = state_params.clone();
                inner.remove(local);
                expr_ok(program, body, proved, &inner, depth)
            }
            ExprKind::SetOf { binders, filter, value } => {
                let mut inner = state_params.clone();
                for (lid, d) in binders {
                    if let Domain::Set(s) = d
                        && !expr_ok(program, s, proved, &inner, depth)
                    {
                        return false;
                    }
                    inner.remove(lid);
                }
                filter.as_ref().is_none_or(|f| expr_ok(program, f, proved, &inner, depth))
                    && expr_ok(program, value, proved, &inner, depth)
            }
            ExprKind::MapOf { local, domain, value } => {
                if let Domain::Set(s) = domain.as_ref()
                    && !expr_ok(program, s, proved, state_params, depth)
                {
                    return false;
                }
                let mut inner = state_params.clone();
                inner.remove(local);
                expr_ok(program, value, proved, &inner, depth)
            }
            ExprKind::Enabled(..) => false,
        }
    }
    fn step_ok(
        program: &Program,
        step: &Step,
        proved: &[usize],
        state_params: &FxHashSet<LocalId>,
        depth: usize,
    ) -> bool {
        if depth >= 16 {
            return false;
        }
        match step {
            Step::Random { .. } => false,
            Step::Stop => true,
            Step::Yield(e) => expr_ok(program, e, proved, state_params, depth),
            Step::Let { local, value, then } => {
                if !expr_ok(program, value, proved, state_params, depth) {
                    return false;
                }
                let mut inner = state_params.clone();
                if is_state_param(value, state_params) {
                    inner.insert(*local);
                } else {
                    inner.remove(local);
                }
                step_ok(program, then, proved, &inner, depth)
            }
            Step::OneOf { local, domain, then } => {
                if let Domain::Set(s) = domain
                    && !expr_ok(program, s, proved, state_params, depth)
                {
                    return false;
                }
                let mut inner = state_params.clone();
                inner.remove(local);
                step_ok(program, then, proved, &inner, depth)
            }
            Step::Any(steps) => {
                steps.iter().all(|s| step_ok(program, s, proved, state_params, depth))
            }
            Step::If { cond, then, otherwise } => {
                expr_ok(program, cond, proved, state_params, depth)
                    && step_ok(program, then, proved, state_params, depth)
                    && step_ok(program, otherwise, proved, state_params, depth)
            }
            Step::Match { scrutinee, arms } => {
                expr_ok(program, scrutinee, proved, state_params, depth)
                    && arms.iter().all(|(pat, s)| {
                        let mut bound = Vec::new();
                        pat_locals(pat, &mut bound);
                        let mut inner = state_params.clone();
                        for lid in bound {
                            inner.remove(&lid);
                        }
                        step_ok(program, s, proved, &inner, depth)
                    })
            }
            Step::Bind { local, action, args, then } => {
                if !args.iter().all(|a| expr_ok(program, a, proved, state_params, depth)) {
                    return false;
                }
                let callee = &program.actions[action.index()];
                let mut callee_params = FxHashSet::default();
                for (i, a) in args.iter().enumerate() {
                    if is_state_param(a, state_params) {
                        callee_params.insert(LocalId(i as u32));
                    }
                }
                if !step_ok(program, &callee.body, proved, &callee_params, depth + 1) {
                    return false;
                }
                let mut inner = state_params.clone();
                inner.remove(local);
                step_ok(program, then, proved, &inner, depth)
            }
        }
    }

    let empty = FxHashSet::default();
    let is_state_ty =
        |ty: Ty| matches!(program.tys[ty.index()], Type::Def(tid) if tid == program.state);
    let one_state_param = |locals: &[spock_ir::Local]| {
        let mut s = FxHashSet::default();
        if locals.first().is_some_and(|l| is_state_ty(l.ty)) {
            s.insert(LocalId(0));
        }
        s
    };

    if !step_ok(
        program,
        &program.actions[program.model.init.index()].body,
        proved_total_indices,
        &empty,
        0,
    ) {
        return false;
    }
    let next_act = &program.actions[program.model.next.index()];
    let next_params = one_state_param(&next_act.locals);
    if !step_ok(program, &next_act.body, proved_total_indices, &next_params, 0) {
        return false;
    }
    for &fid in program
        .model
        .invariants
        .iter()
        .chain(program.model.inductive.iter())
        .chain(program.model.constraints.iter())
    {
        let f = &program.fns[fid.index()];
        let params = one_state_param(&f.locals);
        if !expr_ok(program, &f.body, proved_total_indices, &params, 0) {
            return false;
        }
    }
    for &fid in &program.model.step_constraints {
        let f = &program.fns[fid.index()];
        let mut params = FxHashSet::default();
        if f.locals.first().is_some_and(|l| is_state_ty(l.ty)) {
            params.insert(LocalId(0));
        }
        if f.locals.get(1).is_some_and(|l| is_state_ty(l.ty)) {
            params.insert(LocalId(1));
        }
        if !expr_ok(program, &f.body, proved_total_indices, &params, 0) {
            return false;
        }
    }
    for &fid in &program.model.assumptions {
        let f = &program.fns[fid.index()];
        if !expr_ok(program, &f.body, proved_total_indices, &empty, 0) {
            return false;
        }
    }
    for c in &program.consts {
        if let Some(v) = &c.value
            && !expr_ok(program, v, proved_total_indices, &empty, 0)
        {
            return false;
        }
    }
    true
}

/// True for a pure `Int`-literal constant (e.g., range bounds from an unused sibling trait impl
/// in the same file). It can never fail evaluation or violate a range type, and if the active
/// model ever references it, `expr_in_epr` rejects the reference's `Type::Int`.
fn is_pure_int_literal_const(program: &Program, c: &spock_ir::Const) -> bool {
    matches!(program.tys[c.ty.index()], Type::Int)
        && matches!(&c.value, Some(Expr { kind: ExprKind::Int(_), .. }))
}

/// Checks whether the program's types and functions stay inside the EPR fragment.
fn program_in_epr(program: &Program, inductive: &[(&str, FnId, &Expr)]) -> bool {
    // Reject recursive functions.
    if program.fns.iter().any(|f| f.recursive) {
        return false;
    }
    // Check `State` type and all `Const` types.
    let state_ty = match program.tys.iter().position(|t| *t == Type::Def(program.state)) {
        Some(i) => Ty(i as u32),
        None => return false,
    };
    if !ty_in_epr(program, state_ty, false, &mut FxHashSet::default()) {
        return false;
    }
    for c in &program.consts {
        if is_pure_int_literal_const(program, c) {
            continue;
        }
        if !ty_in_epr(program, c.ty, false, &mut FxHashSet::default()) {
            return false;
        }
        if let Some(v) = &c.value
            && (!expr_in_epr(program, v) || expr_has_index(v))
        {
            return false;
        }
    }
    for &aid in &program.model.assumptions {
        let body = &program.fns[aid.index()].body;
        if !expr_in_epr(program, body) || expr_has_index(body) {
            return false;
        }
    }
    for &(_, _, e) in inductive {
        if !expr_in_epr(program, e) {
            return false;
        }
    }
    for &inv in &program.model.invariants {
        if !expr_in_epr(program, &program.fns[inv.index()].body) {
            return false;
        }
    }
    for &sp in &program.model.step_properties {
        if !expr_in_epr(program, &program.fns[sp.index()].body) {
            return false;
        }
    }
    step_in_epr(program, &program.actions[program.model.init.index()].body)
        && step_in_epr(program, &program.actions[program.model.next.index()].body)
}

/// Checks whether `ty` is in EPR. When `forbid_abstract` is true (inside a `Map` codomain),
/// `TypeDefKind::Abstract` is rejected to prevent uninterpreted functions producing abstract
/// elements (guaranteeing a finite Herbrand universe).
fn ty_in_epr(
    program: &Program,
    ty: Ty,
    forbid_abstract: bool,
    visiting: &mut FxHashSet<TypeId>,
) -> bool {
    match &program.tys[ty.index()] {
        Type::Bool => true,
        Type::Int
        | Type::Nat
        | Type::BitVec(_)
        | Type::Float(_)
        | Type::Rational
        | Type::Char
        | Type::String
        | Type::Range { .. }
        | Type::Seq(_) => false,
        Type::Tuple(tys) => tys.iter().all(|&t| ty_in_epr(program, t, forbid_abstract, visiting)),
        Type::Set(et) => key_ty_in_epr(program, *et, visiting),
        Type::Map(kt, vt) => {
            key_ty_in_epr(program, *kt, visiting) && ty_in_epr(program, *vt, true, visiting)
        }
        Type::Def(tid) => {
            if !visiting.insert(*tid) {
                return false; // recursive datatype
            }
            let ok = match &program.types[tid.index()].kind {
                TypeDefKind::Atoms(names) => !names.is_empty(),
                TypeDefKind::Abstract => !forbid_abstract,
                TypeDefKind::Struct(fields) => {
                    fields.iter().all(|f| ty_in_epr(program, f.ty, forbid_abstract, visiting))
                }
                TypeDefKind::Variant(ctors) => {
                    !ctors.is_empty()
                        && ctors.iter().all(|c| {
                            c.fields
                                .iter()
                                .all(|f| ty_in_epr(program, f.ty, forbid_abstract, visiting))
                        })
                }
            };
            visiting.remove(tid);
            ok
        }
    }
}

/// A type usable as a `Set` element or `Map` key (enumerable over ground domain slots).
fn key_ty_in_epr(program: &Program, ty: Ty, visiting: &mut FxHashSet<TypeId>) -> bool {
    match &program.tys[ty.index()] {
        Type::Bool => true,
        Type::Int
        | Type::Nat
        | Type::BitVec(_)
        | Type::Float(_)
        | Type::Rational
        | Type::Char
        | Type::String
        | Type::Range { .. }
        | Type::Seq(_)
        | Type::Set(_)
        | Type::Map(_, _) => false,
        Type::Tuple(tys) => tys.iter().all(|&t| key_ty_in_epr(program, t, visiting)),
        Type::Def(tid) => {
            if !visiting.insert(*tid) {
                return false;
            }
            let ok = match &program.types[tid.index()].kind {
                TypeDefKind::Atoms(names) => !names.is_empty(),
                TypeDefKind::Abstract => true,
                TypeDefKind::Struct(fields) => {
                    fields.iter().all(|f| key_ty_in_epr(program, f.ty, visiting))
                }
                TypeDefKind::Variant(ctors) => {
                    !ctors.is_empty()
                        && ctors.iter().all(|c| {
                            c.fields.iter().all(|f| key_ty_in_epr(program, f.ty, visiting))
                        })
                }
            };
            visiting.remove(tid);
            ok
        }
    }
}

fn step_in_epr(program: &Program, step: &Step) -> bool {
    match step {
        Step::Random { .. } => false,
        Step::Stop => true,
        Step::Yield(e) => expr_in_epr(program, e),
        Step::Let { value, then, .. } => expr_in_epr(program, value) && step_in_epr(program, then),
        Step::OneOf { domain, then, .. } => {
            domain_in_epr(program, domain) && step_in_epr(program, then)
        }
        Step::Any(steps) => steps.iter().all(|s| step_in_epr(program, s)),
        Step::If { cond, then, otherwise } => {
            expr_in_epr(program, cond)
                && step_in_epr(program, then)
                && step_in_epr(program, otherwise)
        }
        Step::Match { scrutinee, arms } => {
            expr_in_epr(program, scrutinee)
                && arms.iter().all(|(p, s)| pattern_in_epr(p) && step_in_epr(program, s))
        }
        Step::Bind { action, args, then, .. } => {
            args.iter().all(|a| expr_in_epr(program, a))
                && step_in_epr(program, &program.actions[action.index()].body)
                && step_in_epr(program, then)
        }
    }
}

fn domain_in_epr(program: &Program, dom: &Domain) -> bool {
    match dom {
        Domain::Type(ty) => ty_in_epr(program, *ty, false, &mut FxHashSet::default()),
        Domain::Set(e) => expr_in_epr(program, e),
    }
}

fn pattern_in_epr(p: &Pattern) -> bool {
    match p {
        Pattern::Wild | Pattern::Bind(_) | Pattern::Bool(_) | Pattern::Atom(_, _) => true,
        Pattern::Int(_)
        | Pattern::BitVec(_)
        | Pattern::Float(_)
        | Pattern::Rational(_)
        | Pattern::Char(_)
        | Pattern::Str(_) => false,
        Pattern::Ctor(_, _, pats)
        | Pattern::Struct(_, pats)
        | Pattern::Tuple(pats)
        | Pattern::Or(pats) => pats.iter().all(pattern_in_epr),
    }
}

fn expr_in_epr(program: &Program, e: &Expr) -> bool {
    if !ty_in_epr(program, e.ty, false, &mut FxHashSet::default()) {
        return false;
    }
    match &e.kind {
        ExprKind::Bool(_) | ExprKind::Atom(_, _) | ExprKind::Const(_) | ExprKind::Local(_) => true,
        ExprKind::Int(_)
        | ExprKind::BitVec(_)
        | ExprKind::Float(_)
        | ExprKind::Rational(_)
        | ExprKind::Char(_)
        | ExprKind::Str(_)
        | ExprKind::Seq(_)
        | ExprKind::Choose { .. }
        | ExprKind::Enabled(_, _) => false,
        ExprKind::Field(base, _) | ExprKind::Component(base, _) => expr_in_epr(program, base),
        ExprKind::Index(m, k) => expr_in_epr(program, m) && expr_in_epr(program, k),
        ExprKind::Unary(UnOp::Not, x) => expr_in_epr(program, x),
        ExprKind::Unary(UnOp::Neg, _) => false,
        ExprKind::Binary(op, a, b) => {
            matches!(
                op,
                BinOp::And
                    | BinOp::Or
                    | BinOp::Implies
                    | BinOp::Eq
                    | BinOp::Ne
                    | BinOp::Union
                    | BinOp::Intersect
                    | BinOp::Diff
                    | BinOp::In
                    | BinOp::Subset
            ) && expr_in_epr(program, a)
                && expr_in_epr(program, b)
        }
        ExprKind::Builtin(b, args) => {
            matches!(b, Builtin::Keys | Builtin::HasKey | Builtin::Remove)
                && args.iter().all(|a| expr_in_epr(program, a))
        }
        ExprKind::Call(fid, args) => {
            !program.fns[fid.index()].recursive
                && args.iter().all(|a| expr_in_epr(program, a))
                && expr_in_epr(program, &program.fns[fid.index()].body)
        }
        ExprKind::If { cond, then, otherwise } => {
            expr_in_epr(program, cond)
                && expr_in_epr(program, then)
                && expr_in_epr(program, otherwise)
        }
        ExprKind::Match { scrutinee, arms } => {
            expr_in_epr(program, scrutinee)
                && arms.iter().all(|(p, b)| pattern_in_epr(p) && expr_in_epr(program, b))
        }
        ExprKind::Let { value, body, .. } => {
            expr_in_epr(program, value) && expr_in_epr(program, body)
        }
        ExprKind::Struct(_, fields)
        | ExprKind::Ctor(_, _, fields)
        | ExprKind::Tuple(fields)
        | ExprKind::Set(fields) => fields.iter().all(|f| expr_in_epr(program, f)),
        ExprKind::Map(pairs) => {
            pairs.iter().all(|(k, v)| expr_in_epr(program, k) && expr_in_epr(program, v))
        }
        ExprKind::Update { base, updates } => {
            expr_in_epr(program, base)
                && updates.iter().all(|(path, v)| {
                    path.iter().all(|ps| match ps {
                        PathStep::Field(_) | PathStep::Component(_) => true,
                        PathStep::Index(k) => expr_in_epr(program, k),
                    }) && expr_in_epr(program, v)
                })
        }
        ExprKind::Quant { binders, body, .. } => {
            binders.iter().all(|(_, d)| domain_in_epr(program, d)) && expr_in_epr(program, body)
        }
        ExprKind::SetOf { binders, filter, value } => {
            binders.iter().all(|(_, d)| domain_in_epr(program, d))
                && filter.as_ref().is_none_or(|f| expr_in_epr(program, f))
                && expr_in_epr(program, value)
        }
        ExprKind::MapOf { domain, value, .. } => {
            domain_in_epr(program, domain) && expr_in_epr(program, value)
        }
    }
}

/// One symbolic branch of an expanded action (`init` or `next`).
#[derive(Clone)]
struct ActionBranch {
    /// Sequence of binding/guard/sub-action steps executed in order on this branch.
    ops: Vec<BranchOp>,
    /// Final yielded state expression (evaluated in the innermost active frame).
    yield_expr: Expr,
}

#[derive(Clone)]
enum BranchOp {
    /// Bind a fresh symbolic parameter from `domain` (e.g. `any rm: RM`).
    Param(LocalId, Ty, Domain),
    /// Bind a local to an expression.
    Let(LocalId, Expr),
    /// Assert a guard expression (true if `positive`, false otherwise).
    Guard(Expr, bool),
    /// Assert pattern match on `scrutinee` and bind pattern locals.
    MatchArm(Expr, Pattern, Vec<Pattern>),
    /// Enter a tail-called sub-action with arguments evaluated in the current frame.
    EnterAction(Vec<Expr>),
}

/// Expands an action (following `Step::Any`, `Step::If`, `Step::Match`, and tail `Step::Bind`)
/// into flat symbolic branches. Returns `None` if expansion exceeds a safe branch cap.
fn expand_action(
    program: &Program,
    action: ActionId,
    _has_self: bool,
) -> Option<Vec<ActionBranch>> {
    let act = &program.actions[action.index()];
    let mut out = Vec::new();
    expand_step(program, action, &act.body, Vec::new(), &mut out)?;
    Some(out)
}

fn expand_step(
    program: &Program,
    action: ActionId,
    step: &Step,
    mut ops: Vec<BranchOp>,
    out: &mut Vec<ActionBranch>,
) -> Option<()> {
    if out.len() > 64 {
        return None;
    }
    match step {
        Step::Random { .. } => None,
        Step::Stop => Some(()),
        Step::Yield(e) => {
            out.push(ActionBranch { ops, yield_expr: e.clone() });
            Some(())
        }
        Step::Let { local, value, then } => {
            ops.push(BranchOp::Let(*local, value.clone()));
            expand_step(program, action, then, ops, out)
        }
        Step::OneOf { local, domain, then } => {
            let ty = program.actions[action.index()].locals[local.index()].ty;
            ops.push(BranchOp::Param(*local, ty, domain.clone()));
            expand_step(program, action, then, ops, out)
        }
        Step::Any(steps) => {
            for s in steps {
                expand_step(program, action, s, ops.clone(), out)?;
            }
            Some(())
        }
        Step::If { cond, then, otherwise } => {
            let mut t_ops = ops.clone();
            t_ops.push(BranchOp::Guard(cond.clone(), true));
            expand_step(program, action, then, t_ops, out)?;
            ops.push(BranchOp::Guard(cond.clone(), false));
            expand_step(program, action, otherwise, ops, out)
        }
        Step::Match { scrutinee, arms } => {
            let mut prev = Vec::new();
            for (pat, body) in arms {
                let mut a_ops = ops.clone();
                a_ops.push(BranchOp::MatchArm(scrutinee.clone(), pat.clone(), prev.clone()));
                expand_step(program, action, body, a_ops, out)?;
                prev.push(pat.clone());
            }
            Some(())
        }
        Step::Bind { local, action: sub_act, args, then } => {
            // Inline tail sub-action binds (`then` yields `local`), switching frames via
            // `BranchOp::EnterAction` so parameterised calls like `self.rm_prepare(rm)` work.
            if matches!(then.as_ref(), Step::Yield(e) if matches!(e.kind, ExprKind::Local(l) if l == *local))
            {
                ops.push(BranchOp::EnterAction(args.clone()));
                let sub = &program.actions[sub_act.index()];
                expand_step(program, *sub_act, &sub.body, ops, out)
            } else {
                None
            }
        }
    }
}

/// Adds ground occurrences of each `Abstract` sort inside `ty` to `bounds`.
fn add_ty_bounds(program: &Program, ty: Ty, bounds: &mut FxHashMap<TypeId, usize>) -> bool {
    match &program.tys[ty.index()] {
        Type::Bool | Type::Set(_) | Type::Map(_, _) => true,
        Type::Tuple(tys) => tys.iter().all(|&t| add_ty_bounds(program, t, bounds)),
        Type::Def(tid) => match &program.types[tid.index()].kind {
            TypeDefKind::Abstract => {
                let entry = bounds.entry(*tid).or_insert(0);
                *entry += 1;
                *entry <= MAX_ABSTRACT_BOUND
            }
            TypeDefKind::Atoms(_) => true,
            TypeDefKind::Struct(fields) => {
                fields.iter().all(|f| add_ty_bounds(program, f.ty, bounds))
            }
            TypeDefKind::Variant(ctors) => {
                // Worst-case across variants (max occurrences per sort).
                let mut worst: FxHashMap<TypeId, usize> = FxHashMap::default();
                for c in ctors {
                    let mut local = FxHashMap::default();
                    for f in &c.fields {
                        if !add_ty_bounds(program, f.ty, &mut local) {
                            return false;
                        }
                    }
                    for (k, v) in local {
                        let e = worst.entry(k).or_insert(0);
                        *e = (*e).max(v);
                    }
                }
                for (k, v) in worst {
                    let entry = bounds.entry(k).or_insert(0);
                    *entry += v;
                    if *entry > MAX_ABSTRACT_BOUND {
                        return false;
                    }
                }
                true
            }
        },
        _ => false,
    }
}

fn count_consts_bounds(program: &Program, bounds: &mut FxHashMap<TypeId, usize>) -> bool {
    for c in &program.consts {
        if is_pure_int_literal_const(program, c) {
            continue;
        }
        match &c.value {
            None => {
                if !add_ty_bounds(program, c.ty, bounds) {
                    return false;
                }
            }
            Some(v) => {
                if !count_stored_value_bounds(program, v, false, bounds) {
                    return false;
                }
            }
        }
    }
    true
}

/// True if `ty` is or contains a `Set` or `Map` whose element/key type contains `Abstract`.
/// Comparing two values of such a type (`==`, `!=`, `<=`) introduces a quantifier over the
/// abstract sort, and binding/storing such a value in a `let`, `call` arg, `const`, or `State`
/// field allows arbitrary later inspection under universal quantifiers.
fn ty_has_extensional_abstract(program: &Program, ty: Ty) -> bool {
    match &program.tys[ty.index()] {
        Type::Bool => false,
        Type::Set(et) => ty_contains_abstract(program, *et),
        Type::Map(kt, vt) => {
            ty_contains_abstract(program, *kt) || ty_has_extensional_abstract(program, *vt)
        }
        Type::Tuple(tys) => tys.iter().any(|&t| ty_has_extensional_abstract(program, t)),
        Type::Def(tid) => match &program.types[tid.index()].kind {
            TypeDefKind::Atoms(_) | TypeDefKind::Abstract => false,
            TypeDefKind::Struct(fields) => {
                fields.iter().any(|f| ty_has_extensional_abstract(program, f.ty))
            }
            TypeDefKind::Variant(ctors) => ctors
                .iter()
                .any(|c| c.fields.iter().any(|f| ty_has_extensional_abstract(program, f.ty))),
        },
        _ => true,
    }
}

/// Analyzes an expression whose value is bound (`let`, `call` arg, `const`, `match` scrutinee,
/// action yield, or collection element) and may later be inspected under a universal quantifier.
fn count_stored_value_bounds(
    program: &Program,
    e: &Expr,
    under_univ: bool,
    bounds: &mut FxHashMap<TypeId, usize>,
) -> bool {
    let next_univ = under_univ || ty_has_extensional_abstract(program, e.ty);
    count_expr_bounds_both(program, e, next_univ, bounds)
}

fn count_state_bounds(program: &Program, bounds: &mut FxHashMap<TypeId, usize>) -> bool {
    // A program whose state type isn't interned has no states to bound.
    let Some(state_ty) = program.tys.iter().position(|t| *t == Type::Def(program.state)) else {
        return false;
    };
    add_ty_bounds(program, Ty(state_ty as u32), bounds)
}

fn count_branch_bounds(
    program: &Program,
    b: &ActionBranch,
    bounds: &mut FxHashMap<TypeId, usize>,
) -> bool {
    for op in &b.ops {
        match op {
            BranchOp::Param(_, ty, dom) => {
                if !add_ty_bounds(program, *ty, bounds) {
                    return false;
                }
                if let Domain::Set(e) = dom
                    && !count_expr_bounds(program, e, true, false, bounds)
                {
                    return false;
                }
            }
            BranchOp::Let(_, e) => {
                if !count_stored_value_bounds(program, e, false, bounds) {
                    return false;
                }
            }
            BranchOp::Guard(e, pos) => {
                if !count_expr_bounds(program, e, *pos, false, bounds) {
                    return false;
                }
            }
            BranchOp::MatchArm(e, _, _) => {
                if !count_stored_value_bounds(program, e, false, bounds) {
                    return false;
                }
            }
            BranchOp::EnterAction(args) => {
                for a in args {
                    if !count_stored_value_bounds(program, a, false, bounds) {
                        return false;
                    }
                }
            }
        }
    }
    count_stored_value_bounds(program, &b.yield_expr, false, bounds)
}

/// Adds existential witness bounds for a disequality `a != b` on extensional types (`Set`/`Map`
/// or structs/tuples/variants containing them).
fn add_extensional_witness_bounds(
    program: &Program,
    ty: Ty,
    under_univ: bool,
    bounds: &mut FxHashMap<TypeId, usize>,
) -> bool {
    match &program.tys[ty.index()] {
        Type::Bool => true,
        Type::Set(et) => {
            if ty_contains_abstract(program, *et) {
                if under_univ {
                    return false;
                }
                add_ty_bounds(program, *et, bounds)
            } else {
                true
            }
        }
        Type::Map(kt, vt) => {
            let k_ok = if ty_contains_abstract(program, *kt) {
                if under_univ {
                    return false;
                }
                add_ty_bounds(program, *kt, bounds)
            } else {
                true
            };
            k_ok && add_extensional_witness_bounds(program, *vt, under_univ, bounds)
        }
        Type::Tuple(tys) => {
            tys.iter().all(|&t| add_extensional_witness_bounds(program, t, under_univ, bounds))
        }
        Type::Def(tid) => match &program.types[tid.index()].kind {
            TypeDefKind::Atoms(_) | TypeDefKind::Abstract => true,
            TypeDefKind::Struct(fields) => fields
                .iter()
                .all(|f| add_extensional_witness_bounds(program, f.ty, under_univ, bounds)),
            TypeDefKind::Variant(ctors) => ctors.iter().all(|c| {
                c.fields
                    .iter()
                    .all(|f| add_extensional_witness_bounds(program, f.ty, under_univ, bounds))
            }),
        },
        _ => false,
    }
}

/// Counts existential quantifiers over `Abstract` sorts in `e` under polarity `pos` (`true` =
/// asserted hypothesis, `false` = negated goal). Returns `false` if any existential over an
/// `Abstract` sort appears under a universal quantifier (`∀∃` alternation -> out of EPR!).
fn count_expr_bounds(
    program: &Program,
    e: &Expr,
    pos: bool,
    under_univ: bool,
    bounds: &mut FxHashMap<TypeId, usize>,
) -> bool {
    match &e.kind {
        ExprKind::Bool(_) | ExprKind::Atom(_, _) | ExprKind::Const(_) | ExprKind::Local(_) => true,
        ExprKind::Unary(UnOp::Not, x) => count_expr_bounds(program, x, !pos, under_univ, bounds),
        ExprKind::Binary(BinOp::And, a, b) | ExprKind::Binary(BinOp::Or, a, b) => {
            count_expr_bounds(program, a, pos, under_univ, bounds)
                && count_expr_bounds(program, b, pos, under_univ, bounds)
        }
        ExprKind::Binary(BinOp::Implies, a, b) => {
            count_expr_bounds(program, a, !pos, under_univ, bounds)
                && count_expr_bounds(program, b, pos, under_univ, bounds)
        }
        ExprKind::Binary(op @ (BinOp::Eq | BinOp::Ne), a, b) => {
            // `a == b` in negative polarity or `a != b` in positive polarity on Set/Map is an
            // existential witness `∃k: K. a[k] != b[k]`. Conversely, `a == b` in positive
            // polarity or `a != b` in negative polarity on Set/Map is a universal quantifier
            // `∀k: K. a[k] == b[k]`, so inner operands are evaluated under `under_univ = true`.
            let is_diseq = (*op == BinOp::Ne) == pos;
            if is_diseq && !add_extensional_witness_bounds(program, a.ty, under_univ, bounds) {
                return false;
            }
            let next_univ = under_univ || (!is_diseq && ty_has_extensional_abstract(program, a.ty));
            count_expr_bounds_both(program, a, next_univ, bounds)
                && count_expr_bounds_both(program, b, next_univ, bounds)
        }
        ExprKind::Binary(BinOp::Subset, a, b) => {
            // `a <= b` is `∀x. x in a ==> x in b` (antitone in `a`, monotone in `b`).
            if !pos && !add_extensional_witness_bounds(program, a.ty, under_univ, bounds) {
                return false;
            }
            let next_univ = under_univ || (pos && ty_contains_abstract(program, a.ty));
            count_expr_bounds(program, a, !pos, next_univ, bounds)
                && count_expr_bounds(program, b, pos, next_univ, bounds)
        }
        ExprKind::Binary(BinOp::Union | BinOp::Intersect, a, b) => {
            count_expr_bounds(program, a, pos, under_univ, bounds)
                && count_expr_bounds(program, b, pos, under_univ, bounds)
        }
        ExprKind::Binary(BinOp::Diff, a, b) => {
            count_expr_bounds(program, a, pos, under_univ, bounds)
                && count_expr_bounds(program, b, !pos, under_univ, bounds)
        }
        ExprKind::Binary(BinOp::In, x, s) => {
            count_expr_bounds_both(program, x, under_univ, bounds)
                && count_expr_bounds(program, s, pos, under_univ, bounds)
        }
        ExprKind::Binary(_, a, b) => {
            count_expr_bounds_both(program, a, under_univ, bounds)
                && count_expr_bounds_both(program, b, under_univ, bounds)
        }
        ExprKind::Quant { exists, binders, body } => {
            // Effective quantifier under polarity: `pos == *exists` is existential, else universal.
            let is_existential = pos == *exists;
            let mut next_under_univ = under_univ;
            for (_, dom) in binders {
                let binder_ty = match dom {
                    Domain::Type(ty) => *ty,
                    Domain::Set(se) => match program.tys[se.ty.index()] {
                        Type::Set(et) => et,
                        _ => return false,
                    },
                };
                if !is_existential && ty_contains_abstract(program, binder_ty) {
                    next_under_univ = true;
                }
                if let Domain::Set(se) = dom
                    && !count_expr_bounds_both(program, se, next_under_univ, bounds)
                {
                    return false;
                }
                if is_existential && ty_contains_abstract(program, binder_ty) {
                    if next_under_univ {
                        return false; // ∀∃ over Abstract -> out of EPR!
                    }
                    if !add_ty_bounds(program, binder_ty, bounds) {
                        return false;
                    }
                }
            }
            count_expr_bounds(program, body, pos, next_under_univ, bounds)
        }
        ExprKind::If { cond, then, otherwise } => {
            count_expr_bounds_both(program, cond, under_univ, bounds)
                && count_expr_bounds(program, then, pos, under_univ, bounds)
                && count_expr_bounds(program, otherwise, pos, under_univ, bounds)
        }
        ExprKind::Match { scrutinee, arms } => {
            count_stored_value_bounds(program, scrutinee, under_univ, bounds)
                && arms.iter().all(|(_, b)| count_expr_bounds(program, b, pos, under_univ, bounds))
        }
        ExprKind::Let { value, body, .. } => {
            count_stored_value_bounds(program, value, under_univ, bounds)
                && count_expr_bounds(program, body, pos, under_univ, bounds)
        }
        ExprKind::Call(fid, args) => {
            args.iter().all(|a| count_stored_value_bounds(program, a, under_univ, bounds))
                && count_expr_bounds(
                    program,
                    &program.fns[fid.index()].body,
                    pos,
                    under_univ,
                    bounds,
                )
        }
        ExprKind::Field(b, _) | ExprKind::Component(b, _) => {
            count_expr_bounds_both(program, b, under_univ, bounds)
        }
        ExprKind::Index(m, k) => {
            count_expr_bounds_both(program, m, under_univ, bounds)
                && count_expr_bounds_both(program, k, under_univ, bounds)
        }
        ExprKind::Builtin(_, args)
        | ExprKind::Struct(_, args)
        | ExprKind::Ctor(_, _, args)
        | ExprKind::Tuple(args)
        | ExprKind::Set(args) => {
            args.iter().all(|a| count_stored_value_bounds(program, a, under_univ, bounds))
        }
        ExprKind::Map(pairs) => pairs.iter().all(|(k, v)| {
            count_stored_value_bounds(program, k, under_univ, bounds)
                && count_stored_value_bounds(program, v, under_univ, bounds)
        }),
        ExprKind::Update { base, updates } => {
            count_expr_bounds_both(program, base, under_univ, bounds)
                && updates.iter().all(|(path, v)| {
                    path.iter().all(|ps| match ps {
                        PathStep::Field(_) | PathStep::Component(_) => true,
                        PathStep::Index(k) => {
                            count_expr_bounds_both(program, k, under_univ, bounds)
                        }
                    }) && count_stored_value_bounds(program, v, under_univ, bounds)
                })
        }
        ExprKind::SetOf { binders, filter, value } => {
            // Identity filter comprehension `{ x for x: T if filter }` has `y in S <=> filter[x:=y]`
            // (zero extra quantifier, monotone in `filter`). General comprehensions introduce an
            // existential over EVERY binder (both `Domain::Type` and `Domain::Set`) in `pos`
            // (and a universal quantifier in `!pos`).
            let is_identity = matches!(
                (binders.as_slice(), &value.kind),
                ([(lid, Domain::Type(_))], ExprKind::Local(v)) if lid == v
            );
            let mut next_univ = under_univ;
            if !is_identity {
                for (_, d) in binders {
                    let binder_ty = match d {
                        Domain::Type(ty) => *ty,
                        Domain::Set(se) => match program.tys[se.ty.index()] {
                            Type::Set(et) => et,
                            _ => return false,
                        },
                    };
                    if !pos && ty_contains_abstract(program, binder_ty) {
                        next_univ = true;
                    }
                    if let Domain::Set(se) = d
                        && !count_expr_bounds_both(program, se, next_univ, bounds)
                    {
                        return false;
                    }
                    if pos && ty_contains_abstract(program, binder_ty) {
                        if next_univ {
                            return false;
                        }
                        if !add_ty_bounds(program, binder_ty, bounds) {
                            return false;
                        }
                    }
                }
            }
            filter.as_ref().is_none_or(|f| count_expr_bounds(program, f, pos, next_univ, bounds))
                && count_stored_value_bounds(program, value, next_univ, bounds)
        }
        ExprKind::MapOf { domain, value, .. } => {
            let next_univ = under_univ || domain_has_abstract(program, domain);
            if let Domain::Set(se) = domain.as_ref()
                && !count_expr_bounds_both(program, se, next_univ, bounds)
            {
                return false;
            }
            count_stored_value_bounds(program, value, next_univ, bounds)
        }
        _ => false,
    }
}

fn count_expr_bounds_both(
    program: &Program,
    e: &Expr,
    under_univ: bool,
    bounds: &mut FxHashMap<TypeId, usize>,
) -> bool {
    count_expr_bounds(program, e, true, under_univ, bounds)
        && count_expr_bounds(program, e, false, under_univ, bounds)
}

fn domain_has_abstract(program: &Program, dom: &Domain) -> bool {
    match dom {
        Domain::Type(ty) => ty_contains_abstract(program, *ty),
        Domain::Set(e) => match program.tys[e.ty.index()] {
            Type::Set(et) => ty_contains_abstract(program, et),
            _ => false,
        },
    }
}

fn ty_contains_abstract(program: &Program, ty: Ty) -> bool {
    match &program.tys[ty.index()] {
        Type::Bool
        | Type::Int
        | Type::Nat
        | Type::BitVec(_)
        | Type::Float(_)
        | Type::Rational
        | Type::Char
        | Type::String
        | Type::Range { .. }
        | Type::Seq(_) => false,
        Type::Tuple(tys) => tys.iter().any(|&t| ty_contains_abstract(program, t)),
        Type::Set(et) => ty_contains_abstract(program, *et),
        Type::Map(kt, vt) => {
            ty_contains_abstract(program, *kt) || ty_contains_abstract(program, *vt)
        }
        Type::Def(tid) => match &program.types[tid.index()].kind {
            TypeDefKind::Abstract => true,
            TypeDefKind::Atoms(_) => false,
            TypeDefKind::Struct(fields) => {
                fields.iter().any(|f| ty_contains_abstract(program, f.ty))
            }
            TypeDefKind::Variant(ctors) => {
                ctors.iter().any(|c| c.fields.iter().any(|f| ty_contains_abstract(program, f.ty)))
            }
        },
    }
}

/// Symbolic value inside a CNF problem.
#[derive(Clone)]
enum Val {
    Bool(Lit),
    /// One-hot over `0..dom_size[tid]`.
    Atom(TypeId, Vec<Lit>),
    Struct(TypeId, Vec<Val>),
    Tuple(Vec<Val>),
    Variant {
        ty: TypeId,
        tags: Vec<Lit>,
        payloads: Vec<Vec<Val>>,
    },
    /// Membership literal per enumerated ground key of `elem_ty`.
    Set {
        elem_ty: Ty,
        bits: Vec<Lit>,
    },
    /// `(present, value)` per enumerated ground key of `key_ty`.
    Map {
        key_ty: Ty,
        val_ty: Ty,
        entries: Vec<(Lit, Val)>,
    },
}

/// One enumerated concrete key value together with its domain-activity guard.
#[derive(Clone)]
struct GroundKey {
    val: Val,
    active: Lit,
}

/// Per-VC CNF encoder over concrete finite / Herbrand domains.
struct EprCtx<'a> {
    p: &'a Program,
    cnf: Cnf,
    lit_true: Lit,
    lit_false: Lit,
    /// For each `Abstract` or `Atoms` type, its domain size and `active[i]` flags.
    domains: FxHashMap<TypeId, Vec<Lit>>,
    /// Cached ground key enumerations per key `Ty`.
    keys_cache: FxHashMap<Ty, Vec<GroundKey>>,
    /// Evaluated / symbolic constants.
    consts: FxHashMap<ConstId, Val>,
}

impl<'a> EprCtx<'a> {
    fn new(p: &'a Program, bounds: &FxHashMap<TypeId, usize>) -> Option<Self> {
        let mut cnf = Cnf::new();
        let lit_true = Lit::pos(cnf.fresh());
        cnf.add_clause(vec![lit_true]);
        let lit_false = lit_true.not();

        let mut domains = FxHashMap::default();
        for (i, td) in p.types.iter().enumerate() {
            let tid = TypeId(i as u32);
            match &td.kind {
                TypeDefKind::Atoms(names) => {
                    domains.insert(tid, vec![lit_true; names.len()]);
                }
                TypeDefKind::Abstract => {
                    let n = bounds.get(&tid).copied().unwrap_or(1).max(1);
                    if n > MAX_ABSTRACT_BOUND {
                        return None;
                    }
                    let mut act = Vec::with_capacity(n);
                    act.push(lit_true); // non-empty domain
                    for k in 1..n {
                        let a = Lit::pos(cnf.fresh());
                        // Monotonic: `active[k] => active[k - 1]`.
                        cnf.add_clause(vec![a.not(), act[k - 1]]);
                        act.push(a);
                    }
                    domains.insert(tid, act);
                }
                _ => {}
            }
        }

        let mut ctx = EprCtx {
            p,
            cnf,
            lit_true,
            lit_false,
            domains,
            keys_cache: FxHashMap::default(),
            consts: FxHashMap::default(),
        };

        // Initialize constants in declaration order.
        for (i, c) in p.consts.iter().enumerate() {
            if is_pure_int_literal_const(p, c) {
                continue;
            }
            let cid = ConstId(i as u32);
            let val = match &c.value {
                Some(expr) => ctx.eval(expr, &FxHashMap::default())?,
                None => ctx.fresh_val(c.ty)?,
            };
            ctx.consts.insert(cid, val);
        }

        Some(ctx)
    }

    fn assert_true(&mut self, l: Lit) {
        self.cnf.add_clause(vec![l]);
    }

    fn assert_false(&mut self, l: Lit) {
        self.cnf.add_clause(vec![l.not()]);
    }

    fn and_all(&mut self, lits: &[Lit]) -> Lit {
        let mut acc = self.lit_true;
        for &l in lits {
            if l == self.lit_false {
                return self.lit_false;
            }
            if l == self.lit_true {
                continue;
            }
            acc = if acc == self.lit_true { l } else { self.cnf.and(acc, l) };
        }
        acc
    }

    fn or_all(&mut self, lits: &[Lit]) -> Lit {
        let mut acc = self.lit_false;
        for &l in lits {
            if l == self.lit_true {
                return self.lit_true;
            }
            if l == self.lit_false {
                continue;
            }
            acc = if acc == self.lit_false { l } else { self.cnf.or(acc, l) };
        }
        acc
    }

    fn implies(&mut self, a: Lit, b: Lit) -> Lit {
        if a == self.lit_false || b == self.lit_true {
            return self.lit_true;
        }
        if a == self.lit_true {
            return b;
        }
        if b == self.lit_false {
            return a.not();
        }
        self.cnf.or(a.not(), b)
    }

    fn exactly_one(&mut self, lits: &[Lit]) {
        self.cnf.add_clause(lits.to_vec());
        for i in 0..lits.len() {
            for j in (i + 1)..lits.len() {
                self.cnf.add_clause(vec![lits[i].not(), lits[j].not()]);
            }
        }
    }

    /// Enumerates all concrete ground keys of `ty` (up to [`MAX_KEYS`]).
    fn ground_keys(&mut self, ty: Ty) -> Option<Vec<GroundKey>> {
        if let Some(cached) = self.keys_cache.get(&ty) {
            return Some(cached.clone());
        }
        let keys = match &self.p.tys[ty.index()] {
            Type::Bool => vec![
                GroundKey { val: Val::Bool(self.lit_false), active: self.lit_true },
                GroundKey { val: Val::Bool(self.lit_true), active: self.lit_true },
            ],
            Type::Tuple(tys) => {
                let parts: Vec<Vec<GroundKey>> =
                    tys.iter().map(|&t| self.ground_keys(t)).collect::<Option<_>>()?;
                let mut acc = vec![(Vec::new(), self.lit_true)];
                for part in parts {
                    if acc.len().saturating_mul(part.len()) > MAX_KEYS {
                        return None;
                    }
                    let mut next = Vec::with_capacity(acc.len() * part.len());
                    for (vs, a1) in &acc {
                        for gk in &part {
                            let mut v2 = vs.clone();
                            v2.push(gk.val.clone());
                            let a = self.and_all(&[*a1, gk.active]);
                            next.push((v2, a));
                        }
                    }
                    acc = next;
                }
                acc.into_iter()
                    .map(|(vs, active)| GroundKey { val: Val::Tuple(vs), active })
                    .collect()
            }
            Type::Def(tid) => match &self.p.types[tid.index()].kind {
                TypeDefKind::Atoms(_) | TypeDefKind::Abstract => {
                    let act = self.domains[tid].clone();
                    let n = act.len();
                    (0..n)
                        .map(|idx| {
                            let mut bits = vec![self.lit_false; n];
                            bits[idx] = self.lit_true;
                            GroundKey { val: Val::Atom(*tid, bits), active: act[idx] }
                        })
                        .collect()
                }
                TypeDefKind::Struct(fields) => {
                    let parts: Vec<Vec<GroundKey>> =
                        fields.iter().map(|f| self.ground_keys(f.ty)).collect::<Option<_>>()?;
                    let mut acc = vec![(Vec::new(), self.lit_true)];
                    for part in parts {
                        if acc.len().saturating_mul(part.len()) > MAX_KEYS {
                            return None;
                        }
                        let mut next = Vec::with_capacity(acc.len() * part.len());
                        for (vs, a1) in &acc {
                            for gk in &part {
                                let mut v2 = vs.clone();
                                v2.push(gk.val.clone());
                                let a = self.and_all(&[*a1, gk.active]);
                                next.push((v2, a));
                            }
                        }
                        acc = next;
                    }
                    acc.into_iter()
                        .map(|(vs, active)| GroundKey { val: Val::Struct(*tid, vs), active })
                        .collect()
                }
                TypeDefKind::Variant(ctors) => {
                    let mut res = Vec::new();
                    let num_ctors = ctors.len();
                    // Build one dummy default payload per ctor for inactive payload slots.
                    let mut default_payloads = Vec::with_capacity(num_ctors);
                    for c in ctors {
                        let mut defs = Vec::with_capacity(c.fields.len());
                        for f in &c.fields {
                            let ks = self.ground_keys(f.ty)?;
                            defs.push(ks.first()?.val.clone());
                        }
                        default_payloads.push(defs);
                    }
                    for (ci, c) in ctors.iter().enumerate() {
                        let parts: Vec<Vec<GroundKey>> = c
                            .fields
                            .iter()
                            .map(|f| self.ground_keys(f.ty))
                            .collect::<Option<_>>()?;
                        let mut acc = vec![(Vec::new(), self.lit_true)];
                        for part in parts {
                            if acc.len().saturating_mul(part.len()) > MAX_KEYS {
                                return None;
                            }
                            let mut next = Vec::with_capacity(acc.len() * part.len());
                            for (vs, a1) in &acc {
                                for gk in &part {
                                    let mut v2 = vs.clone();
                                    v2.push(gk.val.clone());
                                    let a = self.and_all(&[*a1, gk.active]);
                                    next.push((v2, a));
                                }
                            }
                            acc = next;
                        }
                        for (vs, active) in acc {
                            if res.len() >= MAX_KEYS {
                                return None;
                            }
                            let mut tags = vec![self.lit_false; num_ctors];
                            tags[ci] = self.lit_true;
                            let mut payloads = default_payloads.clone();
                            payloads[ci] = vs;
                            res.push(GroundKey {
                                val: Val::Variant { ty: *tid, tags, payloads },
                                active,
                            });
                        }
                    }
                    res
                }
            },
            _ => return None,
        };
        if keys.len() > MAX_KEYS {
            return None;
        }
        self.keys_cache.insert(ty, keys.clone());
        Some(keys)
    }

    /// Allocates an unconstrained symbolic value of type `ty` (satisfying domain invariants).
    fn fresh_val(&mut self, ty: Ty) -> Option<Val> {
        match &self.p.tys[ty.index()] {
            Type::Bool => Some(Val::Bool(Lit::pos(self.cnf.fresh()))),
            Type::Tuple(tys) => {
                let vs: Vec<Val> = tys.iter().map(|&t| self.fresh_val(t)).collect::<Option<_>>()?;
                Some(Val::Tuple(vs))
            }
            Type::Set(et) => {
                let keys = self.ground_keys(*et)?;
                let bits = keys
                    .iter()
                    .map(|gk| {
                        let b = Lit::pos(self.cnf.fresh());
                        // Inactive elements are never members (`b => active`).
                        if gk.active != self.lit_true {
                            self.cnf.add_clause(vec![b.not(), gk.active]);
                        }
                        b
                    })
                    .collect();
                Some(Val::Set { elem_ty: *et, bits })
            }
            Type::Map(kt, vt) => {
                let keys = self.ground_keys(*kt)?;
                let mut entries = Vec::with_capacity(keys.len());
                for gk in &keys {
                    let pres = Lit::pos(self.cnf.fresh());
                    if gk.active != self.lit_true {
                        self.cnf.add_clause(vec![pres.not(), gk.active]);
                    }
                    let val = self.fresh_val(*vt)?;
                    entries.push((pres, val));
                }
                Some(Val::Map { key_ty: *kt, val_ty: *vt, entries })
            }
            Type::Def(tid) => match &self.p.types[tid.index()].kind {
                TypeDefKind::Atoms(_) | TypeDefKind::Abstract => {
                    let act = self.domains[tid].clone();
                    let bits: Vec<Lit> = act
                        .iter()
                        .map(|&a| {
                            let b = Lit::pos(self.cnf.fresh());
                            if a != self.lit_true {
                                self.cnf.add_clause(vec![b.not(), a]);
                            }
                            b
                        })
                        .collect();
                    self.exactly_one(&bits);
                    Some(Val::Atom(*tid, bits))
                }
                TypeDefKind::Struct(fields) => {
                    let vs: Vec<Val> =
                        fields.iter().map(|f| self.fresh_val(f.ty)).collect::<Option<_>>()?;
                    Some(Val::Struct(*tid, vs))
                }
                TypeDefKind::Variant(ctors) => {
                    let tags: Vec<Lit> =
                        (0..ctors.len()).map(|_| Lit::pos(self.cnf.fresh())).collect();
                    self.exactly_one(&tags);
                    let mut payloads = Vec::with_capacity(ctors.len());
                    for c in ctors {
                        let ps: Vec<Val> =
                            c.fields.iter().map(|f| self.fresh_val(f.ty)).collect::<Option<_>>()?;
                        payloads.push(ps);
                    }
                    Some(Val::Variant { ty: *tid, tags, payloads })
                }
            },
            _ => None,
        }
    }

    /// Asserts that `State` map field `field_idx` is total on all active keys.
    fn assert_map_total(&mut self, state: &Val, field_idx: usize) -> Option<()> {
        let Val::Struct(_, fields) = state else { return None };
        let Val::Map { key_ty, entries, .. } = &fields[field_idx] else { return None };
        let keys = self.ground_keys(*key_ty)?;
        for (gk, (pres, _)) in keys.iter().zip(entries.iter()) {
            let imp = self.implies(gk.active, *pres);
            self.assert_true(imp);
        }
        Some(())
    }

    fn eq(&mut self, a: &Val, b: &Val) -> Option<Lit> {
        match (a, b) {
            (Val::Bool(x), Val::Bool(y)) => {
                if x == y {
                    Some(self.lit_true)
                } else if *x == y.not() {
                    Some(self.lit_false)
                } else {
                    Some(self.cnf.iff(*x, *y))
                }
            }
            (Val::Atom(_, xs), Val::Atom(_, ys)) => {
                let pairs: Vec<Lit> =
                    xs.iter().zip(ys.iter()).map(|(&x, &y)| self.and_all(&[x, y])).collect();
                Some(self.or_all(&pairs))
            }
            (Val::Struct(_, xs), Val::Struct(_, ys)) | (Val::Tuple(xs), Val::Tuple(ys)) => {
                let eqs: Vec<Lit> =
                    xs.iter().zip(ys.iter()).map(|(x, y)| self.eq(x, y)).collect::<Option<_>>()?;
                Some(self.and_all(&eqs))
            }
            (
                Val::Variant { tags: ta, payloads: pa, .. },
                Val::Variant { tags: tb, payloads: pb, .. },
            ) => {
                let mut alts = Vec::with_capacity(ta.len());
                for i in 0..ta.len() {
                    let both_tag = self.and_all(&[ta[i], tb[i]]);
                    if both_tag == self.lit_false {
                        continue;
                    }
                    let mut parts = vec![both_tag];
                    for (x, y) in pa[i].iter().zip(pb[i].iter()) {
                        parts.push(self.eq(x, y)?);
                    }
                    alts.push(self.and_all(&parts));
                }
                Some(self.or_all(&alts))
            }
            (Val::Set { elem_ty, bits: ba }, Val::Set { bits: bb, .. }) => {
                let keys = self.ground_keys(*elem_ty)?;
                let mut eqs = Vec::with_capacity(keys.len());
                for ((gk, &x), &y) in keys.iter().zip(ba.iter()).zip(bb.iter()) {
                    let same = self.cnf.iff(x, y);
                    eqs.push(self.implies(gk.active, same));
                }
                Some(self.and_all(&eqs))
            }
            (Val::Map { key_ty, entries: ea, .. }, Val::Map { entries: eb, .. }) => {
                let keys = self.ground_keys(*key_ty)?;
                let mut eqs = Vec::with_capacity(keys.len());
                for ((gk, (pa, va)), (pb, vb)) in keys.iter().zip(ea.iter()).zip(eb.iter()) {
                    let same_p = self.cnf.iff(*pa, *pb);
                    let same_v = self.eq(va, vb)?;
                    let val_if_p = self.implies(*pa, same_v);
                    let both = self.and_all(&[same_p, val_if_p]);
                    eqs.push(self.implies(gk.active, both));
                }
                Some(self.and_all(&eqs))
            }
            _ => None,
        }
    }

    fn ite_lit(&mut self, c: Lit, t: Lit, f: Lit) -> Lit {
        if c == self.lit_true || t == f {
            return t;
        }
        if c == self.lit_false {
            return f;
        }
        self.cnf.ite(c, t, f)
    }

    fn ite(&mut self, c: Lit, t: &Val, f: &Val) -> Option<Val> {
        if c == self.lit_true {
            return Some(t.clone());
        }
        if c == self.lit_false {
            return Some(f.clone());
        }
        match (t, f) {
            (Val::Bool(x), Val::Bool(y)) => Some(Val::Bool(self.ite_lit(c, *x, *y))),
            (Val::Atom(ty, xs), Val::Atom(_, ys)) => {
                let bits = xs.iter().zip(ys).map(|(&x, &y)| self.ite_lit(c, x, y)).collect();
                Some(Val::Atom(*ty, bits))
            }
            (Val::Struct(ty, xs), Val::Struct(_, ys)) => {
                let fs =
                    xs.iter().zip(ys).map(|(x, y)| self.ite(c, x, y)).collect::<Option<_>>()?;
                Some(Val::Struct(*ty, fs))
            }
            (Val::Tuple(xs), Val::Tuple(ys)) => {
                let fs =
                    xs.iter().zip(ys).map(|(x, y)| self.ite(c, x, y)).collect::<Option<_>>()?;
                Some(Val::Tuple(fs))
            }
            (
                Val::Variant { ty, tags: ta, payloads: pa },
                Val::Variant { tags: tb, payloads: pb, .. },
            ) => {
                let tags = ta.iter().zip(tb).map(|(&x, &y)| self.ite_lit(c, x, y)).collect();
                let mut payloads = Vec::with_capacity(pa.len());
                for (xa, xb) in pa.iter().zip(pb.iter()) {
                    let ps =
                        xa.iter().zip(xb).map(|(x, y)| self.ite(c, x, y)).collect::<Option<_>>()?;
                    payloads.push(ps);
                }
                Some(Val::Variant { ty: *ty, tags, payloads })
            }
            (Val::Set { elem_ty, bits: ba }, Val::Set { bits: bb, .. }) => {
                let bits = ba.iter().zip(bb).map(|(&x, &y)| self.ite_lit(c, x, y)).collect();
                Some(Val::Set { elem_ty: *elem_ty, bits })
            }
            (Val::Map { key_ty, val_ty, entries: ea }, Val::Map { entries: eb, .. }) => {
                let mut entries = Vec::with_capacity(ea.len());
                for ((pa, va), (pb, vb)) in ea.iter().zip(eb.iter()) {
                    let p = self.ite_lit(c, *pa, *pb);
                    let v = self.ite(c, va, vb)?;
                    entries.push((p, v));
                }
                Some(Val::Map { key_ty: *key_ty, val_ty: *val_ty, entries })
            }
            _ => None,
        }
    }

    fn eval(&mut self, e: &Expr, env: &FxHashMap<LocalId, Val>) -> Option<Val> {
        match &e.kind {
            ExprKind::Bool(b) => Some(Val::Bool(if *b { self.lit_true } else { self.lit_false })),
            ExprKind::Atom(tid, idx) => {
                let n = self.domains[tid].len();
                let mut bits = vec![self.lit_false; n];
                bits[*idx as usize] = self.lit_true;
                Some(Val::Atom(*tid, bits))
            }
            ExprKind::Const(cid) => self.consts.get(cid).cloned(),
            ExprKind::Local(lid) => env.get(lid).cloned(),
            ExprKind::Field(base, idx) => match self.eval(base, env)? {
                Val::Struct(_, fields) => Some(fields[*idx as usize].clone()),
                _ => None,
            },
            ExprKind::Component(base, idx) => match self.eval(base, env)? {
                Val::Tuple(fields) => Some(fields[*idx as usize].clone()),
                _ => None,
            },
            ExprKind::Index(m, k) => {
                let Val::Map { key_ty, entries, .. } = self.eval(m, env)? else { return None };
                let kv = self.eval(k, env)?;
                let keys = self.ground_keys(key_ty)?;
                let mut acc = entries.last()?.1.clone();
                for (gk, (_, val)) in keys.iter().zip(entries.iter()).rev().skip(1) {
                    let hit = self.eq(&kv, &gk.val)?;
                    acc = self.ite(hit, val, &acc)?;
                }
                Some(acc)
            }
            ExprKind::Unary(UnOp::Not, x) => {
                let Val::Bool(l) = self.eval(x, env)? else { return None };
                Some(Val::Bool(l.not()))
            }
            ExprKind::Binary(op, a, b) => {
                let va = self.eval(a, env)?;
                let vb = self.eval(b, env)?;
                match op {
                    BinOp::And => {
                        let (Val::Bool(x), Val::Bool(y)) = (va, vb) else { return None };
                        Some(Val::Bool(self.and_all(&[x, y])))
                    }
                    BinOp::Or => {
                        let (Val::Bool(x), Val::Bool(y)) = (va, vb) else { return None };
                        Some(Val::Bool(self.or_all(&[x, y])))
                    }
                    BinOp::Implies => {
                        let (Val::Bool(x), Val::Bool(y)) = (va, vb) else { return None };
                        Some(Val::Bool(self.implies(x, y)))
                    }
                    BinOp::Eq => Some(Val::Bool(self.eq(&va, &vb)?)),
                    BinOp::Ne => Some(Val::Bool(self.eq(&va, &vb)?.not())),
                    BinOp::Union => {
                        let (Val::Set { elem_ty, bits: ba }, Val::Set { bits: bb, .. }) = (va, vb)
                        else {
                            return None;
                        };
                        let bits = ba.iter().zip(bb).map(|(&x, y)| self.or_all(&[x, y])).collect();
                        Some(Val::Set { elem_ty, bits })
                    }
                    BinOp::Intersect => {
                        let (Val::Set { elem_ty, bits: ba }, Val::Set { bits: bb, .. }) = (va, vb)
                        else {
                            return None;
                        };
                        let bits = ba.iter().zip(bb).map(|(&x, y)| self.and_all(&[x, y])).collect();
                        Some(Val::Set { elem_ty, bits })
                    }
                    BinOp::Diff => {
                        let (Val::Set { elem_ty, bits: ba }, Val::Set { bits: bb, .. }) = (va, vb)
                        else {
                            return None;
                        };
                        let bits =
                            ba.iter().zip(bb).map(|(&x, y)| self.and_all(&[x, y.not()])).collect();
                        Some(Val::Set { elem_ty, bits })
                    }
                    BinOp::In => {
                        let Val::Set { elem_ty, bits } = vb else { return None };
                        let keys = self.ground_keys(elem_ty)?;
                        let mut hits = Vec::with_capacity(keys.len());
                        for (gk, &b) in keys.iter().zip(bits.iter()) {
                            let eq = self.eq(&va, &gk.val)?;
                            hits.push(self.and_all(&[gk.active, eq, b]));
                        }
                        Some(Val::Bool(self.or_all(&hits)))
                    }
                    BinOp::Subset => {
                        let (Val::Set { elem_ty, bits: ba }, Val::Set { bits: bb, .. }) = (va, vb)
                        else {
                            return None;
                        };
                        let keys = self.ground_keys(elem_ty)?;
                        let mut parts = Vec::with_capacity(keys.len());
                        for ((gk, &x), &y) in keys.iter().zip(ba.iter()).zip(bb.iter()) {
                            let imp = self.implies(x, y);
                            parts.push(self.implies(gk.active, imp));
                        }
                        Some(Val::Bool(self.and_all(&parts)))
                    }
                    _ => None,
                }
            }
            ExprKind::Builtin(b, args) => match b {
                Builtin::Keys => {
                    let Val::Map { key_ty, entries, .. } = self.eval(&args[0], env)? else {
                        return None;
                    };
                    let bits = entries.into_iter().map(|(p, _)| p).collect();
                    Some(Val::Set { elem_ty: key_ty, bits })
                }
                Builtin::HasKey => {
                    let Val::Map { key_ty, entries, .. } = self.eval(&args[0], env)? else {
                        return None;
                    };
                    let kv = self.eval(&args[1], env)?;
                    let keys = self.ground_keys(key_ty)?;
                    let mut hits = Vec::with_capacity(keys.len());
                    for (gk, (p, _)) in keys.iter().zip(entries.iter()) {
                        let eq = self.eq(&kv, &gk.val)?;
                        hits.push(self.and_all(&[gk.active, eq, *p]));
                    }
                    Some(Val::Bool(self.or_all(&hits)))
                }
                Builtin::Remove => {
                    let Val::Map { key_ty, val_ty, entries } = self.eval(&args[0], env)? else {
                        return None;
                    };
                    let kv = self.eval(&args[1], env)?;
                    let keys = self.ground_keys(key_ty)?;
                    let mut next = Vec::with_capacity(entries.len());
                    for (gk, (p, v)) in keys.iter().zip(entries) {
                        let eq = self.eq(&kv, &gk.val)?;
                        let p2 = self.and_all(&[p, eq.not()]);
                        next.push((p2, v));
                    }
                    Some(Val::Map { key_ty, val_ty, entries: next })
                }
                _ => None,
            },
            ExprKind::Call(fid, args) => {
                let f = &self.p.fns[fid.index()];
                let mut call_env = FxHashMap::default();
                for (i, a) in args.iter().enumerate() {
                    call_env.insert(LocalId(i as u32), self.eval(a, env)?);
                }
                self.eval(&f.body, &call_env)
            }
            ExprKind::If { cond, then, otherwise } => {
                let Val::Bool(c) = self.eval(cond, env)? else { return None };
                let vt = self.eval(then, env)?;
                let vf = self.eval(otherwise, env)?;
                self.ite(c, &vt, &vf)
            }
            ExprKind::Match { scrutinee, arms } => {
                let sv = self.eval(scrutinee, env)?;
                let mut acc: Option<Val> = None;
                for (pat, body) in arms.iter().rev() {
                    let mut arm_env = env.clone();
                    let matched = self.match_pattern(pat, &sv, &mut arm_env)?;
                    let bv = self.eval(body, &arm_env)?;
                    acc = Some(match acc {
                        None => bv,
                        Some(else_v) => self.ite(matched, &bv, &else_v)?,
                    });
                }
                acc
            }
            ExprKind::Let { local, value, body } => {
                let v = self.eval(value, env)?;
                let mut next = env.clone();
                next.insert(*local, v);
                self.eval(body, &next)
            }
            ExprKind::Struct(tid, fields) => {
                let vs = fields.iter().map(|f| self.eval(f, env)).collect::<Option<_>>()?;
                Some(Val::Struct(*tid, vs))
            }
            ExprKind::Tuple(fields) => {
                let vs = fields.iter().map(|f| self.eval(f, env)).collect::<Option<_>>()?;
                Some(Val::Tuple(vs))
            }
            ExprKind::Ctor(tid, ci, fields) => {
                let TypeDefKind::Variant(ctors) = &self.p.types[tid.index()].kind else {
                    return None;
                };
                let mut tags = vec![self.lit_false; ctors.len()];
                tags[*ci as usize] = self.lit_true;
                let mut payloads = Vec::with_capacity(ctors.len());
                for (i, c) in ctors.iter().enumerate() {
                    if i == *ci as usize {
                        let vs = fields.iter().map(|f| self.eval(f, env)).collect::<Option<_>>()?;
                        payloads.push(vs);
                    } else {
                        let vs =
                            c.fields.iter().map(|f| self.fresh_val(f.ty)).collect::<Option<_>>()?;
                        payloads.push(vs);
                    }
                }
                Some(Val::Variant { ty: *tid, tags, payloads })
            }
            ExprKind::Set(elems) => {
                let Type::Set(elem_ty) = self.p.tys[e.ty.index()] else { return None };
                let keys = self.ground_keys(elem_ty)?;
                let evaled: Vec<Val> =
                    elems.iter().map(|x| self.eval(x, env)).collect::<Option<_>>()?;
                let mut bits = Vec::with_capacity(keys.len());
                for gk in &keys {
                    let mut hits = Vec::with_capacity(evaled.len());
                    for ev in &evaled {
                        let eq = self.eq(ev, &gk.val)?;
                        hits.push(self.and_all(&[gk.active, eq]));
                    }
                    bits.push(self.or_all(&hits));
                }
                Some(Val::Set { elem_ty, bits })
            }
            ExprKind::Map(pairs) => {
                let Type::Map(key_ty, val_ty) = self.p.tys[e.ty.index()] else { return None };
                let keys = self.ground_keys(key_ty)?;
                let mut entries: Vec<(Lit, Val)> = keys
                    .iter()
                    .map(|_| Some((self.lit_false, self.fresh_val(val_ty)?)))
                    .collect::<Option<_>>()?;
                for (ke, ve) in pairs {
                    let kv = self.eval(ke, env)?;
                    let vv = self.eval(ve, env)?;
                    for (gk, (p, cur_v)) in keys.iter().zip(entries.iter_mut()) {
                        let hit = self.eq(&kv, &gk.val)?;
                        let active_hit = self.and_all(&[gk.active, hit]);
                        *p = self.or_all(&[*p, active_hit]);
                        *cur_v = self.ite(active_hit, &vv, cur_v)?;
                    }
                }
                Some(Val::Map { key_ty, val_ty, entries })
            }
            ExprKind::Update { base, updates } => {
                let mut cur = self.eval(base, env)?;
                for (path, ve) in updates {
                    let vv = self.eval(ve, env)?;
                    cur = self.apply_update(&cur, path, vv, env)?;
                }
                Some(cur)
            }
            ExprKind::Quant { exists, binders, body } => {
                self.eval_quant(*exists, binders, body, env)
            }
            ExprKind::SetOf { binders, filter, value } => {
                let Type::Set(elem_ty) = self.p.tys[e.ty.index()] else { return None };
                let keys = self.ground_keys(elem_ty)?;
                let mut bits = vec![self.lit_false; keys.len()];
                self.eval_set_of(
                    binders,
                    filter.as_deref(),
                    value,
                    env,
                    self.lit_true,
                    &keys,
                    &mut bits,
                )?;
                Some(Val::Set { elem_ty, bits })
            }
            ExprKind::MapOf { local, domain, value } => {
                let Type::Map(key_ty, val_ty) = self.p.tys[e.ty.index()] else { return None };
                let keys = self.ground_keys(key_ty)?;
                let dom_bits: Vec<Lit> = match domain.as_ref() {
                    Domain::Type(_) => keys.iter().map(|gk| gk.active).collect(),
                    Domain::Set(se) => {
                        let Val::Set { bits, .. } = self.eval(se, env)? else { return None };
                        keys.iter().zip(bits).map(|(gk, b)| self.and_all(&[gk.active, b])).collect()
                    }
                };
                let mut entries = Vec::with_capacity(keys.len());
                for (gk, pres) in keys.iter().zip(dom_bits) {
                    let mut inner = env.clone();
                    inner.insert(*local, gk.val.clone());
                    let val = self.eval(value, &inner)?;
                    entries.push((pres, val));
                }
                Some(Val::Map { key_ty, val_ty, entries })
            }
            _ => None,
        }
    }

    fn apply_update(
        &mut self,
        base: &Val,
        path: &[PathStep],
        new_val: Val,
        env: &FxHashMap<LocalId, Val>,
    ) -> Option<Val> {
        let Some((first, rest)) = path.split_first() else {
            return Some(new_val);
        };
        match (base, first) {
            (Val::Struct(tid, fields), PathStep::Field(idx)) => {
                let mut fs = fields.clone();
                fs[*idx as usize] = self.apply_update(&fs[*idx as usize], rest, new_val, env)?;
                Some(Val::Struct(*tid, fs))
            }
            (Val::Tuple(fields), PathStep::Component(idx)) => {
                let mut fs = fields.clone();
                fs[*idx as usize] = self.apply_update(&fs[*idx as usize], rest, new_val, env)?;
                Some(Val::Tuple(fs))
            }
            (Val::Map { key_ty, val_ty, entries }, PathStep::Index(ke)) => {
                let kv = self.eval(ke, env)?;
                let keys = self.ground_keys(*key_ty)?;
                let mut next = Vec::with_capacity(entries.len());
                for (gk, (p, cur_v)) in keys.iter().zip(entries.iter()) {
                    let hit = self.eq(&kv, &gk.val)?;
                    let active_hit = self.and_all(&[gk.active, hit]);
                    let updated_v = self.apply_update(cur_v, rest, new_val.clone(), env)?;
                    let p2 = self.or_all(&[*p, active_hit]);
                    let v2 = self.ite(active_hit, &updated_v, cur_v)?;
                    next.push((p2, v2));
                }
                Some(Val::Map { key_ty: *key_ty, val_ty: *val_ty, entries: next })
            }
            _ => None,
        }
    }

    fn eval_quant(
        &mut self,
        exists: bool,
        binders: &[(LocalId, Domain)],
        body: &Expr,
        env: &FxHashMap<LocalId, Val>,
    ) -> Option<Val> {
        let Some(((lid, dom), rest)) = binders.split_first() else {
            return self.eval(body, env);
        };
        let (keys, dom_guards): (Vec<GroundKey>, Vec<Lit>) = match dom {
            Domain::Type(ty) => {
                let ks = self.ground_keys(*ty)?;
                let gs = ks.iter().map(|gk| gk.active).collect();
                (ks, gs)
            }
            Domain::Set(se) => {
                let Val::Set { elem_ty, bits } = self.eval(se, env)? else { return None };
                let ks = self.ground_keys(elem_ty)?;
                let gs = ks.iter().zip(bits).map(|(gk, b)| self.and_all(&[gk.active, b])).collect();
                (ks, gs)
            }
        };
        let mut parts = Vec::with_capacity(keys.len());
        for (gk, guard) in keys.iter().zip(dom_guards) {
            let mut next = env.clone();
            next.insert(*lid, gk.val.clone());
            let Val::Bool(b) = self.eval_quant(exists, rest, body, &next)? else { return None };
            if exists {
                parts.push(self.and_all(&[guard, b]));
            } else {
                parts.push(self.implies(guard, b));
            }
        }
        Some(Val::Bool(if exists { self.or_all(&parts) } else { self.and_all(&parts) }))
    }

    #[allow(clippy::too_many_arguments)]
    fn eval_set_of(
        &mut self,
        binders: &[(LocalId, Domain)],
        filter: Option<&Expr>,
        value: &Expr,
        env: &FxHashMap<LocalId, Val>,
        guard: Lit,
        out_keys: &[GroundKey],
        out_bits: &mut [Lit],
    ) -> Option<()> {
        if let Some(((lid, dom), rest)) = binders.split_first() {
            let (keys, dom_guards): (Vec<GroundKey>, Vec<Lit>) = match dom {
                Domain::Type(ty) => {
                    let ks = self.ground_keys(*ty)?;
                    let gs = ks.iter().map(|gk| gk.active).collect();
                    (ks, gs)
                }
                Domain::Set(se) => {
                    let Val::Set { elem_ty, bits } = self.eval(se, env)? else { return None };
                    let ks = self.ground_keys(elem_ty)?;
                    let gs =
                        ks.iter().zip(bits).map(|(gk, b)| self.and_all(&[gk.active, b])).collect();
                    (ks, gs)
                }
            };
            for (gk, g) in keys.iter().zip(dom_guards) {
                let next_guard = self.and_all(&[guard, g]);
                let mut next_env = env.clone();
                next_env.insert(*lid, gk.val.clone());
                self.eval_set_of(rest, filter, value, &next_env, next_guard, out_keys, out_bits)?;
            }
            return Some(());
        }
        let f_guard = match filter {
            Some(fe) => {
                let Val::Bool(fl) = self.eval(fe, env)? else { return None };
                self.and_all(&[guard, fl])
            }
            None => guard,
        };
        let v = self.eval(value, env)?;
        for (gk, b) in out_keys.iter().zip(out_bits.iter_mut()) {
            let eq = self.eq(&v, &gk.val)?;
            let hit = self.and_all(&[gk.active, f_guard, eq]);
            *b = self.or_all(&[*b, hit]);
        }
        Some(())
    }

    fn match_pattern(
        &mut self,
        pat: &Pattern,
        val: &Val,
        env: &mut FxHashMap<LocalId, Val>,
    ) -> Option<Lit> {
        match pat {
            Pattern::Wild => Some(self.lit_true),
            Pattern::Bind(lid) => {
                env.insert(*lid, val.clone());
                Some(self.lit_true)
            }
            Pattern::Bool(b) => {
                let Val::Bool(l) = val else { return None };
                Some(if *b { *l } else { l.not() })
            }
            Pattern::Atom(_, idx) => {
                let Val::Atom(_, bits) = val else { return None };
                Some(bits[*idx as usize])
            }
            Pattern::Struct(_, pats) => {
                let Val::Struct(_, vs) = val else { return None };
                let mut parts = Vec::with_capacity(pats.len());
                for (p, v) in pats.iter().zip(vs.iter()) {
                    parts.push(self.match_pattern(p, v, env)?);
                }
                Some(self.and_all(&parts))
            }
            Pattern::Tuple(pats) => {
                let Val::Tuple(vs) = val else { return None };
                let mut parts = Vec::with_capacity(pats.len());
                for (p, v) in pats.iter().zip(vs.iter()) {
                    parts.push(self.match_pattern(p, v, env)?);
                }
                Some(self.and_all(&parts))
            }
            Pattern::Ctor(_, ci, pats) => {
                let Val::Variant { tags, payloads, .. } = val else { return None };
                let mut parts = vec![tags[*ci as usize]];
                for (p, v) in pats.iter().zip(payloads[*ci as usize].iter()) {
                    parts.push(self.match_pattern(p, v, env)?);
                }
                Some(self.and_all(&parts))
            }
            Pattern::Or(pats) => {
                // Or-patterns without conflicting bindings: match any alternative.
                let mut hits = Vec::with_capacity(pats.len());
                for p in pats {
                    let mut tmp = env.clone();
                    let h = self.match_pattern(p, val, &mut tmp)?;
                    hits.push(h);
                }
                Some(self.or_all(&hits))
            }
            Pattern::Int(_)
            | Pattern::BitVec(_)
            | Pattern::Float(_)
            | Pattern::Rational(_)
            | Pattern::Char(_)
            | Pattern::Str(_) => None,
        }
    }

    /// Executes an [`ActionBranch`] from optional `self_state`, asserting all branch guards and
    /// returning the yielded next state value.
    fn exec_branch(&mut self, b: &ActionBranch, self_state: Option<Val>) -> Option<Val> {
        let mut env = FxHashMap::default();
        if let Some(s) = self_state {
            env.insert(LocalId(0), s);
        }
        for op in &b.ops {
            match op {
                BranchOp::Param(lid, ty, dom) => {
                    let v = self.fresh_val(*ty)?;
                    if let Domain::Set(se) = dom {
                        let sv = self.eval(se, &env)?;
                        let Val::Set { elem_ty, bits } = sv else { return None };
                        let keys = self.ground_keys(elem_ty)?;
                        let mut hits = Vec::with_capacity(keys.len());
                        for (gk, &bit) in keys.iter().zip(bits.iter()) {
                            let eq = self.eq(&v, &gk.val)?;
                            hits.push(self.and_all(&[gk.active, eq, bit]));
                        }
                        let in_set = self.or_all(&hits);
                        self.assert_true(in_set);
                    }
                    env.insert(*lid, v);
                }
                BranchOp::Let(lid, expr) => {
                    let v = self.eval(expr, &env)?;
                    env.insert(*lid, v);
                }
                BranchOp::Guard(expr, pos) => {
                    let Val::Bool(l) = self.eval(expr, &env)? else { return None };
                    if *pos {
                        self.assert_true(l);
                    } else {
                        self.assert_false(l);
                    }
                }
                BranchOp::MatchArm(scrutinee, pat, prev_pats) => {
                    let sv = self.eval(scrutinee, &env)?;
                    for pp in prev_pats {
                        let mut dummy = env.clone();
                        let pm = self.match_pattern(pp, &sv, &mut dummy)?;
                        self.assert_false(pm);
                    }
                    let m = self.match_pattern(pat, &sv, &mut env)?;
                    self.assert_true(m);
                }
                BranchOp::EnterAction(args) => {
                    let mut next_env = FxHashMap::default();
                    for (i, a) in args.iter().enumerate() {
                        next_env.insert(LocalId(i as u32), self.eval(a, &env)?);
                    }
                    env = next_env;
                }
            }
        }
        self.eval(&b.yield_expr, &env)
    }

    fn assert_assumptions(&mut self) -> Option<()> {
        let empty = FxHashMap::default();
        for &aid in &self.p.model.assumptions {
            let Val::Bool(l) = self.eval(&self.p.fns[aid.index()].body, &empty)? else {
                return None;
            };
            self.assert_true(l);
        }
        Some(())
    }

    fn eval_state_pred(&mut self, expr: &Expr, state: &Val) -> Option<Lit> {
        let mut env = FxHashMap::default();
        env.insert(LocalId(0), state.clone());
        let Val::Bool(l) = self.eval(expr, &env)? else { return None };
        Some(l)
    }

    fn eval_step_pred(&mut self, fid: FnId, cur: &Val, next: &Val) -> Option<Lit> {
        let mut env = FxHashMap::default();
        env.insert(LocalId(0), cur.clone());
        env.insert(LocalId(1), next.clone());
        let Val::Bool(l) = self.eval(&self.p.fns[fid.index()].body, &env)? else { return None };
        Some(l)
    }
}

fn check_assumptions_sat(program: &Program, bounds: &FxHashMap<TypeId, usize>) -> Option<bool> {
    let mut ctx = EprCtx::new(program, bounds)?;
    ctx.assert_assumptions()?;
    Some(matches!(ctx.cnf.solve(), SatResult::Sat(_)))
}

fn prove_total_maps_epr(
    program: &Program,
    init_branches: &[ActionBranch],
    next_branches: &[ActionBranch],
    map_fields: &[(usize, String)],
) -> Option<(Vec<usize>, Vec<String>)> {
    if map_fields.is_empty() {
        return Some((Vec::new(), Vec::new()));
    }
    let state_ty = Ty(program.tys.iter().position(|t| *t == Type::Def(program.state))? as u32);
    let mut active: Vec<(usize, String)> = map_fields.to_vec();
    loop {
        let mut keep = Vec::with_capacity(active.len());
        let mut dropped = false;
        for (fi, name) in &active {
            let field_ty = match &program.types[program.state.index()].kind {
                TypeDefKind::Struct(fs) => fs[*fi].ty,
                _ => return None,
            };
            let Type::Map(key_ty, _) = program.tys[field_ty.index()] else { return None };
            // 1. Check `Init => map_total(s_next, fi)`.
            let mut ok = true;
            for b in init_branches {
                let mut bounds = FxHashMap::default();
                if !count_consts_bounds(program, &mut bounds)
                    || !count_branch_bounds(program, b, &mut bounds)
                    || !add_ty_bounds(program, key_ty, &mut bounds)
                {
                    return None;
                }
                for &aid in &program.model.assumptions {
                    if !count_expr_bounds(
                        program,
                        &program.fns[aid.index()].body,
                        true,
                        false,
                        &mut bounds,
                    ) {
                        return None;
                    }
                }
                let mut ctx = EprCtx::new(program, &bounds)?;
                ctx.assert_assumptions()?;
                let s_next = ctx.exec_branch(b, None)?;
                let is_total = map_total_lit(&mut ctx, &s_next, *fi)?;
                ctx.assert_false(is_total);
                if ctx.cnf.solve() != SatResult::Unsat {
                    ok = false;
                    break;
                }
            }
            if !ok {
                dropped = true;
                continue;
            }
            // 2. Check `all active_total(s_cur) /\ Next => map_total(s_next, fi)`.
            for b in next_branches {
                let mut bounds = FxHashMap::default();
                if !count_consts_bounds(program, &mut bounds)
                    || !count_state_bounds(program, &mut bounds)
                    || !count_branch_bounds(program, b, &mut bounds)
                    || !add_ty_bounds(program, key_ty, &mut bounds)
                {
                    return None;
                }
                for &aid in &program.model.assumptions {
                    if !count_expr_bounds(
                        program,
                        &program.fns[aid.index()].body,
                        true,
                        false,
                        &mut bounds,
                    ) {
                        return None;
                    }
                }
                let mut ctx = EprCtx::new(program, &bounds)?;
                ctx.assert_assumptions()?;
                let s_cur = ctx.fresh_val(state_ty)?;
                for (afi, _) in &active {
                    ctx.assert_map_total(&s_cur, *afi)?;
                }
                let s_next = ctx.exec_branch(b, Some(s_cur))?;
                let is_total = map_total_lit(&mut ctx, &s_next, *fi)?;
                ctx.assert_false(is_total);
                if ctx.cnf.solve() != SatResult::Unsat {
                    ok = false;
                    break;
                }
            }
            if ok {
                keep.push((*fi, name.clone()));
            } else {
                dropped = true;
            }
        }
        active = keep;
        if !dropped || active.is_empty() {
            break;
        }
    }
    let idxs = active.iter().map(|(i, _)| *i).collect();
    let names = active.into_iter().map(|(_, n)| n).collect();
    Some((idxs, names))
}

fn map_total_lit(ctx: &mut EprCtx<'_>, state: &Val, field_idx: usize) -> Option<Lit> {
    let Val::Struct(_, fields) = state else { return None };
    let Val::Map { key_ty, entries, .. } = &fields[field_idx] else { return None };
    let keys = ctx.ground_keys(*key_ty)?;
    let mut parts = Vec::with_capacity(keys.len());
    for (gk, (pres, _)) in keys.iter().zip(entries.iter()) {
        parts.push(ctx.implies(gk.active, *pres));
    }
    Some(ctx.and_all(&parts))
}

fn check_init_vc(program: &Program, b: &ActionBranch, _fid: FnId, conj: &Expr) -> Option<bool> {
    let mut bounds = FxHashMap::default();
    if !count_consts_bounds(program, &mut bounds)
        || !count_branch_bounds(program, b, &mut bounds)
        || !count_expr_bounds(program, conj, false, false, &mut bounds)
    {
        return None;
    }
    for &aid in &program.model.assumptions {
        if !count_expr_bounds(program, &program.fns[aid.index()].body, true, false, &mut bounds) {
            return None;
        }
    }
    let mut ctx = EprCtx::new(program, &bounds)?;
    ctx.assert_assumptions()?;
    let s_init = ctx.exec_branch(b, None)?;
    let goal = ctx.eval_state_pred(conj, &s_init)?;
    ctx.assert_false(goal);
    Some(ctx.cnf.solve() == SatResult::Unsat)
}

fn check_step_inductive_vc(
    program: &Program,
    b: &ActionBranch,
    inductive: &[(&str, FnId, &Expr)],
    total_maps: &[usize],
    _fid: FnId,
    conj: &Expr,
) -> Option<bool> {
    let state_ty = Ty(program.tys.iter().position(|t| *t == Type::Def(program.state))? as u32);
    let mut bounds = FxHashMap::default();
    if !count_consts_bounds(program, &mut bounds)
        || !count_state_bounds(program, &mut bounds)
        || !count_branch_bounds(program, b, &mut bounds)
        || !count_expr_bounds(program, conj, false, false, &mut bounds)
    {
        return None;
    }
    for &aid in &program.model.assumptions {
        if !count_expr_bounds(program, &program.fns[aid.index()].body, true, false, &mut bounds) {
            return None;
        }
    }
    for &(_, _, ind) in inductive {
        if !count_expr_bounds(program, ind, true, false, &mut bounds) {
            return None;
        }
    }
    let mut ctx = EprCtx::new(program, &bounds)?;
    ctx.assert_assumptions()?;
    let s_cur = ctx.fresh_val(state_ty)?;
    for &fi in total_maps {
        ctx.assert_map_total(&s_cur, fi)?;
    }
    for &(_, _, ind) in inductive {
        let h = ctx.eval_state_pred(ind, &s_cur)?;
        ctx.assert_true(h);
    }
    let s_next = ctx.exec_branch(b, Some(s_cur))?;
    let goal = ctx.eval_state_pred(conj, &s_next)?;
    ctx.assert_false(goal);
    Some(ctx.cnf.solve() == SatResult::Unsat)
}

fn check_step_property_vc(
    program: &Program,
    b: &ActionBranch,
    inductive: &[(&str, FnId, &Expr)],
    total_maps: &[usize],
    sp_id: FnId,
) -> Option<bool> {
    let state_ty = Ty(program.tys.iter().position(|t| *t == Type::Def(program.state))? as u32);
    let sp_body = &program.fns[sp_id.index()].body;
    let mut bounds = FxHashMap::default();
    if !count_consts_bounds(program, &mut bounds)
        || !count_state_bounds(program, &mut bounds)
        || !add_extensional_witness_bounds(program, state_ty, false, &mut bounds)
        || !count_branch_bounds(program, b, &mut bounds)
        || !count_expr_bounds(program, sp_body, false, false, &mut bounds)
    {
        return None;
    }
    for &aid in &program.model.assumptions {
        if !count_expr_bounds(program, &program.fns[aid.index()].body, true, false, &mut bounds) {
            return None;
        }
    }
    for &(_, _, ind) in inductive {
        if !count_expr_bounds(program, ind, true, false, &mut bounds) {
            return None;
        }
    }
    let mut ctx = EprCtx::new(program, &bounds)?;
    ctx.assert_assumptions()?;
    let s_cur = ctx.fresh_val(state_ty)?;
    for &fi in total_maps {
        ctx.assert_map_total(&s_cur, fi)?;
    }
    for &(_, _, ind) in inductive {
        let h = ctx.eval_state_pred(ind, &s_cur)?;
        ctx.assert_true(h);
    }
    let s_next = ctx.exec_branch(b, Some(s_cur.clone()))?;
    // Stuttering steps (`s_cur == s_next`) satisfy every `[][P]_vars` step property.
    let same = ctx.eq(&s_cur, &s_next)?;
    ctx.assert_false(same);
    let goal = ctx.eval_step_pred(sp_id, &s_cur, &s_next)?;
    ctx.assert_false(goal);
    Some(ctx.cnf.solve() == SatResult::Unsat)
}

fn check_safety_vc(
    program: &Program,
    inductive: &[(&str, FnId, &Expr)],
    total_maps: &[usize],
    inv_id: FnId,
) -> Option<bool> {
    let state_ty = Ty(program.tys.iter().position(|t| *t == Type::Def(program.state))? as u32);
    let inv_body = &program.fns[inv_id.index()].body;
    let mut bounds = FxHashMap::default();
    if !count_consts_bounds(program, &mut bounds)
        || !count_state_bounds(program, &mut bounds)
        || !count_expr_bounds(program, inv_body, false, false, &mut bounds)
    {
        return None;
    }
    for &aid in &program.model.assumptions {
        if !count_expr_bounds(program, &program.fns[aid.index()].body, true, false, &mut bounds) {
            return None;
        }
    }
    for &(_, _, ind) in inductive {
        if !count_expr_bounds(program, ind, true, false, &mut bounds) {
            return None;
        }
    }
    let mut ctx = EprCtx::new(program, &bounds)?;
    ctx.assert_assumptions()?;
    let s_cur = ctx.fresh_val(state_ty)?;
    for &fi in total_maps {
        ctx.assert_map_total(&s_cur, fi)?;
    }
    for &(_, _, ind) in inductive {
        let h = ctx.eval_state_pred(ind, &s_cur)?;
        ctx.assert_true(h);
    }
    let goal = ctx.eval_state_pred(inv_body, &s_cur)?;
    ctx.assert_false(goal);
    Some(ctx.cnf.solve() == SatResult::Unsat)
}

#[cfg(test)]
mod tests {
    use std::time::Instant;

    use super::*;

    fn load_inline(spec: &str, model: Option<&str>) -> Program {
        spock_types::load_abstract("inline.spock", spec, model).expect("spec loads")
    }

    #[test]
    fn proves_unbounded_tcommit_two_phase_and_simple_allocator_in_pure_rust_without_z3() {
        // 1. Unbounded TCommit (any number of RMs).
        let tcommit = load_inline(
            r#"
type RM;
type RMState = Working | Prepared | Committed | Aborted;
struct State { rm_state: Map<RM, RMState> }
impl State {
    action init() -> State { State { rm_state: { rm -> Working for rm: RM } } }
    fn can_commit(self) -> Bool {
        all rm: RM { self.rm_state[rm] == Prepared || self.rm_state[rm] == Committed }
    }
    fn not_committed(self) -> Bool { all rm: RM { self.rm_state[rm] != Committed } }
    action prepare(self, rm: RM) -> State {
        require self.rm_state[rm] == Working;
        Self { rm_state: self.rm_state.update(rm, Prepared) }
    }
    action decide(self, rm: RM) -> State {
        any {
            {
                require self.rm_state[rm] == Prepared && self.can_commit();
                Self { rm_state: self.rm_state.update(rm, Committed) }
            },
            {
                require (self.rm_state[rm] == Working || self.rm_state[rm] == Prepared)
                    && self.not_committed();
                Self { rm_state: self.rm_state.update(rm, Aborted) }
            },
        }
    }
    action next(self) -> State {
        any rm: RM { any { self.prepare(rm), self.decide(rm) } }
    }
    fn consistent(self) -> Bool {
        all r1: RM, r2: RM { !(self.rm_state[r1] == Aborted && self.rm_state[r2] == Committed) }
    }
}
model unbounded { init = State::init; next = State::next; invariants = [State::consistent]; }
"#,
            Some("unbounded"),
        );
        let t0 = Instant::now();
        let res = try_prove(&tcommit, true);
        let d_tc = t0.elapsed();
        assert!(matches!(res, EprStatus::Proved { .. }), "TCommit EPR: {res:?}");
        eprintln!("[EPR pure-Rust] TCommit (unbounded RM): {res:?} in {d_tc:?}");

        // 2. Unbounded SimpleAllocator (any Clients & Resources).
        let alloc = load_inline(
            r#"
type Client;
type Resource;
struct State {
    unsat: Map<Client, Set<Resource>>,
    alloc: Map<Client, Set<Resource>>,
}
impl State {
    action init() -> State {
        State {
            unsat: { c -> {} for c: Client },
            alloc: { c -> {} for c: Client },
        }
    }
    fn available(self) -> Set<Resource> {
        { r for r: Resource if all c: Client { !(r in self.alloc[c]) } }
    }
    action request(self, c: Client, s: Set<Resource>) -> State {
        require s != {} && self.unsat[c] == {} && self.alloc[c] == {};
        Self { ..self, unsat: self.unsat.update(c, s) }
    }
    action allocate(self, c: Client, s: Set<Resource>) -> State {
        require s != {} && s <= (self.available() & self.unsat[c]);
        Self {
            unsat: self.unsat.update(c, self.unsat[c] - s),
            alloc: self.alloc.update(c, self.alloc[c] | s),
        }
    }
    action return_all(self, c: Client) -> State {
        require self.unsat[c] == {} && self.alloc[c] != {};
        Self { ..self, alloc: self.alloc.update(c, {}) }
    }
    action next(self) -> State {
        any c: Client {
            any {
                any s: Set<Resource> { self.request(c, s) },
                any s: Set<Resource> { self.allocate(c, s) },
                self.return_all(c),
            }
        }
    }
    fn mutex(self) -> Bool {
        all c1: Client, c2: Client {
            c1 != c2 ==> (self.alloc[c1] & self.alloc[c2]) == {}
        }
    }
}
model unbounded { init = State::init; next = State::next; invariants = [State::mutex]; }
"#,
            Some("unbounded"),
        );
        let t0 = Instant::now();
        let res = try_prove(&alloc, true);
        let d_sa = t0.elapsed();
        assert!(matches!(res, EprStatus::Proved { .. }), "SimpleAllocator EPR: {res:?}");
        eprintln!(
            "[EPR pure-Rust] SimpleAllocator (unbounded Client/Resource): {res:?} in {d_sa:?}"
        );

        // 3. Unbounded TwoPhase (any number of RMs) — full 9-conjunct inductive invariant + weakened check.
        let two_phase_src = r#"
type RM;
type RMState = Working | Prepared | Committed | Aborted;
type TMState = Init | Done;
type Message = PreparedMsg { rm: RM } | Commit | Abort;
struct State {
    rm_state: Map<RM, RMState>,
    tm_state: TMState,
    tm_prepared: Set<RM>,
    msgs: Set<Message>,
}
impl State {
    action init() -> State {
        State {
            rm_state: { rm -> Working for rm: RM },
            tm_state: Init,
            tm_prepared: {},
            msgs: {},
        }
    }
    action tm_rcv_prepared(self, rm: RM) -> State {
        require self.tm_state == Init && PreparedMsg { rm } in self.msgs;
        Self { ..self, tm_prepared: self.tm_prepared | {rm} }
    }
    action tm_commit(self) -> State {
        require self.tm_state == Init && all rm: RM { rm in self.tm_prepared };
        Self { ..self, tm_state: Done, msgs: self.msgs | {Commit} }
    }
    action tm_abort(self) -> State {
        require self.tm_state == Init;
        Self { ..self, tm_state: Done, msgs: self.msgs | {Abort} }
    }
    action rm_prepare(self, rm: RM) -> State {
        require self.rm_state[rm] == Working;
        Self {
            ..self,
            rm_state: self.rm_state.update(rm, Prepared),
            msgs: self.msgs | {PreparedMsg { rm }},
        }
    }
    action rm_choose_to_abort(self, rm: RM) -> State {
        require self.rm_state[rm] == Working;
        Self { ..self, rm_state: self.rm_state.update(rm, Aborted) }
    }
    action rm_rcv_commit(self, rm: RM) -> State {
        require Commit in self.msgs;
        Self { ..self, rm_state: self.rm_state.update(rm, Committed) }
    }
    action rm_rcv_abort(self, rm: RM) -> State {
        require Abort in self.msgs;
        Self { ..self, rm_state: self.rm_state.update(rm, Aborted) }
    }
    action next(self) -> State {
        any {
            self.tm_commit(),
            self.tm_abort(),
            any rm: RM {
                any {
                    self.tm_rcv_prepared(rm),
                    self.rm_prepare(rm),
                    self.rm_choose_to_abort(rm),
                    self.rm_rcv_commit(rm),
                    self.rm_rcv_abort(rm),
                }
            },
        }
    }
    fn consistent(self) -> Bool {
        all r1: RM, r2: RM { !(self.rm_state[r1] == Aborted && self.rm_state[r2] == Committed) }
    }
    fn ind_inv(self) -> Bool {
        (all rm: RM { rm in self.tm_prepared ==> PreparedMsg { rm } in self.msgs })
        && (Commit in self.msgs ==> self.tm_state == Done)
        && (Abort in self.msgs ==> self.tm_state == Done)
        && (Commit in self.msgs ==> all rm: RM { rm in self.tm_prepared })
        && !(Commit in self.msgs && Abort in self.msgs)
        && (all rm: RM {
            (PreparedMsg { rm } in self.msgs ==> self.rm_state[rm] != Working)
            && (self.rm_state[rm] == Prepared ==> PreparedMsg { rm } in self.msgs)
            && (self.rm_state[rm] == Committed ==> Commit in self.msgs)
            && (self.rm_state[rm] == Aborted ==>
                (Abort in self.msgs || !(PreparedMsg { rm } in self.msgs)))
        })
    }
}
model full {
    init = State::init;
    next = State::next;
    invariants = [State::consistent];
    inductive = [State::ind_inv];
}
model weak {
    init = State::init;
    next = State::next;
    invariants = [State::consistent];
}
"#;
        let tp_full = load_inline(two_phase_src, Some("full"));
        let t0 = Instant::now();
        let res = try_prove(&tp_full, true);
        let d_tp = t0.elapsed();
        assert!(matches!(res, EprStatus::Proved { .. }), "TwoPhase EPR: {res:?}");
        eprintln!("[EPR pure-Rust] TwoPhase (unbounded RM): {res:?} in {d_tp:?}");

        // Weakened TwoPhase MUST NOT be falsely proved!
        let tp_weak = load_inline(two_phase_src, Some("weak"));
        assert_eq!(try_prove(&tp_weak, true), EprStatus::Fallback);
    }
}
