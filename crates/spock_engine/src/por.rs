//! Safety + deadlock BFS Ample-Set Partial-Order Reduction (Peled C0/C1/C2 + Bosnacki-Holzmann
//! C3-BFS proviso).
//!
//! Exploits SROA-flattened `State` subfields (especially disjoint `any Trait` components) to find
//! invisible, independent ample sets of top-level `next` arms.
//!
//! For an invisible candidate arm subset `A ⊂ Arms` (C2: writes no field read by invariants,
//! constraints, or terminal predicates, and cannot raise a runtime error), let `B ⊆ Arms \ A` be
//! the closure of all arms outside `A` that statically depend on `A` or can write a field read by
//! `B`:
//! - If `B` is empty, Peled's C1 holds unconditionally at every state.
//! - If `B` is non-empty and `A ∪ B ⊂ Arms`, Peled's C1 holds at any state `s` where every arm in
//!   `B` is disabled (produces no successors and no runtime errors).
//!
//! At runtime in BFS (`search.rs`), a candidate is taken at state `s` iff:
//! - C0: `A` produces at least one in-model successor from `s`,
//! - C1: `B` (if non-empty) is disabled at `s`,
//! - C2: holds statically,
//! - C3-BFS: every successor in `A(s)` is strictly new (not `s` and not already in `SeenSet`),
//!   preventing the ignoring problem along any cycle.
//!
//! Otherwise, the search falls back to full expansion of `next(s)`.

use std::collections::HashSet;

use spock_ir::{
    ActionId, BinOp, Builtin, Domain, Expr, ExprKind, FnId, LocalId, PathStep, Program, Step, Ty,
    Type, TypeDefKind, TypeId, UnOp,
};

/// Maximum number of ample candidates compiled for a model.
const MAX_CANDIDATES: usize = 8;

/// One static ample-set candidate compiled into `Compiled::por_candidates`.
#[derive(Debug, Clone)]
pub(crate) struct PorStepPlan {
    /// Action whose `locals` scope owns `ample` and `guard_disabled`.
    pub owner: ActionId,
    /// The ample subset `A` (`Step::Any` or a single arm).
    pub ample: Step,
    /// Optional `B` closure that must be disabled at runtime for Peled C1 to hold.
    pub guard_disabled: Option<Step>,
}

/// Computes static ample-set candidates for `program`. Returns an empty `Vec` if POR is
/// inapplicable (liveness, fairness, step properties/constraints, symmetry, view, probability,
/// >64 state fields, or no valid ample subset).
pub(crate) fn plan(program: &Program) -> Vec<PorStepPlan> {
    let m = &program.model;
    if !m.properties.is_empty()
        || !m.fairness.is_empty()
        || !m.step_properties.is_empty()
        || !m.step_constraints.is_empty()
        || m.view.is_some()
        || !m.symmetry.is_empty()
        || program.probability_model().unwrap_or(true)
    {
        return Vec::new();
    }

    let Some(state_ty) = program.actions[m.next.index()].locals.first().map(|l| l.ty) else {
        return Vec::new();
    };
    let state_ty_id = match program.ty(state_ty) {
        Type::Def(id) => *id,
        _ => return Vec::new(),
    };
    let (nfields, ghost_mask) = match &program.types[state_ty_id.index()].kind {
        TypeDefKind::Struct(fs) if !fs.is_empty() && fs.len() <= 64 => {
            let mut gmask = 0u64;
            for (idx, f) in fs.iter().enumerate() {
                if f.is_ghost() {
                    gmask |= 1u64 << idx;
                }
            }
            (fs.len(), gmask)
        }
        _ => return Vec::new(),
    };

    // Unwrap a single tail-call wrapper in `next` if `next` just calls one helper action on `self`.
    let (owner, arms) = extract_top_arms(program, m.next);
    if arms.len() < 2 {
        return Vec::new();
    }

    let analyzer = MaskAnalyzer { p: program, state_ty, state_ty_id, nfields };

    // Observable reads: all fields read by invariants, inductive invariants, constraints, terminal.
    let mut obs_reads = 0u64;
    for &fid in m.invariants.iter().chain(&m.inductive).chain(&m.constraints).chain(&m.terminal) {
        obs_reads |= analyzer.fn_reads(fid);
    }

    // Per-arm (reads, writes, can_error, invisible).
    let mut reads = Vec::with_capacity(arms.len());
    let mut writes = Vec::with_capacity(arms.len());
    let mut can_error = Vec::with_capacity(arms.len());
    let mut invisible = Vec::with_capacity(arms.len());
    let state_locals: HashSet<LocalId> = [LocalId(0)].into_iter().collect();
    for arm in &arms {
        let mut r = 0u64;
        let mut w = 0u64;
        let mut can_err = false;
        let mut seen_a = HashSet::new();
        analyzer.step_rw(arm, &state_locals, &mut r, &mut w, &mut can_err, &mut seen_a);
        // can_err covers evaluation (including ToNat). Declared field bounds are
        // checked on emitted states, not on intermediate action results.
        let inv = (w & obs_reads) == 0 && !can_err && w != 0;
        reads.push(r);
        writes.push(w);
        can_error.push(can_err);
        invisible.push(inv);
    }

    let k = arms.len();
    let dep = |i: usize, j: usize| -> bool {
        (writes[i] & reads[j]) != 0 || (reads[i] & writes[j]) != 0 || (writes[i] & writes[j]) != 0
    };

    let mut unconditional = Vec::new();
    let mut guarded = Vec::new();
    let mut seen_sets: HashSet<Vec<usize>> = HashSet::new();

    // 1. Single-arm candidates (both unconditional B=∅ and disabled-dependent B≠∅).
    for i in 0..k {
        if !invisible[i] {
            continue;
        }
        // Compute B = EnableClosure(Dep({i})) ⊆ Arms \ {i}.
        let mut b = vec![false; k];
        for (j, slot) in b.iter_mut().enumerate().take(k) {
            if j != i && dep(i, j) {
                *slot = true;
            }
        }
        loop {
            let mut b_reads = 0u64;
            for (j, &in_b) in b.iter().enumerate() {
                if in_b {
                    // Non-interference (`ghost.rs`): `#field` ghost fields cannot affect boolean
                    // guard enablement, EXCEPT an arm that can raise a runtime error (e.g.
                    // `1 / self.#d` before a later `require false`) depends on the ghost fields
                    // it reads for error behavior. Preserve ghost reads for error-capable arms.
                    b_reads |= if can_error[j] { reads[j] } else { reads[j] & !ghost_mask };
                }
            }
            let mut grew = false;
            for j in 0..k {
                if j != i && !b[j] && (writes[j] & b_reads) != 0 {
                    b[j] = true;
                    grew = true;
                }
            }
            if !grew {
                break;
            }
        }
        let b_indices: Vec<usize> = (0..k).filter(|&j| b[j]).collect();
        // Only useful if there is at least one arm outside `{i} ∪ B` that POR skips!
        if b_indices.len() + 1 >= k {
            continue;
        }
        seen_sets.insert(vec![i]);
        let guard_disabled = if b_indices.is_empty() {
            None
        } else if b_indices.len() == 1 {
            Some(arms[b_indices[0]].clone())
        } else {
            Some(Step::Any(b_indices.iter().map(|&j| arms[j].clone()).collect()))
        };
        let plan = PorStepPlan { owner, ample: arms[i].clone(), guard_disabled };
        if b_indices.is_empty() {
            unconditional.push(plan);
        } else {
            guarded.push((b_indices.len(), plan));
        }
    }

    // 2. Connected components of size 2..k where all arms are invisible (unconditional C1+C2).
    let mut visited = vec![false; k];
    for start in 0..k {
        if visited[start] {
            continue;
        }
        let mut comp = Vec::new();
        let mut stack = vec![start];
        visited[start] = true;
        while let Some(u) = stack.pop() {
            comp.push(u);
            for (v, seen_v) in visited.iter_mut().enumerate().take(k) {
                if !*seen_v && dep(u, v) {
                    *seen_v = true;
                    stack.push(v);
                }
            }
        }
        comp.sort_unstable();
        if comp.len() >= 2
            && comp.len() < k
            && comp.iter().all(|&i| invisible[i])
            && seen_sets.insert(comp.clone())
        {
            let ample = Step::Any(comp.iter().map(|&i| arms[i].clone()).collect());
            unconditional.push(PorStepPlan { owner, ample, guard_disabled: None });
        }
    }

    // Prefer unconditional candidates (zero runtime disable-check cost), then smallest guard set.
    guarded.sort_by_key(|(blen, _)| *blen);
    let mut plans = unconditional;
    plans.extend(guarded.into_iter().map(|(_, p)| p));
    plans.truncate(MAX_CANDIDATES);
    plans
}

fn extract_top_arms(p: &Program, mut action: ActionId) -> (ActionId, Vec<Step>) {
    let mut visited = HashSet::new();
    loop {
        if !visited.insert(action) {
            return (action, Vec::new());
        }
        let body = &p.actions[action.index()].body;
        if let Step::Bind { action: callee, args, local, then } = body
            && args.len() == 1
            && matches!(args[0].kind, ExprKind::Local(LocalId(0)))
            && matches!(then.as_ref(), Step::Yield(Expr { kind: ExprKind::Local(l), .. }) if l == local)
        {
            action = *callee;
            continue;
        }
        let mut arms = Vec::new();
        flatten_any(body, &mut arms);
        return (action, arms);
    }
}

fn flatten_any(step: &Step, out: &mut Vec<Step>) {
    match step {
        Step::Any(bs) => {
            for b in bs {
                flatten_any(b, out);
            }
        }
        other => out.push(other.clone()),
    }
}

struct MaskAnalyzer<'p> {
    p: &'p Program,
    state_ty: Ty,
    state_ty_id: TypeId,
    nfields: usize,
}

impl<'p> MaskAnalyzer<'p> {
    fn all_mask(&self) -> u64 {
        if self.nfields >= 64 { u64::MAX } else { (1u64 << self.nfields) - 1 }
    }

    fn fn_reads(&self, fid: FnId) -> u64 {
        let mut seen = HashSet::new();
        let f = &self.p.fns[fid.index()];
        let sl: HashSet<LocalId> = (0..f.params as usize)
            .filter(|&i| f.locals[i].ty == self.state_ty)
            .map(|i| LocalId(i as u32))
            .collect();
        let mut r = 0u64;
        let mut err = false;
        self.expr_reads(&f.body, &sl, &mut r, &mut err, &mut seen);
        r
    }

    fn expr_reads(
        &self,
        expr: &Expr,
        state_locals: &HashSet<LocalId>,
        reads: &mut u64,
        can_err: &mut bool,
        seen_fns: &mut HashSet<(FnId, Vec<u32>)>,
    ) {
        match &expr.kind {
            ExprKind::Field(base, idx) if base.ty == self.state_ty => {
                if matches!(base.kind, ExprKind::Local(l) if state_locals.contains(&l)) {
                    *reads |= 1u64 << (*idx as usize).min(63);
                } else {
                    *reads |= self.all_mask();
                    self.expr_reads(base, state_locals, reads, can_err, seen_fns);
                }
            }
            ExprKind::Local(l) if state_locals.contains(l) => {
                *reads |= self.all_mask();
            }
            ExprKind::Call(fid, args) => {
                let callee = &self.p.fns[fid.index()];
                if callee.recursive {
                    *can_err = true;
                }
                let mut csl = HashSet::new();
                for (i, a) in args.iter().enumerate() {
                    if a.ty == self.state_ty {
                        if matches!(a.kind, ExprKind::Local(l) if state_locals.contains(&l)) {
                            csl.insert(LocalId(i as u32));
                        } else {
                            *reads |= self.all_mask();
                            self.expr_reads(a, state_locals, reads, can_err, seen_fns);
                        }
                    } else {
                        self.expr_reads(a, state_locals, reads, can_err, seen_fns);
                    }
                }
                let mut key_locals: Vec<u32> = csl.iter().map(|l| l.0).collect();
                key_locals.sort_unstable();
                if seen_fns.insert((*fid, key_locals)) {
                    self.expr_reads(&callee.body, &csl, reads, can_err, seen_fns);
                }
            }
            ExprKind::Enabled(..) => {
                *reads |= self.all_mask();
                *can_err = true;
            }
            ExprKind::Let { local, value, body } => {
                if value.ty == self.state_ty {
                    if matches!(value.kind, ExprKind::Local(l) if state_locals.contains(&l)) {
                        let mut next = state_locals.clone();
                        next.insert(*local);
                        self.expr_reads(body, &next, reads, can_err, seen_fns);
                    } else {
                        *reads |= self.all_mask();
                        self.expr_reads(value, state_locals, reads, can_err, seen_fns);
                        if state_locals.contains(local) {
                            let mut next = state_locals.clone();
                            next.remove(local);
                            self.expr_reads(body, &next, reads, can_err, seen_fns);
                        } else {
                            self.expr_reads(body, state_locals, reads, can_err, seen_fns);
                        }
                    }
                } else {
                    self.expr_reads(value, state_locals, reads, can_err, seen_fns);
                    if state_locals.contains(local) {
                        let mut next = state_locals.clone();
                        next.remove(local);
                        self.expr_reads(body, &next, reads, can_err, seen_fns);
                    } else {
                        self.expr_reads(body, state_locals, reads, can_err, seen_fns);
                    }
                }
            }
            ExprKind::Const(cid) => {
                if let Some(val) = &self.p.consts[cid.index()].value {
                    let empty = HashSet::new();
                    self.expr_reads(val, &empty, reads, can_err, seen_fns);
                }
            }
            ExprKind::Bool(_)
            | ExprKind::Int(_)
            | ExprKind::Atom(_, _)
            | ExprKind::Local(_)
            | ExprKind::BitVec(_)
            | ExprKind::Float(_)
            | ExprKind::Rational(_)
            | ExprKind::Char(_)
            | ExprKind::Str(_) => {}
            ExprKind::Unary(op, e) => {
                if matches!(op, UnOp::Neg) && !self.is_small_int(e, state_locals) {
                    *can_err = true;
                }
                self.expr_reads(e, state_locals, reads, can_err, seen_fns);
            }
            ExprKind::Field(e, _) | ExprKind::Component(e, _) => {
                self.expr_reads(e, state_locals, reads, can_err, seen_fns);
            }
            ExprKind::Binary(op, a, b) => {
                match op {
                    BinOp::Div | BinOp::Rem => *can_err = true,
                    BinOp::Add | BinOp::Sub | BinOp::Mul
                        if !self.is_small_int(a, state_locals)
                            || !self.is_small_int(b, state_locals) =>
                    {
                        *can_err = true;
                    }
                    _ => {}
                }
                self.expr_reads(a, state_locals, reads, can_err, seen_fns);
                self.expr_reads(b, state_locals, reads, can_err, seen_fns);
            }
            ExprKind::Index(a, b) => {
                *can_err = true;
                self.expr_reads(a, state_locals, reads, can_err, seen_fns);
                self.expr_reads(b, state_locals, reads, can_err, seen_fns);
            }
            ExprKind::Builtin(b, es) => {
                if matches!(
                    b,
                    Builtin::Head
                        | Builtin::Tail
                        | Builtin::Slice
                        | Builtin::Min
                        | Builtin::Max
                        | Builtin::ToNat
                        | Builtin::RangeSet
                        | Builtin::RangeSetExcl
                        | Builtin::Subsets
                        | Builtin::Maps
                        | Builtin::BitVec(_)
                        | Builtin::Float(spock_ir::float::FloatOp::ToInt)
                        | Builtin::Text(spock_ir::TextOp::StrIndex | spock_ir::TextOp::StrSlice)
                        | Builtin::Rational(
                            spock_ir::RationalOp::New
                                | spock_ir::RationalOp::Add
                                | spock_ir::RationalOp::Sub
                                | spock_ir::RationalOp::Mul
                                | spock_ir::RationalOp::Div
                                | spock_ir::RationalOp::Neg
                                | spock_ir::RationalOp::Abs
                                | spock_ir::RationalOp::Ceil
                                | spock_ir::RationalOp::Round,
                        )
                ) {
                    *can_err = true;
                }
                for e in es {
                    self.expr_reads(e, state_locals, reads, can_err, seen_fns);
                }
            }
            ExprKind::Tuple(es)
            | ExprKind::Set(es)
            | ExprKind::Seq(es)
            | ExprKind::Struct(_, es)
            | ExprKind::Ctor(_, _, es) => {
                for e in es {
                    self.expr_reads(e, state_locals, reads, can_err, seen_fns);
                }
            }
            ExprKind::If { cond, then, otherwise } => {
                self.expr_reads(cond, state_locals, reads, can_err, seen_fns);
                self.expr_reads(then, state_locals, reads, can_err, seen_fns);
                self.expr_reads(otherwise, state_locals, reads, can_err, seen_fns);
            }
            ExprKind::Match { scrutinee, arms } => {
                self.expr_reads(scrutinee, state_locals, reads, can_err, seen_fns);
                for (_, b) in arms {
                    self.expr_reads(b, state_locals, reads, can_err, seen_fns);
                }
            }
            ExprKind::Map(ps) => {
                *can_err = true;
                for (k, v) in ps {
                    self.expr_reads(k, state_locals, reads, can_err, seen_fns);
                    self.expr_reads(v, state_locals, reads, can_err, seen_fns);
                }
            }
            ExprKind::Update { base, updates } => {
                self.expr_reads(base, state_locals, reads, can_err, seen_fns);
                for (path, v) in updates {
                    for ps in path {
                        if let PathStep::Index(ix) = ps {
                            *can_err = true;
                            self.expr_reads(ix, state_locals, reads, can_err, seen_fns);
                        }
                    }
                    self.expr_reads(v, state_locals, reads, can_err, seen_fns);
                }
            }
            ExprKind::Quant { binders, body, .. } => {
                for (_, d) in binders {
                    if let Domain::Set(e) = d {
                        self.expr_reads(e, state_locals, reads, can_err, seen_fns);
                    }
                }
                self.expr_reads(body, state_locals, reads, can_err, seen_fns);
            }
            ExprKind::Choose { domain, body, .. } => {
                *can_err = true;
                if let Domain::Set(e) = &**domain {
                    self.expr_reads(e, state_locals, reads, can_err, seen_fns);
                }
                self.expr_reads(body, state_locals, reads, can_err, seen_fns);
            }
            ExprKind::SetOf { binders, filter, value } => {
                for (_, d) in binders {
                    if let Domain::Set(e) = d {
                        self.expr_reads(e, state_locals, reads, can_err, seen_fns);
                    }
                }
                if let Some(f) = filter {
                    self.expr_reads(f, state_locals, reads, can_err, seen_fns);
                }
                self.expr_reads(value, state_locals, reads, can_err, seen_fns);
            }
            ExprKind::MapOf { domain, value, .. } => {
                if let Domain::Set(e) = &**domain {
                    self.expr_reads(e, state_locals, reads, can_err, seen_fns);
                }
                self.expr_reads(value, state_locals, reads, can_err, seen_fns);
            }
        }
    }

    fn step_rw(
        &self,
        step: &Step,
        state_locals: &HashSet<LocalId>,
        reads: &mut u64,
        writes: &mut u64,
        can_err: &mut bool,
        seen_actions: &mut HashSet<ActionId>,
    ) {
        let mut seen_fns = HashSet::new();
        match step {
            Step::Stop => {}
            Step::Yield(e) => {
                self.yield_rw(e, state_locals, reads, writes, can_err, &mut seen_fns);
            }
            Step::Let { local, value, then } => {
                if value.ty == self.state_ty {
                    if matches!(value.kind, ExprKind::Local(l) if state_locals.contains(&l)) {
                        let mut next = state_locals.clone();
                        next.insert(*local);
                        self.step_rw(then, &next, reads, writes, can_err, seen_actions);
                    } else {
                        *reads |= self.all_mask();
                        *writes |= self.all_mask();
                        *can_err = true;
                    }
                    return;
                }
                self.expr_reads(value, state_locals, reads, can_err, &mut seen_fns);
                self.step_rw(then, state_locals, reads, writes, can_err, seen_actions);
            }
            Step::OneOf { domain, then, .. } => {
                if let Domain::Set(e) = domain {
                    self.expr_reads(e, state_locals, reads, can_err, &mut seen_fns);
                }
                self.step_rw(then, state_locals, reads, writes, can_err, seen_actions);
            }
            Step::Random { .. } => {
                *reads |= self.all_mask();
                *writes |= self.all_mask();
                *can_err = true;
            }
            Step::Any(bs) => {
                for b in bs {
                    self.step_rw(b, state_locals, reads, writes, can_err, seen_actions);
                }
            }
            Step::If { cond, then, otherwise } => {
                self.expr_reads(cond, state_locals, reads, can_err, &mut seen_fns);
                self.step_rw(then, state_locals, reads, writes, can_err, seen_actions);
                self.step_rw(otherwise, state_locals, reads, writes, can_err, seen_actions);
            }
            Step::Match { scrutinee, arms } => {
                self.expr_reads(scrutinee, state_locals, reads, can_err, &mut seen_fns);
                for (_, b) in arms {
                    self.step_rw(b, state_locals, reads, writes, can_err, seen_actions);
                }
            }
            Step::Bind { action, args, local, then } => {
                let mut callee_sl = HashSet::new();
                for (i, a) in args.iter().enumerate() {
                    if a.ty == self.state_ty {
                        if matches!(a.kind, ExprKind::Local(l) if state_locals.contains(&l)) {
                            callee_sl.insert(LocalId(i as u32));
                        } else {
                            *reads |= self.all_mask();
                            *writes |= self.all_mask();
                            *can_err = true;
                        }
                    } else {
                        self.expr_reads(a, state_locals, reads, can_err, &mut seen_fns);
                    }
                }
                if seen_actions.insert(*action) {
                    self.step_rw(
                        &self.p.actions[action.index()].body,
                        &callee_sl,
                        reads,
                        writes,
                        can_err,
                        seen_actions,
                    );
                }
                let is_tail = matches!(
                    then.as_ref(),
                    Step::Yield(Expr { kind: ExprKind::Local(l), .. }) if l == local
                );
                if !is_tail {
                    self.step_rw(then, state_locals, reads, writes, can_err, seen_actions);
                }
            }
        }
    }

    fn yield_rw(
        &self,
        expr: &Expr,
        state_locals: &HashSet<LocalId>,
        reads: &mut u64,
        writes: &mut u64,
        can_err: &mut bool,
        seen_fns: &mut HashSet<(FnId, Vec<u32>)>,
    ) {
        if expr.ty != self.state_ty {
            self.expr_reads(expr, state_locals, reads, can_err, seen_fns);
            return;
        }
        match &expr.kind {
            ExprKind::Local(l) if state_locals.contains(l) => {}
            ExprKind::Struct(id, fields) if *id == self.state_ty_id => {
                for (i, val) in fields.iter().enumerate() {
                    let is_id = matches!(&val.kind, ExprKind::Field(base, f)
                        if *f as usize == i
                        && base.ty == self.state_ty
                        && matches!(base.kind, ExprKind::Local(l) if state_locals.contains(&l)));
                    if !is_id {
                        *writes |= 1u64 << i.min(63);
                        self.expr_reads(val, state_locals, reads, can_err, seen_fns);
                    }
                }
            }
            ExprKind::Update { base, updates } if base.ty == self.state_ty => {
                if !matches!(base.kind, ExprKind::Local(l) if state_locals.contains(&l)) {
                    self.yield_rw(base, state_locals, reads, writes, can_err, seen_fns);
                }
                for (path, val) in updates {
                    match path.as_slice() {
                        [PathStep::Field(idx)] => {
                            let i = *idx as usize;
                            let is_id = matches!(&val.kind, ExprKind::Field(b, f)
                                if *f as usize == i
                                && b.ty == self.state_ty
                                && matches!(b.kind, ExprKind::Local(l) if state_locals.contains(&l)));
                            if !is_id {
                                *writes |= 1u64 << i.min(63);
                                self.expr_reads(val, state_locals, reads, can_err, seen_fns);
                            }
                        }
                        [PathStep::Field(idx), rest @ ..] => {
                            let i = *idx as usize;
                            *reads |= 1u64 << i.min(63);
                            *writes |= 1u64 << i.min(63);
                            for ps in rest {
                                if let PathStep::Index(ix) = ps {
                                    // The update itself can fail even if computing the index
                                    // cannot. Keep ghost reads in the enabling closure.
                                    *can_err = true;
                                    self.expr_reads(ix, state_locals, reads, can_err, seen_fns);
                                }
                            }
                            self.expr_reads(val, state_locals, reads, can_err, seen_fns);
                        }
                        _ => {
                            *reads |= self.all_mask();
                            *writes |= self.all_mask();
                            *can_err = true;
                        }
                    }
                }
            }
            ExprKind::If { cond, then, otherwise } => {
                self.expr_reads(cond, state_locals, reads, can_err, seen_fns);
                self.yield_rw(then, state_locals, reads, writes, can_err, seen_fns);
                self.yield_rw(otherwise, state_locals, reads, writes, can_err, seen_fns);
            }
            ExprKind::Let { local, value, body } => {
                if value.ty == self.state_ty {
                    if matches!(value.kind, ExprKind::Local(l) if state_locals.contains(&l)) {
                        let mut next = state_locals.clone();
                        next.insert(*local);
                        self.yield_rw(body, &next, reads, writes, can_err, seen_fns);
                    } else {
                        *reads |= self.all_mask();
                        *writes |= self.all_mask();
                        *can_err = true;
                    }
                } else {
                    self.expr_reads(value, state_locals, reads, can_err, seen_fns);
                    if state_locals.contains(local) {
                        let mut next = state_locals.clone();
                        next.remove(local);
                        self.yield_rw(body, &next, reads, writes, can_err, seen_fns);
                    } else {
                        self.yield_rw(body, state_locals, reads, writes, can_err, seen_fns);
                    }
                }
            }
            _ => {
                *reads |= self.all_mask();
                *writes |= self.all_mask();
                *can_err = true;
            }
        }
    }

    /// Returns `true` iff `e` is statically guaranteed to evaluate to an integer with
    /// `|v| <= 1_000_000`.
    ///
    /// Only literal constants and direct field accesses on a verified `State` parameter
    /// (`self.f`) are trusted; arbitrary `Range`-typed expressions (unchecked function
    /// parameters, freshly constructed `State { .. }`, or updated `State { ..self, .. }`) have
    /// NOT been range-checked.
    fn is_small_int(&self, e: &Expr, state_locals: &HashSet<LocalId>) -> bool {
        match &e.kind {
            ExprKind::Int(v) => v.unsigned_abs() <= 1_000_000,
            ExprKind::Const(id) => {
                const_int(self.p, *id).is_some_and(|v| v.unsigned_abs() <= 1_000_000)
            }
            ExprKind::Unary(UnOp::Neg, inner) => self.is_small_int(inner, state_locals),
            ExprKind::Field(base, idx)
                if base.ty == self.state_ty
                    && matches!(base.kind, ExprKind::Local(l) if state_locals.contains(&l)) =>
            {
                let TypeDefKind::Struct(fs) = &self.p.types[self.state_ty_id.index()].kind else {
                    return false;
                };
                let Some(f) = fs.get(*idx as usize) else {
                    return false;
                };
                match self.p.ty(f.ty) {
                    Type::Range { lo, hi } => matches!(
                        (const_int(self.p, *lo), const_int(self.p, *hi)),
                        (Some(a), Some(b))
                            if a.unsigned_abs() <= 1_000_000 && b.unsigned_abs() <= 1_000_000
                    ),
                    _ => false,
                }
            }
            _ => false,
        }
    }
}

fn const_int(p: &Program, id: spock_ir::ConstId) -> Option<i64> {
    let val = p.consts[id.index()].value.as_ref()?;
    match &val.kind {
        ExprKind::Int(v) => Some(*v),
        ExprKind::Unary(UnOp::Neg, inner) => match inner.kind {
            ExprKind::Int(v) => v.checked_neg(),
            _ => None,
        },
        ExprKind::Const(other) => const_int(p, *other),
        _ => None,
    }
}
