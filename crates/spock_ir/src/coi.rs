//! Cone-of-Influence (COI) dead-field projection over `State` (exact safety & deadlock
//! bisimulation).
//!
//! After SROA flattens opaque `any Trait` structs into top-level `State` fields, diagnostic or
//! write-only trait subfields (such as `dropped`, `flushes`, or `retries`) become plain `State`
//! fields. When a field is never observed by any invariant, constraint, terminal predicate,
//! control-flow guard, nondeterministic domain, or live field write—and every write to it is
//! statically error-free and within its declared type bounds—projecting it out of `State` yields
//! an exact bisimulation for safety invariants and deadlocks.

use std::collections::{HashMap, HashSet};

use crate::{
    Action, ActionId, BinOp, Builtin, Domain, Expr, ExprKind, FnId, Function, LocalId, PathStep,
    Pattern, Program, Step, Ty, Type, TypeDefKind, TypeId, UnOp,
};

/// Result of projecting dead `State` fields out of a [`Program`].
#[derive(Debug, Clone)]
pub struct CoiProgram {
    pub program: Program,
    /// Indices of the retained (live) fields in the original `State` struct, in order.
    pub live_fields: Vec<usize>,
    /// Names of the eliminated (dead) fields in the original `State` struct.
    pub dead_fields: Vec<String>,
}

/// Computes the cone of influence of `program` and projects out provably dead `State` fields.
///
/// On pure safety + deadlock models, any provably dead field may be projected out.
/// On liveness / fairness / symmetry models, non-ghost fields stay pinned live while provably
/// dead `#field` ghost fields (not read by any invariant, temporal formula, or fairness spec,
/// and never the sole modified field of a transition when temporal/fairness formulas exist)
/// are still projected out when fairness refers only to the model's own Next action.
pub fn project_dead_fields(program: &Program) -> Option<CoiProgram> {
    let m = &program.model;
    if !m.step_properties.is_empty()
        || !m.step_constraints.is_empty()
        || m.view.is_some()
        || program.probability_model().unwrap_or(true)
    {
        return None;
    }

    // A fair action can be enabled even when Next cannot take it. If its
    // output differs from a Next successor only in a ghost field, projecting
    // that field would create a false fair step. Ghost erasure needs every
    // fair action to be included in Next (Ghost.lean, hA_sub).
    if m.fairness.iter().any(|fair| fair.action != m.next) {
        return None;
    }

    let state_ty = program.actions[m.next.index()].locals.first()?.ty;
    let state_ty_id = match program.ty(state_ty) {
        Type::Def(id) => *id,
        _ => return None,
    };
    let state_fields = match &program.types[state_ty_id.index()].kind {
        TypeDefKind::Struct(fs) if fs.len() > 1 => fs,
        _ => return None,
    };
    let nfields = state_fields.len();

    let has_temporal_or_sym =
        !m.properties.is_empty() || !m.fairness.is_empty() || !m.symmetry.is_empty();
    let ghost_only = if has_temporal_or_sym {
        if !state_fields.iter().any(|f| f.is_ghost()) {
            return None;
        }
        // Only allow ghost-only COI on plain LTL state properties (no Branch/Past/Step/Prob).
        if !m.properties.iter().all(|p| temporal_is_state_only(&p.formula)) {
            return None;
        }
        true
    } else {
        false
    };

    let field_ranges: Vec<Option<(i64, i64)>> =
        state_fields.iter().map(|f| range_bounds(program, f.ty)).collect();

    let mut analyzer = CoiAnalyzer {
        p: program,
        state_ty,
        state_ty_id,
        field_ranges,
        local_ranges: HashMap::new(),
        safe_locals: HashSet::new(),
        live: vec![false; nfields],
        changed: false,
    };

    if ghost_only {
        // Pin every non-ghost field live so the observable transition graph, symmetry orbits,
        // and non-ghost stuttering behavior are preserved 1:1.
        for (i, f) in state_fields.iter().enumerate() {
            if !f.is_ghost() {
                analyzer.mark_live(i);
            }
        }
        // Seed any ghost field read by temporal predicates or fairness views.
        for prop in &m.properties {
            analyzer.mark_temporal_reads(&prop.formula);
        }
        for fair in &m.fairness {
            if let Some(changes) = fair.changes {
                analyzer.mark_fn_reads_all_live(changes);
            }
            analyzer.seed_action_hazards(fair.action);
        }
        // If temporal or fairness formulas are present, a yield that modifies ONLY ghost
        // fields could distinguish stuttering vs non-stuttering steps: mark such ghost
        // fields live so erasing dead `#field`s never creates new stuttering loops.
        if !m.properties.is_empty() || !m.fairness.is_empty() {
            analyzer.mark_ghost_only_stutter_writes(m.next, state_fields);
            for fair in &m.fairness {
                analyzer.mark_ghost_only_stutter_writes(fair.action, state_fields);
            }
        }
    }

    // 1. Seed LIVE from all directly observable model predicates.
    for &inv in m.invariants.iter().chain(&m.inductive) {
        analyzer.mark_fn_reads_all_live(inv);
    }
    for &con in &m.constraints {
        analyzer.mark_fn_reads_all_live(con);
    }
    if let Some(term) = m.terminal {
        analyzer.mark_fn_reads_all_live(term);
    }
    for &assump in &m.assumptions {
        analyzer.mark_fn_reads_all_live(assump);
    }

    // 2. Seed LIVE from unsafe/fallible writes, control-flow guards with Stop/OneOf/Random,
    //    and any escaping whole-State uses across `init` and `next`.
    analyzer.seed_action_hazards(m.init);
    analyzer.seed_action_hazards(m.next);

    // 2b. Whole-program audit across all reachable functions, actions, constants, temporal
    //     formulas, and fairness specs for:
    //     - Issue #83: fallible field expressions inside ANY `State` literal or update
    //       (even non-yielded ones in guards, lets, collections, or helpers without a State param)
    //     - Issue #84: any whole-`State` observation (equality, comparison, Set membership,
    //       Map key/value, container/tuple/variant/struct storage, typed domain enumeration, etc.)
    analyzer.audit_reachable_program();

    // 3. Backward data-flow & control-flow fixpoint.
    if !analyzer.all_live() {
        loop {
            analyzer.changed = false;
            let mut seen = HashSet::new();
            analyzer.propagate_action(m.init, &mut seen);
            seen.clear();
            analyzer.propagate_action(m.next, &mut seen);
            if ghost_only {
                for fair in &m.fairness {
                    seen.clear();
                    analyzer.propagate_action(fair.action, &mut seen);
                }
            }
            if !analyzer.changed || analyzer.all_live() {
                break;
            }
        }
    }

    let live_fields: Vec<usize> =
        analyzer.live.iter().enumerate().filter_map(|(i, &b)| b.then_some(i)).collect();
    if live_fields.is_empty() || live_fields.len() == nfields {
        return None;
    }

    let dead_fields: Vec<String> = state_fields
        .iter()
        .enumerate()
        .filter_map(|(i, f)| (!analyzer.live[i]).then_some(f.name.clone()))
        .collect();

    let mut old_to_new: Vec<Option<usize>> = vec![None; nfields];
    for (new_idx, &old_idx) in live_fields.iter().enumerate() {
        old_to_new[old_idx] = Some(new_idx);
    }

    let projected = rewrite_program(program, state_ty, state_ty_id, &live_fields, &old_to_new)?;
    Some(CoiProgram { program: projected, live_fields, dead_fields })
}

fn const_int(p: &Program, id: crate::ConstId) -> Option<i64> {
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

fn range_bounds(p: &Program, ty: Ty) -> Option<(i64, i64)> {
    match p.ty(ty) {
        Type::Range { lo, hi } => Some((const_int(p, *lo)?, const_int(p, *hi)?)),
        _ => None,
    }
}

struct CoiAnalyzer<'p> {
    p: &'p Program,
    state_ty: Ty,
    state_ty_id: TypeId,
    field_ranges: Vec<Option<(i64, i64)>>,
    local_ranges: HashMap<LocalId, (i64, i64)>,
    safe_locals: HashSet<LocalId>,
    live: Vec<bool>,
    changed: bool,
}

impl<'p> CoiAnalyzer<'p> {
    fn mark_live(&mut self, idx: usize) {
        if let Some(slot) = self.live.get_mut(idx)
            && !*slot
        {
            *slot = true;
            self.changed = true;
        }
    }

    fn mark_all_live(&mut self) {
        for i in 0..self.live.len() {
            self.mark_live(i);
        }
    }

    fn all_live(&self) -> bool {
        self.live.iter().all(|&b| b)
    }

    fn expr_can_fail(&self, expr: &Expr, state_locals: &HashSet<LocalId>) -> bool {
        expr_can_fail(self.p, expr, self.state_ty, self.state_ty_id, state_locals)
    }

    fn audit_reachable_program(&mut self) {
        let (reach_fns, reach_actions) = reachable_items(self.p);
        let empty = HashSet::new();

        // Constants are not rewritten by `rewrite_program`; any `State` type or construction
        // inside a constant pins all fields live.
        for c in &self.p.consts {
            if self.all_live() {
                return;
            }
            if ty_contains_state(self.p, c.ty, self.state_ty_id) {
                self.mark_all_live();
                return;
            }
            if let Some(val) = &c.value {
                if expr_mentions_state_type(self.p, val, self.state_ty_id) {
                    self.mark_all_live();
                    return;
                }
                self.audit_expr(val, &empty);
            }
        }

        // Fairness arguments and temporal expressions are not rewritten by `rewrite_program`.
        for fair in &self.p.model.fairness {
            for arg in &fair.args {
                if self.all_live() {
                    return;
                }
                if expr_mentions_state_type(self.p, arg, self.state_ty_id) {
                    self.mark_all_live();
                    return;
                }
                self.audit_expr(arg, &empty);
            }
        }
        for prop in &self.p.model.properties {
            if self.all_live() {
                return;
            }
            self.audit_temporal(&prop.formula);
        }

        for fid in reach_fns {
            if self.all_live() {
                return;
            }
            let f = &self.p.fns[fid.index()];
            // A reachable function returning `State` (or a compound type containing `State`),
            // or taking a compound type containing `State`, may observe/store whole `State`.
            if ty_contains_state(self.p, f.ret, self.state_ty_id) {
                self.mark_all_live();
                return;
            }
            for param in f.locals.iter().take(f.params as usize) {
                let pty = param.ty;
                if pty != self.state_ty && ty_contains_state(self.p, pty, self.state_ty_id) {
                    self.mark_all_live();
                    return;
                }
            }
            let state_locals = state_param_locals(f, self.state_ty);
            self.audit_expr(&f.body, &state_locals);
        }

        for aid in reach_actions {
            if self.all_live() {
                return;
            }
            let act = &self.p.actions[aid.index()];
            for param in act.locals.iter().take(act.params as usize) {
                let pty = param.ty;
                if pty != self.state_ty && ty_contains_state(self.p, pty, self.state_ty_id) {
                    self.mark_all_live();
                    return;
                }
            }
            let state_locals = state_action_locals(act, self.state_ty);
            self.audit_step(&act.body, &state_locals);
        }
    }

    fn audit_temporal(&mut self, t: &crate::Temporal) {
        use crate::Temporal as T;
        if self.all_live() {
            return;
        }
        let empty = HashSet::new();
        match t {
            T::State(_, args) => {
                for a in args {
                    if expr_mentions_state_type(self.p, a, self.state_ty_id) {
                        self.mark_all_live();
                        return;
                    }
                    self.audit_expr(a, &empty);
                }
            }
            T::Not(a) | T::Always(a) | T::Eventually(a) => self.audit_temporal(a),
            T::All(_, dom, a) | T::Any(_, dom, a) => {
                match dom {
                    Domain::Type(ty) if ty_contains_state(self.p, *ty, self.state_ty_id) => {
                        self.mark_all_live();
                        return;
                    }
                    Domain::Set(e) if expr_mentions_state_type(self.p, e, self.state_ty_id) => {
                        self.mark_all_live();
                        return;
                    }
                    Domain::Set(e) => self.audit_expr(e, &empty),
                    Domain::Type(_) => {}
                }
                self.audit_temporal(a);
            }
            T::And(xs) | T::Or(xs) => {
                for x in xs {
                    self.audit_temporal(x);
                }
            }
            T::Implies(a, b) | T::LeadsTo(a, b) => {
                self.audit_temporal(a);
                self.audit_temporal(b);
            }
            T::Step(..)
            | T::Branch(..)
            | T::Past(..)
            | T::Probability(..)
            | T::Guarantees(..)
            | T::ExistsVar { .. }
            | T::ForallVar { .. } => {
                self.mark_all_live();
            }
        }
    }

    fn audit_domain(&mut self, dom: &Domain, state_locals: &HashSet<LocalId>) {
        match dom {
            Domain::Type(ty) => {
                if ty_contains_state(self.p, *ty, self.state_ty_id) {
                    self.mark_all_live();
                }
            }
            Domain::Set(e) => {
                if ty_contains_state(self.p, e.ty, self.state_ty_id) {
                    self.mark_all_live();
                    return;
                }
                self.audit_expr(e, state_locals);
            }
        }
    }

    fn audit_step(&mut self, step: &Step, state_locals: &HashSet<LocalId>) {
        if self.all_live() {
            return;
        }
        match step {
            Step::Stop => {}
            Step::Yield(e) => {
                if e.ty == self.state_ty {
                    self.audit_yield_expr(e, state_locals);
                } else {
                    if ty_contains_state(self.p, e.ty, self.state_ty_id) {
                        self.mark_all_live();
                        return;
                    }
                    self.audit_expr(e, state_locals);
                }
            }
            Step::Let { local, value, then } => {
                if value.ty == self.state_ty {
                    if matches!(value.kind, ExprKind::Local(l) if state_locals.contains(&l)) {
                        let mut next = state_locals.clone();
                        next.insert(*local);
                        self.audit_step(then, &next);
                    } else {
                        self.mark_all_live();
                    }
                } else {
                    if ty_contains_state(self.p, value.ty, self.state_ty_id) {
                        self.mark_all_live();
                        return;
                    }
                    self.audit_expr(value, state_locals);
                    if state_locals.contains(local) {
                        let mut next = state_locals.clone();
                        next.remove(local);
                        self.audit_step(then, &next);
                    } else {
                        self.audit_step(then, state_locals);
                    }
                }
            }
            Step::OneOf { local, domain, then } => {
                self.audit_domain(domain, state_locals);
                if state_locals.contains(local) {
                    let mut next = state_locals.clone();
                    next.remove(local);
                    self.audit_step(then, &next);
                } else {
                    self.audit_step(then, state_locals);
                }
            }
            Step::Random { .. } => self.mark_all_live(),
            Step::Any(bs) => {
                for b in bs {
                    self.audit_step(b, state_locals);
                }
            }
            Step::If { cond, then, otherwise } => {
                self.audit_expr(cond, state_locals);
                self.audit_step(then, state_locals);
                self.audit_step(otherwise, state_locals);
            }
            Step::Match { scrutinee, arms } => {
                if ty_contains_state(self.p, scrutinee.ty, self.state_ty_id) {
                    if scrutinee.ty == self.state_ty
                        && matches!(scrutinee.kind, ExprKind::Local(l) if state_locals.contains(&l))
                        && arms
                            .iter()
                            .all(|(p, _)| state_struct_pat_fields(p, self.state_ty_id).is_some())
                    {
                        for (_, b) in arms {
                            self.audit_step(b, state_locals);
                        }
                    } else {
                        self.mark_all_live();
                    }
                } else {
                    self.audit_expr(scrutinee, state_locals);
                    for (_, b) in arms {
                        self.audit_step(b, state_locals);
                    }
                }
            }
            Step::Bind { args, local, then, .. } => {
                for a in args {
                    if a.ty == self.state_ty {
                        if !matches!(a.kind, ExprKind::Local(l) if state_locals.contains(&l)) {
                            self.mark_all_live();
                            return;
                        }
                    } else {
                        if ty_contains_state(self.p, a.ty, self.state_ty_id) {
                            self.mark_all_live();
                            return;
                        }
                        self.audit_expr(a, state_locals);
                    }
                }
                let is_tail_yield = matches!(
                    then.as_ref(),
                    Step::Yield(Expr { kind: ExprKind::Local(l), .. }) if l == local
                );
                if !is_tail_yield {
                    if state_locals.contains(local) {
                        let mut next = state_locals.clone();
                        next.remove(local);
                        self.audit_step(then, &next);
                    } else {
                        self.audit_step(then, state_locals);
                    }
                }
            }
        }
    }

    fn audit_yield_expr(&mut self, expr: &Expr, state_locals: &HashSet<LocalId>) {
        if self.all_live() {
            return;
        }
        match &expr.kind {
            ExprKind::Local(l) if state_locals.contains(l) => {}
            ExprKind::Struct(id, fields) if *id == self.state_ty_id => {
                for (i, val) in fields.iter().enumerate() {
                    self.audit_expr(val, state_locals);
                    if self.expr_can_fail(val, state_locals) {
                        self.mark_live(i);
                        let mut sf = HashSet::new();
                        self.mark_expr_reads(val, state_locals, &mut sf);
                    }
                }
            }
            ExprKind::Update { base, updates } if base.ty == self.state_ty => {
                if !matches!(base.kind, ExprKind::Local(l) if state_locals.contains(&l)) {
                    self.audit_yield_expr(base, state_locals);
                }
                for (path, val) in updates {
                    for ps in path {
                        if let PathStep::Index(ix) = ps {
                            self.audit_expr(ix, state_locals);
                        }
                    }
                    self.audit_expr(val, state_locals);
                    match path.as_slice() {
                        [PathStep::Field(idx)] => {
                            if self.expr_can_fail(val, state_locals) {
                                self.mark_live(*idx as usize);
                                let mut sf = HashSet::new();
                                self.mark_expr_reads(val, state_locals, &mut sf);
                            }
                        }
                        [PathStep::Field(idx), rest @ ..] => {
                            self.mark_live(*idx as usize);
                            let mut sf = HashSet::new();
                            for ps in rest {
                                if let PathStep::Index(ix) = ps {
                                    self.mark_expr_reads(ix, state_locals, &mut sf);
                                }
                            }
                            self.mark_expr_reads(val, state_locals, &mut sf);
                        }
                        _ => self.mark_all_live(),
                    }
                }
            }
            ExprKind::If { cond, then, otherwise } => {
                self.audit_expr(cond, state_locals);
                self.audit_yield_expr(then, state_locals);
                self.audit_yield_expr(otherwise, state_locals);
            }
            ExprKind::Let { local, value, body } => {
                if value.ty == self.state_ty {
                    if matches!(value.kind, ExprKind::Local(l) if state_locals.contains(&l)) {
                        let mut next = state_locals.clone();
                        next.insert(*local);
                        self.audit_yield_expr(body, &next);
                    } else {
                        self.mark_all_live();
                    }
                } else {
                    if ty_contains_state(self.p, value.ty, self.state_ty_id) {
                        self.mark_all_live();
                        return;
                    }
                    self.audit_expr(value, state_locals);
                    if state_locals.contains(local) {
                        let mut next = state_locals.clone();
                        next.remove(local);
                        self.audit_yield_expr(body, &next);
                    } else {
                        self.audit_yield_expr(body, state_locals);
                    }
                }
            }
            _ => self.mark_all_live(),
        }
    }

    /// Audits an expression in non-yield position for fallible `State` literal/update fields
    /// (#83) and any whole-`State` observation (#84).
    fn audit_expr(&mut self, expr: &Expr, state_locals: &HashSet<LocalId>) {
        if self.all_live() {
            return;
        }
        match &expr.kind {
            ExprKind::Field(base, idx) if base.ty == self.state_ty => {
                if matches!(base.kind, ExprKind::Local(l) if state_locals.contains(&l)) {
                    // Safe direct field projection on a verified `State` parameter.
                } else {
                    self.mark_live(*idx as usize);
                    self.audit_expr(base, state_locals);
                }
            }
            ExprKind::Struct(id, fields) if *id == self.state_ty_id => {
                for (i, val) in fields.iter().enumerate() {
                    self.audit_expr(val, state_locals);
                    if self.expr_can_fail(val, state_locals) {
                        self.mark_live(i);
                        let mut sf = HashSet::new();
                        self.mark_expr_reads(val, state_locals, &mut sf);
                    }
                }
            }
            ExprKind::Update { base, updates } if base.ty == self.state_ty => {
                if !matches!(base.kind, ExprKind::Local(l) if state_locals.contains(&l)) {
                    self.audit_expr(base, state_locals);
                }
                for (path, val) in updates {
                    for ps in path {
                        if let PathStep::Index(ix) = ps {
                            self.audit_expr(ix, state_locals);
                        }
                    }
                    self.audit_expr(val, state_locals);
                    match path.as_slice() {
                        [PathStep::Field(idx)] => {
                            if self.expr_can_fail(val, state_locals) {
                                self.mark_live(*idx as usize);
                                let mut sf = HashSet::new();
                                self.mark_expr_reads(val, state_locals, &mut sf);
                            }
                        }
                        [PathStep::Field(idx), rest @ ..] => {
                            self.mark_live(*idx as usize);
                            let mut sf = HashSet::new();
                            for ps in rest {
                                if let PathStep::Index(ix) = ps {
                                    self.mark_expr_reads(ix, state_locals, &mut sf);
                                }
                            }
                            self.mark_expr_reads(val, state_locals, &mut sf);
                        }
                        _ => self.mark_all_live(),
                    }
                }
            }
            ExprKind::Local(_) => {
                if ty_contains_state(self.p, expr.ty, self.state_ty_id) {
                    self.mark_all_live();
                }
            }
            ExprKind::Call(_, args) => {
                if ty_contains_state(self.p, expr.ty, self.state_ty_id) {
                    self.mark_all_live();
                    return;
                }
                for a in args {
                    if a.ty == self.state_ty {
                        if !matches!(a.kind, ExprKind::Local(l) if state_locals.contains(&l)) {
                            self.mark_all_live();
                            return;
                        }
                    } else {
                        if ty_contains_state(self.p, a.ty, self.state_ty_id) {
                            self.mark_all_live();
                            return;
                        }
                        self.audit_expr(a, state_locals);
                    }
                }
            }
            ExprKind::Enabled(..) => self.mark_all_live(),
            ExprKind::Let { local, value, body } => {
                if value.ty == self.state_ty {
                    if matches!(value.kind, ExprKind::Local(l) if state_locals.contains(&l)) {
                        let mut next = state_locals.clone();
                        next.insert(*local);
                        self.audit_expr(body, &next);
                    } else {
                        self.mark_all_live();
                    }
                } else {
                    if ty_contains_state(self.p, value.ty, self.state_ty_id) {
                        self.mark_all_live();
                        return;
                    }
                    self.audit_expr(value, state_locals);
                    if state_locals.contains(local) {
                        let mut next = state_locals.clone();
                        next.remove(local);
                        self.audit_expr(body, &next);
                    } else {
                        self.audit_expr(body, state_locals);
                    }
                }
            }
            ExprKind::Binary(_, a, b) | ExprKind::Index(a, b) => {
                if ty_contains_state(self.p, expr.ty, self.state_ty_id)
                    || ty_contains_state(self.p, a.ty, self.state_ty_id)
                    || ty_contains_state(self.p, b.ty, self.state_ty_id)
                {
                    self.mark_all_live();
                    return;
                }
                self.audit_expr(a, state_locals);
                self.audit_expr(b, state_locals);
            }
            ExprKind::Unary(_, e) | ExprKind::Field(e, _) | ExprKind::Component(e, _) => {
                if ty_contains_state(self.p, expr.ty, self.state_ty_id)
                    || ty_contains_state(self.p, e.ty, self.state_ty_id)
                {
                    self.mark_all_live();
                    return;
                }
                self.audit_expr(e, state_locals);
            }
            ExprKind::Builtin(_, es)
            | ExprKind::Tuple(es)
            | ExprKind::Set(es)
            | ExprKind::Seq(es)
            | ExprKind::Struct(_, es)
            | ExprKind::Ctor(_, _, es) => {
                if ty_contains_state(self.p, expr.ty, self.state_ty_id)
                    || es.iter().any(|e| ty_contains_state(self.p, e.ty, self.state_ty_id))
                {
                    self.mark_all_live();
                    return;
                }
                for e in es {
                    self.audit_expr(e, state_locals);
                }
            }
            ExprKind::Map(ps) => {
                if ty_contains_state(self.p, expr.ty, self.state_ty_id) {
                    self.mark_all_live();
                    return;
                }
                for (k, v) in ps {
                    if ty_contains_state(self.p, k.ty, self.state_ty_id)
                        || ty_contains_state(self.p, v.ty, self.state_ty_id)
                    {
                        self.mark_all_live();
                        return;
                    }
                    self.audit_expr(k, state_locals);
                    self.audit_expr(v, state_locals);
                }
            }
            ExprKind::Update { base, updates } => {
                if ty_contains_state(self.p, expr.ty, self.state_ty_id)
                    || ty_contains_state(self.p, base.ty, self.state_ty_id)
                {
                    self.mark_all_live();
                    return;
                }
                self.audit_expr(base, state_locals);
                for (path, v) in updates {
                    for ps in path {
                        if let PathStep::Index(ix) = ps {
                            if ty_contains_state(self.p, ix.ty, self.state_ty_id) {
                                self.mark_all_live();
                                return;
                            }
                            self.audit_expr(ix, state_locals);
                        }
                    }
                    if ty_contains_state(self.p, v.ty, self.state_ty_id) {
                        self.mark_all_live();
                        return;
                    }
                    self.audit_expr(v, state_locals);
                }
            }
            ExprKind::If { cond, then, otherwise } => {
                self.audit_expr(cond, state_locals);
                self.audit_expr(then, state_locals);
                self.audit_expr(otherwise, state_locals);
            }
            ExprKind::Match { scrutinee, arms } => {
                if ty_contains_state(self.p, scrutinee.ty, self.state_ty_id) {
                    if scrutinee.ty == self.state_ty
                        && matches!(scrutinee.kind, ExprKind::Local(l) if state_locals.contains(&l))
                        && arms
                            .iter()
                            .all(|(p, _)| state_struct_pat_fields(p, self.state_ty_id).is_some())
                    {
                        for (_, body) in arms {
                            self.audit_expr(body, state_locals);
                        }
                    } else {
                        self.mark_all_live();
                    }
                } else {
                    self.audit_expr(scrutinee, state_locals);
                    for (_, body) in arms {
                        self.audit_expr(body, state_locals);
                    }
                }
            }
            ExprKind::Quant { binders, body, .. } => {
                for (_, d) in binders {
                    self.audit_domain(d, state_locals);
                }
                self.audit_expr(body, state_locals);
            }
            ExprKind::Choose { domain, body, .. } => {
                if ty_contains_state(self.p, expr.ty, self.state_ty_id) {
                    self.mark_all_live();
                    return;
                }
                self.audit_domain(domain, state_locals);
                self.audit_expr(body, state_locals);
            }
            ExprKind::SetOf { binders, filter, value } => {
                if ty_contains_state(self.p, expr.ty, self.state_ty_id) {
                    self.mark_all_live();
                    return;
                }
                for (_, d) in binders {
                    self.audit_domain(d, state_locals);
                }
                if let Some(f) = filter {
                    self.audit_expr(f, state_locals);
                }
                self.audit_expr(value, state_locals);
            }
            ExprKind::MapOf { domain, value, .. } => {
                if ty_contains_state(self.p, expr.ty, self.state_ty_id) {
                    self.mark_all_live();
                    return;
                }
                self.audit_domain(domain, state_locals);
                self.audit_expr(value, state_locals);
            }
            ExprKind::Bool(_)
            | ExprKind::Int(_)
            | ExprKind::Atom(_, _)
            | ExprKind::Const(_)
            | ExprKind::BitVec(_)
            | ExprKind::Float(_)
            | ExprKind::Rational(_)
            | ExprKind::Char(_)
            | ExprKind::Str(_) => {
                if ty_contains_state(self.p, expr.ty, self.state_ty_id) {
                    self.mark_all_live();
                }
            }
        }
    }

    fn mark_fn_reads_all_live(&mut self, fn_id: FnId) {
        let mut seen = HashSet::new();
        let f = &self.p.fns[fn_id.index()];
        let state_locals = state_param_locals(f, self.state_ty);
        self.mark_expr_reads(&f.body, &state_locals, &mut seen);
    }

    fn mark_expr_reads(
        &mut self,
        expr: &Expr,
        state_locals: &HashSet<LocalId>,
        seen_fns: &mut HashSet<FnId>,
    ) {
        match &expr.kind {
            ExprKind::Field(base, idx) if base.ty == self.state_ty => {
                if matches!(base.kind, ExprKind::Local(l) if state_locals.contains(&l)) {
                    self.mark_live(*idx as usize);
                } else {
                    self.mark_all_live();
                }
            }
            ExprKind::Local(l) if state_locals.contains(l) => {
                self.mark_all_live();
            }
            ExprKind::Call(fid, args) => {
                let callee = &self.p.fns[fid.index()];
                let mut callee_state_params = HashSet::new();
                for (i, arg) in args.iter().enumerate() {
                    if arg.ty == self.state_ty {
                        if matches!(arg.kind, ExprKind::Local(l) if state_locals.contains(&l)) {
                            callee_state_params.insert(LocalId(i as u32));
                        } else {
                            self.mark_all_live();
                        }
                    } else {
                        self.mark_expr_reads(arg, state_locals, seen_fns);
                    }
                }
                if !callee_state_params.is_empty() && seen_fns.insert(*fid) {
                    self.mark_expr_reads(&callee.body, &callee_state_params, seen_fns);
                }
            }
            ExprKind::Enabled(..) => self.mark_all_live(),
            ExprKind::Let { local, value, body } => {
                if value.ty == self.state_ty {
                    if matches!(value.kind, ExprKind::Local(l) if state_locals.contains(&l)) {
                        let mut next_locals = state_locals.clone();
                        next_locals.insert(*local);
                        self.mark_expr_reads(body, &next_locals, seen_fns);
                    } else {
                        self.mark_all_live();
                    }
                } else {
                    self.mark_expr_reads(value, state_locals, seen_fns);
                    self.mark_expr_reads(body, state_locals, seen_fns);
                }
            }
            ExprKind::Bool(_)
            | ExprKind::Int(_)
            | ExprKind::Atom(_, _)
            | ExprKind::Const(_)
            | ExprKind::Local(_)
            | ExprKind::BitVec(_)
            | ExprKind::Float(_)
            | ExprKind::Rational(_)
            | ExprKind::Char(_)
            | ExprKind::Str(_) => {}
            ExprKind::Unary(_, e) | ExprKind::Field(e, _) | ExprKind::Component(e, _) => {
                self.mark_expr_reads(e, state_locals, seen_fns);
            }
            ExprKind::Binary(_, a, b) | ExprKind::Index(a, b) => {
                self.mark_expr_reads(a, state_locals, seen_fns);
                self.mark_expr_reads(b, state_locals, seen_fns);
            }
            ExprKind::Builtin(_, es)
            | ExprKind::Tuple(es)
            | ExprKind::Set(es)
            | ExprKind::Seq(es)
            | ExprKind::Struct(_, es)
            | ExprKind::Ctor(_, _, es) => {
                for e in es {
                    self.mark_expr_reads(e, state_locals, seen_fns);
                }
            }
            ExprKind::If { cond, then, otherwise } => {
                self.mark_expr_reads(cond, state_locals, seen_fns);
                self.mark_expr_reads(then, state_locals, seen_fns);
                self.mark_expr_reads(otherwise, state_locals, seen_fns);
            }
            ExprKind::Match { scrutinee, arms } => {
                if matches!(scrutinee.kind, ExprKind::Local(l) if state_locals.contains(&l))
                    && arms
                        .iter()
                        .all(|(p, _)| state_struct_pat_fields(p, self.state_ty_id).is_some())
                {
                    for (pat, body) in arms {
                        if let Some(fields) = state_struct_pat_fields(pat, self.state_ty_id) {
                            for idx in fields {
                                self.mark_live(idx);
                            }
                        }
                        self.mark_expr_reads(body, state_locals, seen_fns);
                    }
                } else {
                    self.mark_expr_reads(scrutinee, state_locals, seen_fns);
                    for (_, body) in arms {
                        self.mark_expr_reads(body, state_locals, seen_fns);
                    }
                }
            }
            ExprKind::Map(ps) => {
                for (k, v) in ps {
                    self.mark_expr_reads(k, state_locals, seen_fns);
                    self.mark_expr_reads(v, state_locals, seen_fns);
                }
            }
            ExprKind::Update { base, updates } => {
                self.mark_expr_reads(base, state_locals, seen_fns);
                for (path, v) in updates {
                    for ps in path {
                        if let PathStep::Index(ix) = ps {
                            self.mark_expr_reads(ix, state_locals, seen_fns);
                        }
                    }
                    self.mark_expr_reads(v, state_locals, seen_fns);
                }
            }
            ExprKind::Quant { binders, body, .. } => {
                for (_, d) in binders {
                    self.mark_domain_reads(d, state_locals, seen_fns);
                }
                self.mark_expr_reads(body, state_locals, seen_fns);
            }
            ExprKind::Choose { domain, body, .. } => {
                self.mark_domain_reads(domain, state_locals, seen_fns);
                self.mark_expr_reads(body, state_locals, seen_fns);
            }
            ExprKind::SetOf { binders, filter, value } => {
                for (_, d) in binders {
                    self.mark_domain_reads(d, state_locals, seen_fns);
                }
                if let Some(f) = filter {
                    self.mark_expr_reads(f, state_locals, seen_fns);
                }
                self.mark_expr_reads(value, state_locals, seen_fns);
            }
            ExprKind::MapOf { domain, value, .. } => {
                self.mark_domain_reads(domain, state_locals, seen_fns);
                self.mark_expr_reads(value, state_locals, seen_fns);
            }
        }
    }

    fn mark_domain_reads(
        &mut self,
        domain: &Domain,
        state_locals: &HashSet<LocalId>,
        seen_fns: &mut HashSet<FnId>,
    ) {
        if let Domain::Set(e) = domain {
            self.mark_expr_reads(e, state_locals, seen_fns);
        }
    }

    fn seed_action_hazards(&mut self, aid: ActionId) {
        let mut seen = HashMap::new();
        self.seed_action_inner(aid, &mut seen);
    }

    fn seed_action_inner(&mut self, aid: ActionId, seen: &mut HashMap<ActionId, bool>) -> bool {
        if let Some(&had) = seen.get(&aid) {
            return had;
        }
        seen.insert(aid, true);
        let saved_ranges = std::mem::take(&mut self.local_ranges);
        let saved_safe = std::mem::take(&mut self.safe_locals);
        let act = &self.p.actions[aid.index()];
        let state_locals = state_action_locals(act, self.state_ty);
        let mut local_defs: HashMap<LocalId, &Expr> = HashMap::new();
        let had = self.seed_step_hazards(act, &act.body, &state_locals, &mut local_defs, seen);
        self.local_ranges = saved_ranges;
        self.safe_locals = saved_safe;
        seen.insert(aid, had);
        had
    }

    /// Seeds LIVE fields from runtime hazards (evaluation errors, out-of-range writes,
    /// `Stop`/`OneOf`/`Random`/nondet, escaping `State`) and returns `true` iff this step can
    /// raise a runtime error, `TypeViolation`, or stop/branch nondeterministically.
    fn seed_step_hazards<'a>(
        &mut self,
        act: &'a Action,
        step: &'a Step,
        state_locals: &HashSet<LocalId>,
        local_defs: &mut HashMap<LocalId, &'a Expr>,
        seen_actions: &mut HashMap<ActionId, bool>,
    ) -> bool {
        match step {
            Step::Stop => true,
            Step::Yield(e) => self.check_yield_expr_hazards(e, state_locals, local_defs),
            Step::Let { local, value, then } => {
                let val_fails = self.expr_can_fail(value, state_locals);
                if val_fails {
                    let mut sf = HashSet::new();
                    self.mark_expr_reads(value, state_locals, &mut sf);
                }
                if value.ty == self.state_ty {
                    if matches!(value.kind, ExprKind::Local(l) if state_locals.contains(&l)) {
                        let mut next = state_locals.clone();
                        next.insert(*local);
                        return val_fails
                            | self.seed_step_hazards(act, then, &next, local_defs, seen_actions);
                    }
                    self.mark_all_live();
                    return true;
                }
                local_defs.insert(*local, value);
                let then_haz =
                    self.seed_step_hazards(act, then, state_locals, local_defs, seen_actions);
                local_defs.remove(local);
                val_fails | then_haz
            }
            Step::OneOf { local, domain, then } => {
                let mut sf = HashSet::new();
                self.mark_domain_reads(domain, state_locals, &mut sf);
                let prev = domain_range(self.p, domain, self.state_ty, state_locals)
                    .map(|r| (*local, self.local_ranges.insert(*local, r)));
                let added_safe =
                    matches!(domain, Domain::Type(_)) && self.safe_locals.insert(*local);
                self.seed_step_hazards(act, then, state_locals, local_defs, seen_actions);
                if added_safe {
                    self.safe_locals.remove(local);
                }
                if let Some((l, old)) = prev {
                    match old {
                        Some(r) => {
                            self.local_ranges.insert(l, r);
                        }
                        None => {
                            self.local_ranges.remove(&l);
                        }
                    }
                }
                true
            }
            Step::Random { domain, outcome, .. } => {
                let mut sf = HashSet::new();
                self.mark_domain_reads(domain, state_locals, &mut sf);
                self.mark_expr_reads(outcome, state_locals, &mut sf);
                self.mark_all_live();
                true
            }
            Step::Any(bs) => {
                let mut haz = bs.len() != 1;
                for b in bs {
                    haz |= self.seed_step_hazards(act, b, state_locals, local_defs, seen_actions);
                }
                haz
            }
            Step::If { cond, then, otherwise } => {
                let t_haz =
                    self.seed_step_hazards(act, then, state_locals, local_defs, seen_actions);
                let o_haz =
                    self.seed_step_hazards(act, otherwise, state_locals, local_defs, seen_actions);
                let haz = self.expr_can_fail(cond, state_locals)
                    || t_haz
                    || o_haz
                    || step_has_stop_or_nondet(self.p, then)
                    || step_has_stop_or_nondet(self.p, otherwise);
                if haz {
                    let mut sf = HashSet::new();
                    self.mark_expr_reads(cond, state_locals, &mut sf);
                }
                haz
            }
            Step::Match { scrutinee, arms } => {
                let mut haz = self.expr_can_fail(scrutinee, state_locals) || arms.is_empty();
                for (_, b) in arms {
                    haz |= self.seed_step_hazards(act, b, state_locals, local_defs, seen_actions)
                        || step_has_stop_or_nondet(self.p, b);
                }
                if haz {
                    if matches!(scrutinee.kind, ExprKind::Local(l) if state_locals.contains(&l))
                        && arms
                            .iter()
                            .all(|(p, _)| state_struct_pat_fields(p, self.state_ty_id).is_some())
                    {
                        for (pat, _) in arms {
                            if let Some(fields) = state_struct_pat_fields(pat, self.state_ty_id) {
                                for idx in fields {
                                    self.mark_live(idx);
                                }
                            }
                        }
                    } else {
                        let mut sf = HashSet::new();
                        self.mark_expr_reads(scrutinee, state_locals, &mut sf);
                    }
                }
                haz
            }
            Step::Bind { action, args, local, then } => {
                let mut haz = false;
                for a in args {
                    if a.ty != self.state_ty && self.expr_can_fail(a, state_locals) {
                        haz = true;
                        let mut sf = HashSet::new();
                        self.mark_expr_reads(a, state_locals, &mut sf);
                    }
                    if a.ty == self.state_ty
                        && !matches!(a.kind, ExprKind::Local(l) if state_locals.contains(&l))
                    {
                        haz = true;
                        self.mark_all_live();
                    }
                }
                haz |= self.seed_action_inner(*action, seen_actions);
                let is_tail_yield = matches!(
                    then.as_ref(),
                    Step::Yield(Expr { kind: ExprKind::Local(l), .. }) if l == local
                );
                if !is_tail_yield {
                    let bound_ty = act.locals.get(local.index()).map(|l| l.ty);
                    if bound_ty == Some(self.state_ty) {
                        haz = true;
                        self.mark_all_live();
                    } else {
                        haz |= self.seed_step_hazards(
                            act,
                            then,
                            state_locals,
                            local_defs,
                            seen_actions,
                        );
                    }
                }
                haz
            }
        }
    }

    fn check_yield_expr_hazards(
        &mut self,
        expr: &Expr,
        state_locals: &HashSet<LocalId>,
        local_defs: &HashMap<LocalId, &Expr>,
    ) -> bool {
        if expr.ty != self.state_ty {
            let mut sf = HashSet::new();
            self.mark_expr_reads(expr, state_locals, &mut sf);
            return self.expr_can_fail(expr, state_locals);
        }
        match &expr.kind {
            ExprKind::Local(l) if state_locals.contains(l) => false,
            ExprKind::Struct(id, fields) if *id == self.state_ty_id => {
                let mut haz = false;
                for (i, val) in fields.iter().enumerate() {
                    if self.expr_can_fail(val, state_locals)
                        || !self.write_is_type_safe(i, val, state_locals, local_defs)
                    {
                        haz = true;
                        self.mark_live(i);
                        let mut sf = HashSet::new();
                        self.mark_expr_reads(val, state_locals, &mut sf);
                    }
                }
                haz
            }
            ExprKind::Update { base, updates } if base.ty == self.state_ty => {
                let mut haz = if matches!(base.kind, ExprKind::Local(l) if state_locals.contains(&l))
                {
                    false
                } else {
                    self.check_yield_expr_hazards(base, state_locals, local_defs)
                };
                for (path, val) in updates {
                    match path.as_slice() {
                        [PathStep::Field(idx)] => {
                            let i = *idx as usize;
                            if self.expr_can_fail(val, state_locals)
                                || !self.write_is_type_safe(i, val, state_locals, local_defs)
                            {
                                haz = true;
                                self.mark_live(i);
                                let mut sf = HashSet::new();
                                self.mark_expr_reads(val, state_locals, &mut sf);
                            }
                        }
                        [PathStep::Field(idx), rest @ ..] => {
                            // Nested path update on State field `idx`: conservatively mark `idx`
                            // live (and any index reads) and treat as hazard.
                            haz = true;
                            self.mark_live(*idx as usize);
                            let mut sf = HashSet::new();
                            for ps in rest {
                                if let PathStep::Index(ix) = ps {
                                    self.mark_expr_reads(ix, state_locals, &mut sf);
                                }
                            }
                            self.mark_expr_reads(val, state_locals, &mut sf);
                        }
                        _ => {
                            haz = true;
                            self.mark_all_live();
                        }
                    }
                }
                haz
            }
            ExprKind::If { cond, then, otherwise } => {
                let t_haz = self.check_yield_expr_hazards(then, state_locals, local_defs);
                let o_haz = self.check_yield_expr_hazards(otherwise, state_locals, local_defs);
                let haz = self.expr_can_fail(cond, state_locals) || t_haz || o_haz;
                if haz {
                    let mut sf = HashSet::new();
                    self.mark_expr_reads(cond, state_locals, &mut sf);
                }
                haz
            }
            ExprKind::Let { local, value, body } => {
                let v_haz = self.expr_can_fail(value, state_locals);
                if v_haz {
                    let mut sf = HashSet::new();
                    self.mark_expr_reads(value, state_locals, &mut sf);
                }
                if value.ty == self.state_ty {
                    if matches!(value.kind, ExprKind::Local(l) if state_locals.contains(&l)) {
                        let mut next = state_locals.clone();
                        next.insert(*local);
                        return v_haz | self.check_yield_expr_hazards(body, &next, local_defs);
                    }
                    self.mark_all_live();
                    return true;
                }
                let mut defs2 = local_defs.clone();
                defs2.insert(*local, value);
                v_haz | self.check_yield_expr_hazards(body, state_locals, &defs2)
            }
            _ => {
                self.mark_all_live();
                true
            }
        }
    }

    fn write_is_type_safe(
        &self,
        field_idx: usize,
        val: &Expr,
        state_locals: &HashSet<LocalId>,
        local_defs: &HashMap<LocalId, &Expr>,
    ) -> bool {
        let fty = match &self.p.types[self.state_ty_id.index()].kind {
            TypeDefKind::Struct(fs) => fs[field_idx].ty,
            _ => return false,
        };
        expr_is_type_safe(
            self.p,
            val,
            fty,
            self.state_ty,
            state_locals,
            &self.field_ranges,
            &self.local_ranges,
            &self.safe_locals,
            local_defs,
            0,
        )
    }

    fn mark_temporal_reads(&mut self, t: &crate::Temporal) {
        use crate::Temporal as T;
        match t {
            T::State(fid, _) => self.mark_fn_reads_all_live(*fid),
            T::Not(a) | T::Always(a) | T::Eventually(a) | T::All(_, _, a) | T::Any(_, _, a) => {
                self.mark_temporal_reads(a);
            }
            T::And(xs) | T::Or(xs) => {
                for x in xs {
                    self.mark_temporal_reads(x);
                }
            }
            T::Implies(a, b) | T::LeadsTo(a, b) => {
                self.mark_temporal_reads(a);
                self.mark_temporal_reads(b);
            }
            T::Step(..)
            | T::Guarantees(..)
            | T::ExistsVar { .. }
            | T::ForallVar { .. }
            | T::Branch(..)
            | T::Past(..)
            | T::Probability(..) => {
                self.mark_all_live();
            }
        }
    }

    fn mark_ghost_only_stutter_writes(&mut self, aid: ActionId, state_fields: &[crate::Field]) {
        let mut seen = HashSet::new();
        let mut stack = vec![aid];
        while let Some(id) = stack.pop() {
            if !seen.insert(id) {
                continue;
            }
            let act = &self.p.actions[id.index()];
            let state_locals = state_action_locals(act, self.state_ty);
            let mut local_defs: HashMap<LocalId, &Expr> = HashMap::new();
            let mut conds: Vec<(&Expr, bool)> = Vec::new();
            self.mark_ghost_only_step(
                &act.body,
                &state_locals,
                state_fields,
                &mut local_defs,
                &mut conds,
                &mut stack,
            );
        }
    }

    fn mark_ghost_only_step<'a>(
        &mut self,
        step: &'a Step,
        state_locals: &HashSet<LocalId>,
        state_fields: &[crate::Field],
        local_defs: &mut HashMap<LocalId, &'a Expr>,
        conds: &mut Vec<(&'a Expr, bool)>,
        stack: &mut Vec<ActionId>,
    ) {
        match step {
            Step::Stop | Step::Random { .. } => {}
            Step::Bind { action, then, .. } => {
                stack.push(*action);
                self.mark_ghost_only_step(
                    then,
                    state_locals,
                    state_fields,
                    local_defs,
                    conds,
                    stack,
                );
            }
            Step::Yield(e) => {
                self.mark_ghost_only_yield_expr(e, state_locals, state_fields, local_defs, conds);
            }
            Step::Let { local, value, then } => {
                let prev = local_defs.insert(*local, value);
                self.mark_ghost_only_step(
                    then,
                    state_locals,
                    state_fields,
                    local_defs,
                    conds,
                    stack,
                );
                if let Some(old) = prev {
                    local_defs.insert(*local, old);
                } else {
                    local_defs.remove(local);
                }
            }
            Step::OneOf { then, .. } => {
                self.mark_ghost_only_step(
                    then,
                    state_locals,
                    state_fields,
                    local_defs,
                    conds,
                    stack,
                );
            }
            Step::Any(bs) => {
                for b in bs {
                    self.mark_ghost_only_step(
                        b,
                        state_locals,
                        state_fields,
                        local_defs,
                        conds,
                        stack,
                    );
                }
            }
            Step::If { cond, then, otherwise } => {
                conds.push((cond, true));
                self.mark_ghost_only_step(
                    then,
                    state_locals,
                    state_fields,
                    local_defs,
                    conds,
                    stack,
                );
                conds.pop();
                conds.push((cond, false));
                self.mark_ghost_only_step(
                    otherwise,
                    state_locals,
                    state_fields,
                    local_defs,
                    conds,
                    stack,
                );
                conds.pop();
            }
            Step::Match { arms, .. } => {
                for (_, b) in arms {
                    self.mark_ghost_only_step(
                        b,
                        state_locals,
                        state_fields,
                        local_defs,
                        conds,
                        stack,
                    );
                }
            }
        }
    }

    fn is_self_field_expr(&self, val: &Expr, idx: usize, state_locals: &HashSet<LocalId>) -> bool {
        matches!(
            &val.kind,
            ExprKind::Field(base, f)
                if *f as usize == idx
                    && base.ty == self.state_ty
                    && matches!(base.kind, ExprKind::Local(l) if state_locals.contains(&l))
        )
    }

    /// Returns `true` iff `val` is statically guaranteed to differ from `self.<idx>` under the
    /// active path conditions `conds`.
    fn expr_provably_differs_from_field<'a>(
        &self,
        val: &'a Expr,
        idx: usize,
        state_locals: &HashSet<LocalId>,
        local_defs: &HashMap<LocalId, &'a Expr>,
        conds: &[(&'a Expr, bool)],
        depth: usize,
    ) -> bool {
        if depth > 12 {
            return false;
        }
        match &val.kind {
            ExprKind::Local(l) => local_defs.get(l).is_some_and(|def| {
                self.expr_provably_differs_from_field(
                    def,
                    idx,
                    state_locals,
                    local_defs,
                    conds,
                    depth + 1,
                )
            }),
            ExprKind::Unary(UnOp::Not, inner) => self.is_self_field_expr(inner, idx, state_locals),
            ExprKind::Binary(BinOp::Add | BinOp::Sub, lhs, rhs) => {
                self.is_self_field_expr(lhs, idx, state_locals)
                    && matches!(rhs.kind, ExprKind::Int(k) if k != 0)
            }
            ExprKind::If { cond, then, otherwise } => {
                let mut c_then = conds.to_vec();
                c_then.push((cond, true));
                let mut c_else = conds.to_vec();
                c_else.push((cond, false));
                self.expr_provably_differs_from_field(
                    then,
                    idx,
                    state_locals,
                    local_defs,
                    &c_then,
                    depth + 1,
                ) && self.expr_provably_differs_from_field(
                    otherwise,
                    idx,
                    state_locals,
                    local_defs,
                    &c_else,
                    depth + 1,
                )
            }
            ExprKind::Let { local, value, body } => {
                let mut defs2 = local_defs.clone();
                defs2.insert(*local, value);
                self.expr_provably_differs_from_field(
                    body,
                    idx,
                    state_locals,
                    &defs2,
                    conds,
                    depth + 1,
                )
            }
            ExprKind::Int(c) => conds
                .iter()
                .any(|&(cond, branch)| self.cond_excludes_int(cond, branch, idx, *c, state_locals)),
            ExprKind::Bool(b) => conds.iter().any(|&(cond, branch)| {
                self.cond_excludes_bool(cond, branch, idx, *b, state_locals)
            }),
            ExprKind::Atom(tid, a) => conds.iter().any(|&(cond, branch)| {
                self.cond_excludes_atom(cond, branch, idx, *tid, *a, state_locals)
            }),
            _ => false,
        }
    }

    fn cond_excludes_int(
        &self,
        cond: &Expr,
        branch: bool,
        idx: usize,
        c: i64,
        state_locals: &HashSet<LocalId>,
    ) -> bool {
        match &cond.kind {
            ExprKind::Unary(UnOp::Not, inner) => {
                self.cond_excludes_int(inner, !branch, idx, c, state_locals)
            }
            ExprKind::Binary(BinOp::And, a, b) if branch => {
                self.cond_excludes_int(a, true, idx, c, state_locals)
                    || self.cond_excludes_int(b, true, idx, c, state_locals)
            }
            ExprKind::Binary(op, lhs, rhs) if self.is_self_field_expr(lhs, idx, state_locals) => {
                let ExprKind::Int(k) = rhs.kind else {
                    return false;
                };
                match (op, branch) {
                    (BinOp::Eq, true) | (BinOp::Ne, false) => c != k,
                    (BinOp::Ne, true) | (BinOp::Eq, false) => c == k,
                    (BinOp::Lt, true) | (BinOp::Ge, false) => c >= k,
                    (BinOp::Le, true) | (BinOp::Gt, false) => c > k,
                    (BinOp::Gt, true) | (BinOp::Le, false) => c <= k,
                    (BinOp::Ge, true) | (BinOp::Lt, false) => c < k,
                    _ => false,
                }
            }
            _ => false,
        }
    }

    fn cond_excludes_bool(
        &self,
        cond: &Expr,
        branch: bool,
        idx: usize,
        b: bool,
        state_locals: &HashSet<LocalId>,
    ) -> bool {
        match &cond.kind {
            ExprKind::Unary(UnOp::Not, inner) => {
                self.cond_excludes_bool(inner, !branch, idx, b, state_locals)
            }
            ExprKind::Binary(BinOp::And, a, x) if branch => {
                self.cond_excludes_bool(a, true, idx, b, state_locals)
                    || self.cond_excludes_bool(x, true, idx, b, state_locals)
            }
            _ if self.is_self_field_expr(cond, idx, state_locals) => branch != b,
            ExprKind::Binary(BinOp::Eq, lhs, rhs)
                if self.is_self_field_expr(lhs, idx, state_locals) =>
            {
                matches!(rhs.kind, ExprKind::Bool(k) if (branch && k != b) || (!branch && k == b))
            }
            ExprKind::Binary(BinOp::Ne, lhs, rhs)
                if self.is_self_field_expr(lhs, idx, state_locals) =>
            {
                matches!(rhs.kind, ExprKind::Bool(k) if (branch && k == b) || (!branch && k != b))
            }
            _ => false,
        }
    }

    fn cond_excludes_atom(
        &self,
        cond: &Expr,
        branch: bool,
        idx: usize,
        tid: TypeId,
        a: u32,
        state_locals: &HashSet<LocalId>,
    ) -> bool {
        match &cond.kind {
            ExprKind::Unary(UnOp::Not, inner) => {
                self.cond_excludes_atom(inner, !branch, idx, tid, a, state_locals)
            }
            ExprKind::Binary(BinOp::And, l, r) if branch => {
                self.cond_excludes_atom(l, true, idx, tid, a, state_locals)
                    || self.cond_excludes_atom(r, true, idx, tid, a, state_locals)
            }
            ExprKind::Binary(BinOp::Eq, lhs, rhs)
                if self.is_self_field_expr(lhs, idx, state_locals) =>
            {
                matches!(rhs.kind, ExprKind::Atom(t2, a2) if t2 == tid && ((branch && a2 != a) || (!branch && a2 == a)))
            }
            ExprKind::Binary(BinOp::Ne, lhs, rhs)
                if self.is_self_field_expr(lhs, idx, state_locals) =>
            {
                matches!(rhs.kind, ExprKind::Atom(t2, a2) if t2 == tid && ((branch && a2 == a) || (!branch && a2 != a)))
            }
            _ => false,
        }
    }

    fn mark_ghost_only_yield_expr<'a>(
        &mut self,
        e: &'a Expr,
        state_locals: &HashSet<LocalId>,
        state_fields: &[crate::Field],
        local_defs: &mut HashMap<LocalId, &'a Expr>,
        conds: &mut Vec<(&'a Expr, bool)>,
    ) {
        match &e.kind {
            ExprKind::Update { base, updates }
                if base.ty == self.state_ty
                    && matches!(base.kind, ExprKind::Local(l) if state_locals.contains(&l)) =>
            {
                let mut provably_changes_non_ghost = false;
                let mut ghost_indices = Vec::new();
                for (path, val) in updates {
                    if let Some(PathStep::Field(f)) = path.first() {
                        let idx = *f as usize;
                        if state_fields[idx].is_ghost() {
                            if !self.is_self_field_expr(val, idx, state_locals) {
                                ghost_indices.push(idx);
                            }
                        } else if path.len() == 1
                            && self.expr_provably_differs_from_field(
                                val,
                                idx,
                                state_locals,
                                local_defs,
                                conds,
                                0,
                            )
                        {
                            provably_changes_non_ghost = true;
                        }
                    }
                }
                if !provably_changes_non_ghost {
                    for idx in ghost_indices {
                        self.mark_live(idx);
                    }
                }
            }
            ExprKind::Struct(tid, fields) if *tid == self.state_ty_id => {
                let mut provably_changes_non_ghost = false;
                let mut ghost_indices = Vec::new();
                for (idx, val) in fields.iter().enumerate() {
                    if self.is_self_field_expr(val, idx, state_locals) {
                        continue;
                    }
                    if state_fields[idx].is_ghost() {
                        ghost_indices.push(idx);
                    } else if self.expr_provably_differs_from_field(
                        val,
                        idx,
                        state_locals,
                        local_defs,
                        conds,
                        0,
                    ) {
                        provably_changes_non_ghost = true;
                    }
                }
                if !provably_changes_non_ghost {
                    for idx in ghost_indices {
                        self.mark_live(idx);
                    }
                }
            }
            ExprKind::If { cond, then, otherwise } => {
                conds.push((cond, true));
                self.mark_ghost_only_yield_expr(
                    then,
                    state_locals,
                    state_fields,
                    local_defs,
                    conds,
                );
                conds.pop();
                conds.push((cond, false));
                self.mark_ghost_only_yield_expr(
                    otherwise,
                    state_locals,
                    state_fields,
                    local_defs,
                    conds,
                );
                conds.pop();
            }
            ExprKind::Let { local, value, body } => {
                let prev = local_defs.insert(*local, value);
                self.mark_ghost_only_yield_expr(
                    body,
                    state_locals,
                    state_fields,
                    local_defs,
                    conds,
                );
                if let Some(old) = prev {
                    local_defs.insert(*local, old);
                } else {
                    local_defs.remove(local);
                }
            }
            ExprKind::Match { arms, .. } => {
                for (_, body) in arms {
                    self.mark_ghost_only_yield_expr(
                        body,
                        state_locals,
                        state_fields,
                        local_defs,
                        conds,
                    );
                }
            }
            _ => {}
        }
    }

    fn propagate_action(&mut self, aid: ActionId, seen: &mut HashSet<ActionId>) {
        if !seen.insert(aid) {
            return;
        }
        let act = &self.p.actions[aid.index()];
        let state_locals = state_action_locals(act, self.state_ty);
        let mut let_deps: HashMap<LocalId, HashSet<usize>> = HashMap::new();
        self.propagate_step(&act.body, &state_locals, &mut let_deps, seen);
    }

    fn propagate_step(
        &mut self,
        step: &Step,
        state_locals: &HashSet<LocalId>,
        let_deps: &mut HashMap<LocalId, HashSet<usize>>,
        seen_actions: &mut HashSet<ActionId>,
    ) -> bool {
        match step {
            Step::Stop => false,
            Step::Yield(e) => self.propagate_yield_expr(e, state_locals, let_deps),
            Step::Let { local, value, then } => {
                if value.ty == self.state_ty {
                    if matches!(value.kind, ExprKind::Local(l) if state_locals.contains(&l)) {
                        let mut next = state_locals.clone();
                        next.insert(*local);
                        return self.propagate_step(then, &next, let_deps, seen_actions);
                    }
                    self.mark_all_live();
                    return true;
                }
                let deps = self.collect_expr_deps(value, state_locals, let_deps);
                let_deps.insert(*local, deps);
                let writes_live = self.propagate_step(then, state_locals, let_deps, seen_actions);
                let_deps.remove(local);
                writes_live
            }
            Step::OneOf { then, .. } => {
                self.propagate_step(then, state_locals, let_deps, seen_actions)
            }
            Step::Random { .. } => {
                self.mark_all_live();
                true
            }
            Step::Any(bs) => {
                let mut any_live = false;
                for b in bs {
                    if self.propagate_step(b, state_locals, let_deps, seen_actions) {
                        any_live = true;
                    }
                }
                any_live
            }
            Step::If { cond, then, otherwise } => {
                let t = self.propagate_step(then, state_locals, let_deps, seen_actions);
                let o = self.propagate_step(otherwise, state_locals, let_deps, seen_actions);
                if t || o {
                    self.mark_deps_live(cond, state_locals, let_deps);
                    true
                } else {
                    false
                }
            }
            Step::Match { scrutinee, arms } => {
                let mut any_live = false;
                for (_, b) in arms {
                    if self.propagate_step(b, state_locals, let_deps, seen_actions) {
                        any_live = true;
                    }
                }
                if any_live {
                    if matches!(scrutinee.kind, ExprKind::Local(l) if state_locals.contains(&l))
                        && arms
                            .iter()
                            .all(|(p, _)| state_struct_pat_fields(p, self.state_ty_id).is_some())
                    {
                        for (pat, _) in arms {
                            if let Some(fields) = state_struct_pat_fields(pat, self.state_ty_id) {
                                for idx in fields {
                                    self.mark_live(idx);
                                }
                            }
                        }
                    } else {
                        self.mark_deps_live(scrutinee, state_locals, let_deps);
                    }
                }
                any_live
            }
            Step::Bind { action, args, local, then } => {
                for a in args {
                    if a.ty != self.state_ty {
                        self.mark_deps_live(a, state_locals, let_deps);
                    }
                }
                self.propagate_action(*action, seen_actions);
                if matches!(
                    then.as_ref(),
                    Step::Yield(Expr { kind: ExprKind::Local(l), .. }) if l == local
                ) {
                    true
                } else {
                    self.propagate_step(then, state_locals, let_deps, seen_actions)
                }
            }
        }
    }

    fn propagate_yield_expr(
        &mut self,
        expr: &Expr,
        state_locals: &HashSet<LocalId>,
        let_deps: &HashMap<LocalId, HashSet<usize>>,
    ) -> bool {
        if expr.ty != self.state_ty {
            return false;
        }
        match &expr.kind {
            ExprKind::Local(l) if state_locals.contains(l) => false,
            ExprKind::Struct(id, fields) if *id == self.state_ty_id => {
                let mut writes_live = false;
                for (i, val) in fields.iter().enumerate() {
                    if self.live[i] {
                        let is_identity = matches!(&val.kind, ExprKind::Field(base, f)
                            if *f as usize == i
                            && base.ty == self.state_ty
                            && matches!(base.kind, ExprKind::Local(l) if state_locals.contains(&l)));
                        if !is_identity {
                            writes_live = true;
                            self.mark_deps_live(val, state_locals, let_deps);
                        }
                    }
                }
                writes_live
            }
            ExprKind::Update { base, updates } if base.ty == self.state_ty => {
                let mut writes_live = if matches!(base.kind, ExprKind::Local(l) if state_locals.contains(&l))
                {
                    false
                } else {
                    self.propagate_yield_expr(base, state_locals, let_deps)
                };
                for (path, val) in updates {
                    if let Some(PathStep::Field(idx)) = path.first() {
                        let i = *idx as usize;
                        if self.live[i] {
                            let is_identity = path.len() == 1
                                && matches!(&val.kind, ExprKind::Field(b, f)
                                    if *f as usize == i
                                    && b.ty == self.state_ty
                                    && matches!(b.kind, ExprKind::Local(l) if state_locals.contains(&l)));
                            if !is_identity {
                                writes_live = true;
                                for ps in &path[1..] {
                                    if let PathStep::Index(ix) = ps {
                                        self.mark_deps_live(ix, state_locals, let_deps);
                                    }
                                }
                                self.mark_deps_live(val, state_locals, let_deps);
                            }
                        }
                    } else {
                        self.mark_all_live();
                        writes_live = true;
                    }
                }
                writes_live
            }
            ExprKind::If { cond, then, otherwise } => {
                let t = self.propagate_yield_expr(then, state_locals, let_deps);
                let o = self.propagate_yield_expr(otherwise, state_locals, let_deps);
                if t || o {
                    self.mark_deps_live(cond, state_locals, let_deps);
                    true
                } else {
                    false
                }
            }
            ExprKind::Let { local, value, body } => {
                let deps = self.collect_expr_deps(value, state_locals, let_deps);
                let mut ld2 = let_deps.clone();
                ld2.insert(*local, deps);
                self.propagate_yield_expr(body, state_locals, &ld2)
            }
            _ => {
                self.mark_all_live();
                true
            }
        }
    }

    fn collect_expr_deps(
        &mut self,
        expr: &Expr,
        state_locals: &HashSet<LocalId>,
        let_deps: &HashMap<LocalId, HashSet<usize>>,
    ) -> HashSet<usize> {
        let mut out = HashSet::new();
        let mut seen_fns = HashSet::new();
        self.collect_expr_deps_inner(expr, state_locals, let_deps, &mut seen_fns, &mut out);
        out
    }

    fn collect_expr_deps_inner(
        &mut self,
        expr: &Expr,
        state_locals: &HashSet<LocalId>,
        let_deps: &HashMap<LocalId, HashSet<usize>>,
        seen_fns: &mut HashSet<FnId>,
        out: &mut HashSet<usize>,
    ) {
        match &expr.kind {
            ExprKind::Field(base, idx) if base.ty == self.state_ty => {
                if matches!(base.kind, ExprKind::Local(l) if state_locals.contains(&l)) {
                    out.insert(*idx as usize);
                } else {
                    for i in 0..self.live.len() {
                        out.insert(i);
                    }
                }
            }
            ExprKind::Local(l) => {
                if state_locals.contains(l) {
                    for i in 0..self.live.len() {
                        out.insert(i);
                    }
                } else if let Some(ds) = let_deps.get(l) {
                    out.extend(ds.iter().copied());
                }
            }
            ExprKind::Call(fid, args) => {
                let callee = &self.p.fns[fid.index()];
                let mut callee_state = HashSet::new();
                for (i, a) in args.iter().enumerate() {
                    if a.ty == self.state_ty {
                        if matches!(a.kind, ExprKind::Local(l) if state_locals.contains(&l)) {
                            callee_state.insert(LocalId(i as u32));
                        } else {
                            for f in 0..self.live.len() {
                                out.insert(f);
                            }
                        }
                    } else {
                        self.collect_expr_deps_inner(a, state_locals, let_deps, seen_fns, out);
                    }
                }
                if !callee_state.is_empty() && seen_fns.insert(*fid) {
                    let empty = HashMap::new();
                    self.collect_expr_deps_inner(
                        &callee.body,
                        &callee_state,
                        &empty,
                        seen_fns,
                        out,
                    );
                }
            }
            ExprKind::Enabled(..) => {
                for i in 0..self.live.len() {
                    out.insert(i);
                }
            }
            ExprKind::Let { local, value, body } => {
                let d = self.collect_expr_deps(value, state_locals, let_deps);
                let mut ld2 = let_deps.clone();
                ld2.insert(*local, d);
                self.collect_expr_deps_inner(body, state_locals, &ld2, seen_fns, out);
            }
            ExprKind::Bool(_)
            | ExprKind::Int(_)
            | ExprKind::Atom(_, _)
            | ExprKind::Const(_)
            | ExprKind::BitVec(_)
            | ExprKind::Float(_)
            | ExprKind::Rational(_)
            | ExprKind::Char(_)
            | ExprKind::Str(_) => {}
            ExprKind::Unary(_, e) | ExprKind::Field(e, _) | ExprKind::Component(e, _) => {
                self.collect_expr_deps_inner(e, state_locals, let_deps, seen_fns, out);
            }
            ExprKind::Binary(_, a, b) | ExprKind::Index(a, b) => {
                self.collect_expr_deps_inner(a, state_locals, let_deps, seen_fns, out);
                self.collect_expr_deps_inner(b, state_locals, let_deps, seen_fns, out);
            }
            ExprKind::Builtin(_, es)
            | ExprKind::Tuple(es)
            | ExprKind::Set(es)
            | ExprKind::Seq(es)
            | ExprKind::Struct(_, es)
            | ExprKind::Ctor(_, _, es) => {
                for e in es {
                    self.collect_expr_deps_inner(e, state_locals, let_deps, seen_fns, out);
                }
            }
            ExprKind::If { cond, then, otherwise } => {
                self.collect_expr_deps_inner(cond, state_locals, let_deps, seen_fns, out);
                self.collect_expr_deps_inner(then, state_locals, let_deps, seen_fns, out);
                self.collect_expr_deps_inner(otherwise, state_locals, let_deps, seen_fns, out);
            }
            ExprKind::Match { scrutinee, arms } => {
                if matches!(scrutinee.kind, ExprKind::Local(l) if state_locals.contains(&l))
                    && arms
                        .iter()
                        .all(|(p, _)| state_struct_pat_fields(p, self.state_ty_id).is_some())
                {
                    for (pat, b) in arms {
                        if let Some(fields) = state_struct_pat_fields(pat, self.state_ty_id) {
                            for idx in fields {
                                out.insert(idx);
                            }
                        }
                        self.collect_expr_deps_inner(b, state_locals, let_deps, seen_fns, out);
                    }
                } else {
                    self.collect_expr_deps_inner(scrutinee, state_locals, let_deps, seen_fns, out);
                    for (_, b) in arms {
                        self.collect_expr_deps_inner(b, state_locals, let_deps, seen_fns, out);
                    }
                }
            }
            ExprKind::Map(ps) => {
                for (k, v) in ps {
                    self.collect_expr_deps_inner(k, state_locals, let_deps, seen_fns, out);
                    self.collect_expr_deps_inner(v, state_locals, let_deps, seen_fns, out);
                }
            }
            ExprKind::Update { base, updates } => {
                self.collect_expr_deps_inner(base, state_locals, let_deps, seen_fns, out);
                for (path, v) in updates {
                    for ps in path {
                        if let PathStep::Index(ix) = ps {
                            self.collect_expr_deps_inner(ix, state_locals, let_deps, seen_fns, out);
                        }
                    }
                    self.collect_expr_deps_inner(v, state_locals, let_deps, seen_fns, out);
                }
            }
            ExprKind::Quant { binders, body, .. } => {
                for (_, d) in binders {
                    if let Domain::Set(e) = d {
                        self.collect_expr_deps_inner(e, state_locals, let_deps, seen_fns, out);
                    }
                }
                self.collect_expr_deps_inner(body, state_locals, let_deps, seen_fns, out);
            }
            ExprKind::Choose { domain, body, .. } => {
                if let Domain::Set(e) = &**domain {
                    self.collect_expr_deps_inner(e, state_locals, let_deps, seen_fns, out);
                }
                self.collect_expr_deps_inner(body, state_locals, let_deps, seen_fns, out);
            }
            ExprKind::SetOf { binders, filter, value } => {
                for (_, d) in binders {
                    if let Domain::Set(e) = d {
                        self.collect_expr_deps_inner(e, state_locals, let_deps, seen_fns, out);
                    }
                }
                if let Some(f) = filter {
                    self.collect_expr_deps_inner(f, state_locals, let_deps, seen_fns, out);
                }
                self.collect_expr_deps_inner(value, state_locals, let_deps, seen_fns, out);
            }
            ExprKind::MapOf { domain, value, .. } => {
                if let Domain::Set(e) = &**domain {
                    self.collect_expr_deps_inner(e, state_locals, let_deps, seen_fns, out);
                }
                self.collect_expr_deps_inner(value, state_locals, let_deps, seen_fns, out);
            }
        }
    }

    fn mark_deps_live(
        &mut self,
        expr: &Expr,
        state_locals: &HashSet<LocalId>,
        let_deps: &HashMap<LocalId, HashSet<usize>>,
    ) {
        let deps = self.collect_expr_deps(expr, state_locals, let_deps);
        for d in deps {
            self.mark_live(d);
        }
    }
}

fn state_param_locals(f: &Function, state_ty: Ty) -> HashSet<LocalId> {
    (0..f.params as usize)
        .filter(|&i| f.locals[i].ty == state_ty)
        .map(|i| LocalId(i as u32))
        .collect()
}

fn state_action_locals(a: &Action, state_ty: Ty) -> HashSet<LocalId> {
    (0..a.params as usize)
        .filter(|&i| a.locals[i].ty == state_ty)
        .map(|i| LocalId(i as u32))
        .collect()
}

fn step_has_stop_or_nondet(p: &Program, step: &Step) -> bool {
    let mut todo = vec![step];
    let mut seen = HashSet::new();
    while let Some(s) = todo.pop() {
        match s {
            Step::Stop | Step::OneOf { .. } | Step::Random { .. } => return true,
            Step::Yield(_) => {}
            Step::Let { then, .. } => todo.push(then),
            Step::Any(bs) => {
                if bs.len() != 1 {
                    return true;
                }
                todo.push(&bs[0]);
            }
            Step::If { then, otherwise, .. } => {
                todo.push(then);
                todo.push(otherwise);
            }
            Step::Match { arms, .. } => {
                if arms.is_empty() {
                    return true;
                }
                for (_, b) in arms {
                    todo.push(b);
                }
            }
            Step::Bind { action, then, .. } => {
                if !p.is_total_action(*action) {
                    return true;
                }
                if seen.insert(*action) {
                    todo.push(&p.actions[action.index()].body);
                }
                todo.push(then);
            }
        }
    }
    false
}

/// Returns `true` iff `ty` is `state_ty_id` or recursively contains `state_ty_id` anywhere
/// (inside `Set`, `Seq`, `Map`, `Tuple`, `Struct`, or `Variant`).
fn ty_contains_state(p: &Program, ty: Ty, state_ty_id: TypeId) -> bool {
    let mut seen = HashSet::new();
    ty_contains_state_inner(p, ty, state_ty_id, &mut seen)
}

fn ty_contains_state_inner(
    p: &Program,
    ty: Ty,
    state_ty_id: TypeId,
    seen: &mut HashSet<TypeId>,
) -> bool {
    match p.ty(ty) {
        Type::Bool
        | Type::Int
        | Type::Range { .. }
        | Type::Nat
        | Type::BitVec(_)
        | Type::Float(_)
        | Type::Rational
        | Type::Char
        | Type::String => false,
        Type::Set(e) | Type::Seq(e) => ty_contains_state_inner(p, *e, state_ty_id, seen),
        Type::Map(k, v) => {
            ty_contains_state_inner(p, *k, state_ty_id, seen)
                || ty_contains_state_inner(p, *v, state_ty_id, seen)
        }
        Type::Tuple(es) => es.iter().any(|&e| ty_contains_state_inner(p, e, state_ty_id, seen)),
        Type::Def(tid) => {
            if *tid == state_ty_id {
                return true;
            }
            if !seen.insert(*tid) {
                return false;
            }
            match &p.types[tid.index()].kind {
                TypeDefKind::Atoms(_) | TypeDefKind::Abstract => false,
                TypeDefKind::Struct(fs) => {
                    fs.iter().any(|f| ty_contains_state_inner(p, f.ty, state_ty_id, seen))
                }
                TypeDefKind::Variant(ctors) => ctors.iter().any(|c| {
                    c.fields.iter().any(|f| ty_contains_state_inner(p, f.ty, state_ty_id, seen))
                }),
            }
        }
    }
}

/// Returns `true` iff `expr` mentions `state_ty_id` anywhere in its subexpressions or domains.
fn expr_mentions_state_type(p: &Program, expr: &Expr, state_ty_id: TypeId) -> bool {
    let mut found = false;
    expr.visit(&mut |e| {
        if found {
            return;
        }
        if ty_contains_state(p, e.ty, state_ty_id) {
            found = true;
            return;
        }
        match &e.kind {
            ExprKind::Quant { binders, .. } | ExprKind::SetOf { binders, .. } => {
                if binders.iter().any(|(_, d)| {
                    matches!(d, Domain::Type(ty) if ty_contains_state(p, *ty, state_ty_id))
                }) {
                    found = true;
                }
            }
            ExprKind::Choose { domain, .. } | ExprKind::MapOf { domain, .. } => {
                if matches!(domain.as_ref(), Domain::Type(ty) if ty_contains_state(p, *ty, state_ty_id))
                {
                    found = true;
                }
            }
            _ => {}
        }
    });
    found
}

/// Conservative check whether evaluating `expr` can raise any runtime error.
fn expr_can_fail(
    p: &Program,
    expr: &Expr,
    state_ty: Ty,
    state_ty_id: TypeId,
    state_locals: &HashSet<LocalId>,
) -> bool {
    let mut memo = HashMap::new();
    let mut visiting = HashSet::new();
    expr_can_fail_inner(p, expr, state_ty, state_ty_id, state_locals, &mut memo, &mut visiting)
}

fn expr_can_fail_inner(
    p: &Program,
    expr: &Expr,
    state_ty: Ty,
    state_ty_id: TypeId,
    state_locals: &HashSet<LocalId>,
    memo: &mut HashMap<(FnId, Vec<u32>), bool>,
    visiting: &mut HashSet<FnId>,
) -> bool {
    match &expr.kind {
        ExprKind::Bool(_)
        | ExprKind::Int(_)
        | ExprKind::Atom(_, _)
        | ExprKind::Local(_)
        | ExprKind::BitVec(_)
        | ExprKind::Float(_)
        | ExprKind::Rational(_)
        | ExprKind::Char(_)
        | ExprKind::Str(_) => false,
        ExprKind::Binary(BinOp::Div | BinOp::Rem, _, _)
        | ExprKind::Index(_, _)
        | ExprKind::Choose { .. }
        | ExprKind::Enabled(..)
        | ExprKind::Map(_) => true,
        ExprKind::Unary(op, a) => {
            if matches!(op, UnOp::Neg)
                && !expr_is_small_int(p, a, state_ty, state_ty_id, state_locals)
            {
                return true;
            }
            expr_can_fail_inner(p, a, state_ty, state_ty_id, state_locals, memo, visiting)
        }
        ExprKind::Binary(op, a, b) => {
            if matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul)
                && (!expr_is_small_int(p, a, state_ty, state_ty_id, state_locals)
                    || !expr_is_small_int(p, b, state_ty, state_ty_id, state_locals))
            {
                return true;
            }
            expr_can_fail_inner(p, a, state_ty, state_ty_id, state_locals, memo, visiting)
                || expr_can_fail_inner(p, b, state_ty, state_ty_id, state_locals, memo, visiting)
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
                    | Builtin::Float(crate::float::FloatOp::ToInt)
                    | Builtin::Text(crate::TextOp::StrIndex | crate::TextOp::StrSlice)
                    | Builtin::Rational(
                        crate::RationalOp::New
                            | crate::RationalOp::Add
                            | crate::RationalOp::Sub
                            | crate::RationalOp::Mul
                            | crate::RationalOp::Div
                            | crate::RationalOp::Neg
                            | crate::RationalOp::Abs
                            | crate::RationalOp::Ceil
                            | crate::RationalOp::Round,
                    )
            ) {
                return true;
            }
            es.iter().any(|e| {
                expr_can_fail_inner(p, e, state_ty, state_ty_id, state_locals, memo, visiting)
            })
        }
        ExprKind::Field(e, _) | ExprKind::Component(e, _) => {
            expr_can_fail_inner(p, e, state_ty, state_ty_id, state_locals, memo, visiting)
        }
        ExprKind::Tuple(es)
        | ExprKind::Set(es)
        | ExprKind::Seq(es)
        | ExprKind::Struct(_, es)
        | ExprKind::Ctor(_, _, es) => es.iter().any(|e| {
            expr_can_fail_inner(p, e, state_ty, state_ty_id, state_locals, memo, visiting)
        }),
        ExprKind::If { cond, then, otherwise } => {
            expr_can_fail_inner(p, cond, state_ty, state_ty_id, state_locals, memo, visiting)
                || expr_can_fail_inner(p, then, state_ty, state_ty_id, state_locals, memo, visiting)
                || expr_can_fail_inner(
                    p,
                    otherwise,
                    state_ty,
                    state_ty_id,
                    state_locals,
                    memo,
                    visiting,
                )
        }
        ExprKind::Match { scrutinee, arms } => {
            if expr_can_fail_inner(
                p,
                scrutinee,
                state_ty,
                state_ty_id,
                state_locals,
                memo,
                visiting,
            ) {
                return true;
            }
            arms.iter().any(|(_, b)| {
                expr_can_fail_inner(p, b, state_ty, state_ty_id, state_locals, memo, visiting)
            })
        }
        ExprKind::Let { local, value, body } => {
            if expr_can_fail_inner(p, value, state_ty, state_ty_id, state_locals, memo, visiting) {
                return true;
            }
            if value.ty == state_ty
                && matches!(value.kind, ExprKind::Local(l) if state_locals.contains(&l))
            {
                let mut next = state_locals.clone();
                next.insert(*local);
                expr_can_fail_inner(p, body, state_ty, state_ty_id, &next, memo, visiting)
            } else if state_locals.contains(local) {
                let mut next = state_locals.clone();
                next.remove(local);
                expr_can_fail_inner(p, body, state_ty, state_ty_id, &next, memo, visiting)
            } else {
                expr_can_fail_inner(p, body, state_ty, state_ty_id, state_locals, memo, visiting)
            }
        }
        ExprKind::Update { base, updates } => {
            if updates
                .iter()
                .any(|(path, _)| path.iter().any(|ps| matches!(ps, PathStep::Index(_))))
            {
                return true;
            }
            expr_can_fail_inner(p, base, state_ty, state_ty_id, state_locals, memo, visiting)
                || updates.iter().any(|(_, v)| {
                    expr_can_fail_inner(p, v, state_ty, state_ty_id, state_locals, memo, visiting)
                })
        }
        ExprKind::Quant { binders, body, .. } => {
            binders.iter().any(|(_, d)| match d {
                Domain::Set(e) => {
                    expr_can_fail_inner(p, e, state_ty, state_ty_id, state_locals, memo, visiting)
                }
                Domain::Type(_) => false,
            }) || expr_can_fail_inner(p, body, state_ty, state_ty_id, state_locals, memo, visiting)
        }
        ExprKind::SetOf { binders, filter, value } => {
            binders.iter().any(|(_, d)| match d {
                Domain::Set(e) => {
                    expr_can_fail_inner(p, e, state_ty, state_ty_id, state_locals, memo, visiting)
                }
                Domain::Type(_) => false,
            }) || filter.as_ref().is_some_and(|f| {
                expr_can_fail_inner(p, f, state_ty, state_ty_id, state_locals, memo, visiting)
            }) || expr_can_fail_inner(p, value, state_ty, state_ty_id, state_locals, memo, visiting)
        }
        ExprKind::MapOf { domain, value, .. } => {
            matches!(
                domain.as_ref(),
                Domain::Set(e)
                    if expr_can_fail_inner(p, e, state_ty, state_ty_id, state_locals, memo, visiting)
            ) || expr_can_fail_inner(p, value, state_ty, state_ty_id, state_locals, memo, visiting)
        }
        ExprKind::Const(cid) => p.consts[cid.index()].value.as_ref().is_some_and(|val| {
            let empty = HashSet::new();
            expr_can_fail_inner(p, val, state_ty, state_ty_id, &empty, memo, visiting)
        }),
        ExprKind::Call(fid, args) => {
            if args.iter().any(|a| {
                expr_can_fail_inner(p, a, state_ty, state_ty_id, state_locals, memo, visiting)
            }) {
                return true;
            }
            let callee = &p.fns[fid.index()];
            if callee.recursive {
                return true;
            }
            let mut callee_sl = HashSet::new();
            for (i, a) in args.iter().enumerate() {
                if a.ty == state_ty
                    && matches!(a.kind, ExprKind::Local(l) if state_locals.contains(&l))
                {
                    callee_sl.insert(LocalId(i as u32));
                }
            }
            let mut key_locals: Vec<u32> = callee_sl.iter().map(|l| l.0).collect();
            key_locals.sort_unstable();
            let key = (*fid, key_locals);
            if let Some(&res) = memo.get(&key) {
                return res;
            }
            if !visiting.insert(*fid) {
                return true;
            }
            let res = expr_can_fail_inner(
                p,
                &callee.body,
                state_ty,
                state_ty_id,
                &callee_sl,
                memo,
                visiting,
            );
            visiting.remove(fid);
            memo.insert(key, res);
            res
        }
    }
}

/// Returns `true` iff `e` is statically guaranteed to evaluate to an integer with `|v| <= 1_000_000`.
///
/// Only literal constants and direct field accesses on a verified `State` parameter (`self.f`)
/// are trusted: arbitrary `Range`-typed expressions (unchecked function parameters, freshly
/// constructed `State { .. }`, or updated `State { ..self, .. }`) have NOT been range-checked.
fn expr_is_small_int(
    p: &Program,
    e: &Expr,
    state_ty: Ty,
    state_ty_id: TypeId,
    state_locals: &HashSet<LocalId>,
) -> bool {
    match &e.kind {
        ExprKind::Int(v) => v.unsigned_abs() <= 1_000_000,
        ExprKind::Const(id) => const_int(p, *id).is_some_and(|v| v.unsigned_abs() <= 1_000_000),
        ExprKind::Unary(UnOp::Neg, inner) => {
            expr_is_small_int(p, inner, state_ty, state_ty_id, state_locals)
        }
        ExprKind::Field(base, idx)
            if base.ty == state_ty
                && matches!(base.kind, ExprKind::Local(l) if state_locals.contains(&l)) =>
        {
            let TypeDefKind::Struct(fs) = &p.types[state_ty_id.index()].kind else {
                return false;
            };
            let Some(f) = fs.get(*idx as usize) else {
                return false;
            };
            matches!(
                range_bounds(p, f.ty),
                Some((lo, hi)) if lo.unsigned_abs() <= 1_000_000 && hi.unsigned_abs() <= 1_000_000
            )
        }
        _ => false,
    }
}

/// Returns `true` iff `ty` contains no `Type::Range` (including `Nat`) anywhere inside it,
/// meaning any well-typed value of type `ty` is statically guaranteed to satisfy the field's
/// type invariant without a runtime `TypeViolation` check.
fn type_is_unconstrained(p: &Program, ty: Ty) -> bool {
    let mut seen = HashSet::new();
    type_is_unconstrained_inner(p, ty, &mut seen)
}

fn type_is_unconstrained_inner(p: &Program, ty: Ty, seen: &mut HashSet<TypeId>) -> bool {
    match p.ty(ty) {
        Type::Bool
        | Type::Int
        | Type::BitVec(_)
        | Type::Float(_)
        | Type::Rational
        | Type::Char
        | Type::String => true,
        Type::Range { .. } | Type::Nat => false,
        Type::Set(e) | Type::Seq(e) => type_is_unconstrained_inner(p, *e, seen),
        Type::Map(k, v) => {
            type_is_unconstrained_inner(p, *k, seen) && type_is_unconstrained_inner(p, *v, seen)
        }
        Type::Tuple(es) => es.iter().all(|&e| type_is_unconstrained_inner(p, e, seen)),
        Type::Def(tid) => {
            if !seen.insert(*tid) {
                return true;
            }
            match &p.types[tid.index()].kind {
                TypeDefKind::Atoms(_) | TypeDefKind::Abstract => true,
                TypeDefKind::Struct(fs) => {
                    fs.iter().all(|f| type_is_unconstrained_inner(p, f.ty, seen))
                }
                TypeDefKind::Variant(ctors) => ctors
                    .iter()
                    .all(|c| c.fields.iter().all(|f| type_is_unconstrained_inner(p, f.ty, seen))),
            }
        }
    }
}

/// Proves that `expr` evaluates within `lo..=hi` (e.g., saturating counters like
/// `if self.f < hi { self.f + 1 } else { hi }` or constants in `lo..=hi`).
#[allow(clippy::too_many_arguments)]
fn expr_in_range(
    p: &Program,
    expr: &Expr,
    lo: i64,
    hi: i64,
    state_ty: Ty,
    state_locals: &HashSet<LocalId>,
    field_ranges: &[Option<(i64, i64)>],
    local_ranges: &HashMap<LocalId, (i64, i64)>,
    local_defs: &HashMap<LocalId, &Expr>,
) -> bool {
    match &expr.kind {
        ExprKind::Int(v) => *v >= lo && *v <= hi,
        ExprKind::Const(cid) => matches!(const_int(p, *cid), Some(v) if v >= lo && v <= hi),
        ExprKind::Local(l) => {
            if let Some(&(a, b)) = local_ranges.get(l)
                && a >= lo
                && b <= hi
            {
                return true;
            }
            if let Some(def) = local_defs.get(l) {
                expr_in_range(
                    p,
                    def,
                    lo,
                    hi,
                    state_ty,
                    state_locals,
                    field_ranges,
                    local_ranges,
                    local_defs,
                )
            } else {
                // Parameters with Range/Nat types behave as Int at call sites (RFD0001) and are
                // NOT runtime-validated at call entry, so never trust `expr.ty` alone.
                false
            }
        }
        ExprKind::Field(base, idx) if base.ty == state_ty => {
            if matches!(base.kind, ExprKind::Local(l) if state_locals.contains(&l)) {
                matches!(field_ranges.get(*idx as usize).copied().flatten(), Some((a, b)) if a >= lo && b <= hi)
            } else {
                false
            }
        }
        ExprKind::If { cond, then, otherwise } => {
            let then_ok = expr_in_range_under_cond(
                p,
                cond,
                true,
                then,
                lo,
                hi,
                state_ty,
                state_locals,
                field_ranges,
                local_ranges,
                local_defs,
            );
            let else_ok = expr_in_range_under_cond(
                p,
                cond,
                false,
                otherwise,
                lo,
                hi,
                state_ty,
                state_locals,
                field_ranges,
                local_ranges,
                local_defs,
            );
            then_ok && else_ok
        }
        ExprKind::Match { arms, .. } => arms.iter().all(|(_, b)| {
            expr_in_range(
                p,
                b,
                lo,
                hi,
                state_ty,
                state_locals,
                field_ranges,
                local_ranges,
                local_defs,
            )
        }),
        ExprKind::Let { local, value, body } => {
            let mut defs2 = local_defs.clone();
            defs2.insert(*local, value);
            expr_in_range(
                p,
                body,
                lo,
                hi,
                state_ty,
                state_locals,
                field_ranges,
                local_ranges,
                &defs2,
            )
        }
        _ => false,
    }
}

#[allow(clippy::too_many_arguments)]
fn expr_in_range_under_cond(
    p: &Program,
    cond: &Expr,
    branch: bool,
    body: &Expr,
    lo: i64,
    hi: i64,
    state_ty: Ty,
    state_locals: &HashSet<LocalId>,
    field_ranges: &[Option<(i64, i64)>],
    local_ranges: &HashMap<LocalId, (i64, i64)>,
    local_defs: &HashMap<LocalId, &Expr>,
) -> bool {
    if expr_in_range(
        p,
        body,
        lo,
        hi,
        state_ty,
        state_locals,
        field_ranges,
        local_ranges,
        local_defs,
    ) {
        return true;
    }
    if branch
        && let ExprKind::Binary(BinOp::Lt, lhs, rhs) = &cond.kind
        && let ExprKind::Int(k) = rhs.kind
        && k <= hi
        && let ExprKind::Binary(BinOp::Add, alhs, arhs) = &body.kind
        && let ExprKind::Int(1) = arhs.kind
        && same_expr_ignoring_spans(lhs, alhs)
        && expr_in_range(
            p,
            lhs,
            lo,
            hi,
            state_ty,
            state_locals,
            field_ranges,
            local_ranges,
            local_defs,
        )
    {
        return true;
    }
    if branch
        && let ExprKind::Binary(BinOp::Gt, lhs, rhs) = &cond.kind
        && let ExprKind::Int(k) = rhs.kind
        && k >= lo
        && let ExprKind::Binary(BinOp::Sub, slhs, srhs) = &body.kind
        && let ExprKind::Int(1) = srhs.kind
        && same_expr_ignoring_spans(lhs, slhs)
        && expr_in_range(
            p,
            lhs,
            lo,
            hi,
            state_ty,
            state_locals,
            field_ranges,
            local_ranges,
            local_defs,
        )
    {
        return true;
    }
    false
}

fn domain_range(
    p: &Program,
    dom: &Domain,
    state_ty: Ty,
    state_locals: &HashSet<LocalId>,
) -> Option<(i64, i64)> {
    match dom {
        Domain::Type(ty) => range_bounds(p, *ty),
        Domain::Set(e) => match &e.kind {
            ExprKind::Builtin(Builtin::RangeSet, args) if args.len() == 2 => {
                if let (ExprKind::Int(a), ExprKind::Int(b)) = (&args[0].kind, &args[1].kind) {
                    Some((*a, *b))
                } else {
                    None
                }
            }
            ExprKind::Builtin(Builtin::RangeSetExcl, args) if args.len() == 2 => {
                if let (ExprKind::Int(a), ExprKind::Int(b)) = (&args[0].kind, &args[1].kind) {
                    Some((*a, b.checked_sub(1)?))
                } else {
                    None
                }
            }
            ExprKind::Field(base, _)
                if base.ty == state_ty
                    && matches!(base.kind, ExprKind::Local(l) if state_locals.contains(&l)) =>
            {
                match p.ty(e.ty) {
                    Type::Set(elem) => range_bounds(p, *elem),
                    _ => None,
                }
            }
            _ => None,
        },
    }
}

fn same_expr_ignoring_spans(a: &Expr, b: &Expr) -> bool {
    match (&a.kind, &b.kind) {
        (ExprKind::Local(l1), ExprKind::Local(l2)) => l1 == l2,
        (ExprKind::Field(b1, f1), ExprKind::Field(b2, f2)) => {
            f1 == f2 && same_expr_ignoring_spans(b1, b2)
        }
        (ExprKind::Int(x), ExprKind::Int(y)) => x == y,
        (ExprKind::Const(c1), ExprKind::Const(c2)) => c1 == c2,
        _ => false,
    }
}

fn rewrite_program(
    program: &Program,
    state_ty: Ty,
    state_ty_id: TypeId,
    live_fields: &[usize],
    old_to_new: &[Option<usize>],
) -> Option<Program> {
    let (reach_fns, reach_actions) = reachable_items(program);
    let mut out = program.clone();

    if let TypeDefKind::Struct(ref mut fs) = out.types[state_ty_id.index()].kind {
        let projected: Vec<_> = live_fields.iter().map(|&i| fs[i].clone()).collect();
        *fs = projected;
    }

    out.opaque_fields = out
        .opaque_fields
        .iter()
        .filter_map(|&(idx, tid)| {
            old_to_new.get(idx as usize).copied().flatten().map(|n| (n as u32, tid))
        })
        .collect();

    let mut ok = true;
    for (i, f) in out.fns.iter_mut().enumerate() {
        let mut f_ok = true;
        let state_locals = state_param_locals(&program.fns[i], state_ty);
        rewrite_expr(
            program,
            &mut f.body,
            state_ty,
            state_ty_id,
            &state_locals,
            live_fields,
            old_to_new,
            &mut f_ok,
        );
        if !f_ok {
            if reach_fns.contains(&FnId(i as u32)) {
                ok = false;
            } else if let Some(stub) = dummy_expr_for_ty(program, f.body.ty, f.span) {
                f.body = stub;
            } else {
                ok = false;
            }
        }
    }
    for (i, a) in out.actions.iter_mut().enumerate() {
        let mut a_ok = true;
        let state_locals = state_action_locals(&program.actions[i], state_ty);
        rewrite_step(
            program,
            &mut a.body,
            state_ty,
            state_ty_id,
            &state_locals,
            live_fields,
            old_to_new,
            &mut a_ok,
        );
        if !a_ok {
            if reach_actions.contains(&ActionId(i as u32)) {
                ok = false;
            } else {
                a.body = Step::Stop;
            }
        }
    }
    if !ok {
        return None;
    }
    out.total_actions = out.compute_total_actions();
    Some(out)
}

fn reachable_items(p: &Program) -> (HashSet<FnId>, HashSet<ActionId>) {
    let mut fns = HashSet::new();
    let mut actions = HashSet::new();
    let mut fn_queue = Vec::new();
    let mut act_queue = Vec::new();
    let m = &p.model;
    for &f in m
        .invariants
        .iter()
        .chain(&m.inductive)
        .chain(&m.constraints)
        .chain(&m.assumptions)
        .chain(&m.terminal)
    {
        if fns.insert(f) {
            fn_queue.push(f);
        }
    }
    for &a in &[m.init, m.next] {
        if actions.insert(a) {
            act_queue.push(a);
        }
    }
    for prop in &m.properties {
        collect_temporal_calls(
            &prop.formula,
            &mut fns,
            &mut fn_queue,
            &mut actions,
            &mut act_queue,
        );
    }
    for fair in &m.fairness {
        if actions.insert(fair.action) {
            act_queue.push(fair.action);
        }
        if let Some(changes) = fair.changes
            && fns.insert(changes)
        {
            fn_queue.push(changes);
        }
        for arg in &fair.args {
            collect_expr_calls(arg, &mut fns, &mut fn_queue, &mut actions, &mut act_queue);
        }
    }
    for c in &p.consts {
        if let Some(e) = &c.value {
            collect_expr_calls(e, &mut fns, &mut fn_queue, &mut actions, &mut act_queue);
        }
    }
    while !fn_queue.is_empty() || !act_queue.is_empty() {
        while let Some(fid) = fn_queue.pop() {
            collect_expr_calls(
                &p.fns[fid.index()].body,
                &mut fns,
                &mut fn_queue,
                &mut actions,
                &mut act_queue,
            );
        }
        while let Some(aid) = act_queue.pop() {
            collect_step_calls(
                &p.actions[aid.index()].body,
                &mut fns,
                &mut fn_queue,
                &mut actions,
                &mut act_queue,
            );
        }
    }
    (fns, actions)
}

fn collect_expr_calls(
    e: &Expr,
    fns: &mut HashSet<FnId>,
    fn_q: &mut Vec<FnId>,
    acts: &mut HashSet<ActionId>,
    act_q: &mut Vec<ActionId>,
) {
    e.visit(&mut |n| match &n.kind {
        ExprKind::Call(fid, _) => {
            if fns.insert(*fid) {
                fn_q.push(*fid);
            }
        }
        ExprKind::Enabled(aid, _) if acts.insert(*aid) => {
            act_q.push(*aid);
        }
        _ => {}
    });
}

fn collect_step_calls(
    step: &Step,
    fns: &mut HashSet<FnId>,
    fn_q: &mut Vec<FnId>,
    acts: &mut HashSet<ActionId>,
    act_q: &mut Vec<ActionId>,
) {
    let mut todo = vec![step];
    while let Some(s) = todo.pop() {
        match s {
            Step::Stop => {}
            Step::Yield(e) => collect_expr_calls(e, fns, fn_q, acts, act_q),
            Step::Let { value, then, .. } => {
                collect_expr_calls(value, fns, fn_q, acts, act_q);
                todo.push(then);
            }
            Step::OneOf { domain, then, .. } => {
                if let Domain::Set(e) = domain {
                    collect_expr_calls(e, fns, fn_q, acts, act_q);
                }
                todo.push(then);
            }
            Step::Random { domain, outcome, .. } => {
                if let Domain::Set(e) = domain {
                    collect_expr_calls(e, fns, fn_q, acts, act_q);
                }
                collect_expr_calls(outcome, fns, fn_q, acts, act_q);
            }
            Step::Any(bs) => todo.extend(bs.iter()),
            Step::If { cond, then, otherwise } => {
                collect_expr_calls(cond, fns, fn_q, acts, act_q);
                todo.push(then);
                todo.push(otherwise);
            }
            Step::Match { scrutinee, arms } => {
                collect_expr_calls(scrutinee, fns, fn_q, acts, act_q);
                for (_, b) in arms {
                    todo.push(b);
                }
            }
            Step::Bind { action, args, then, .. } => {
                for a in args {
                    collect_expr_calls(a, fns, fn_q, acts, act_q);
                }
                if acts.insert(*action) {
                    act_q.push(*action);
                }
                todo.push(then);
            }
        }
    }
}

fn dummy_expr_for_ty(p: &Program, ty: Ty, span: crate::Span) -> Option<Expr> {
    let kind = match p.ty(ty) {
        Type::Bool => ExprKind::Bool(false),
        Type::Int => ExprKind::Int(0),
        Type::Range { lo, .. } => ExprKind::Int(const_int(p, *lo).unwrap_or(0)),
        Type::Set(_) => ExprKind::Set(Vec::new()),
        Type::Seq(_) => ExprKind::Seq(Vec::new()),
        Type::Map(_, _) => ExprKind::Map(Vec::new()),
        Type::Tuple(ts) => {
            let mut es = Vec::with_capacity(ts.len());
            for &t in ts {
                es.push(dummy_expr_for_ty(p, t, span)?);
            }
            ExprKind::Tuple(es)
        }
        _ => return None,
    };
    Some(Expr { kind, ty, span })
}

#[allow(clippy::too_many_arguments)]
fn rewrite_step(
    p: &Program,
    step: &mut Step,
    state_ty: Ty,
    state_ty_id: TypeId,
    state_locals: &HashSet<LocalId>,
    live_fields: &[usize],
    old_to_new: &[Option<usize>],
    ok: &mut bool,
) {
    if !*ok {
        return;
    }
    match step {
        Step::Stop => {}
        Step::Yield(e) => {
            rewrite_expr(p, e, state_ty, state_ty_id, state_locals, live_fields, old_to_new, ok)
        }
        Step::Let { local, value, then } => {
            let mut next_sl;
            let then_sl = if value.ty == state_ty
                && matches!(value.kind, ExprKind::Local(l) if state_locals.contains(&l))
            {
                next_sl = state_locals.clone();
                next_sl.insert(*local);
                &next_sl
            } else if state_locals.contains(local) {
                next_sl = state_locals.clone();
                next_sl.remove(local);
                &next_sl
            } else {
                state_locals
            };
            rewrite_step(p, then, state_ty, state_ty_id, then_sl, live_fields, old_to_new, ok);
            if !step_uses_local(then, *local)
                && !expr_can_fail(p, value, state_ty, state_ty_id, state_locals)
            {
                let next = (**then).clone();
                *step = next;
            } else {
                rewrite_expr(
                    p,
                    value,
                    state_ty,
                    state_ty_id,
                    state_locals,
                    live_fields,
                    old_to_new,
                    ok,
                );
            }
        }
        Step::OneOf { local, domain, then } => {
            if let Domain::Set(e) = domain {
                rewrite_expr(
                    p,
                    e,
                    state_ty,
                    state_ty_id,
                    state_locals,
                    live_fields,
                    old_to_new,
                    ok,
                );
            }
            if state_locals.contains(local) {
                let mut next_sl = state_locals.clone();
                next_sl.remove(local);
                rewrite_step(p, then, state_ty, state_ty_id, &next_sl, live_fields, old_to_new, ok);
            } else {
                rewrite_step(
                    p,
                    then,
                    state_ty,
                    state_ty_id,
                    state_locals,
                    live_fields,
                    old_to_new,
                    ok,
                );
            }
        }
        Step::Random { domain, outcome, .. } => {
            if let Domain::Set(e) = domain {
                rewrite_expr(
                    p,
                    e,
                    state_ty,
                    state_ty_id,
                    state_locals,
                    live_fields,
                    old_to_new,
                    ok,
                );
            }
            rewrite_expr(
                p,
                outcome,
                state_ty,
                state_ty_id,
                state_locals,
                live_fields,
                old_to_new,
                ok,
            );
        }
        Step::Any(bs) => {
            for b in bs {
                rewrite_step(
                    p,
                    b,
                    state_ty,
                    state_ty_id,
                    state_locals,
                    live_fields,
                    old_to_new,
                    ok,
                );
            }
        }
        Step::If { cond, then, otherwise } => {
            rewrite_expr(p, cond, state_ty, state_ty_id, state_locals, live_fields, old_to_new, ok);
            rewrite_step(p, then, state_ty, state_ty_id, state_locals, live_fields, old_to_new, ok);
            rewrite_step(
                p,
                otherwise,
                state_ty,
                state_ty_id,
                state_locals,
                live_fields,
                old_to_new,
                ok,
            );
        }
        Step::Match { scrutinee, arms } => {
            rewrite_expr(
                p,
                scrutinee,
                state_ty,
                state_ty_id,
                state_locals,
                live_fields,
                old_to_new,
                ok,
            );
            for (pat, b) in arms {
                rewrite_pat(pat, state_ty_id, live_fields, old_to_new, ok);
                rewrite_step(
                    p,
                    b,
                    state_ty,
                    state_ty_id,
                    state_locals,
                    live_fields,
                    old_to_new,
                    ok,
                );
            }
        }
        Step::Bind { args, local, then, .. } => {
            for a in args {
                rewrite_expr(
                    p,
                    a,
                    state_ty,
                    state_ty_id,
                    state_locals,
                    live_fields,
                    old_to_new,
                    ok,
                );
            }
            if state_locals.contains(local) {
                let mut next_sl = state_locals.clone();
                next_sl.remove(local);
                rewrite_step(p, then, state_ty, state_ty_id, &next_sl, live_fields, old_to_new, ok);
            } else {
                rewrite_step(
                    p,
                    then,
                    state_ty,
                    state_ty_id,
                    state_locals,
                    live_fields,
                    old_to_new,
                    ok,
                );
            }
        }
    }
}

/// If `pat` matches `State` via a struct pattern (or wildcard), returns the indices of all
/// fields with non-wildcard subpatterns. Returns `None` if `pat` captures the whole `State`
/// (e.g. `Pattern::Bind`) or uses another pattern shape.
fn state_struct_pat_fields(pat: &Pattern, state_ty_id: TypeId) -> Option<Vec<usize>> {
    match pat {
        Pattern::Wild => Some(Vec::new()),
        Pattern::Struct(id, ps) if *id == state_ty_id => {
            let mut used = Vec::new();
            for (i, sub) in ps.iter().enumerate() {
                if !matches!(sub, Pattern::Wild) {
                    used.push(i);
                }
            }
            Some(used)
        }
        Pattern::Or(ps) => {
            let mut used = Vec::new();
            for sub in ps {
                used.extend(state_struct_pat_fields(sub, state_ty_id)?);
            }
            Some(used)
        }
        _ => None,
    }
}

/// Projects `Pattern::Struct(state_ty_id, ps)` to keep only `live_fields`, setting `*ok = false`
/// if any dead field has a non-wildcard subpattern.
fn rewrite_pat(
    pat: &mut Pattern,
    state_ty_id: TypeId,
    live_fields: &[usize],
    old_to_new: &[Option<usize>],
    ok: &mut bool,
) {
    if !*ok {
        return;
    }
    match pat {
        Pattern::Struct(id, ps) if *id == state_ty_id => {
            for (i, sub) in ps.iter().enumerate() {
                if old_to_new.get(i).copied().flatten().is_none() && !matches!(sub, Pattern::Wild) {
                    *ok = false;
                    return;
                }
            }
            let mut kept = Vec::with_capacity(live_fields.len());
            for &old_idx in live_fields {
                let mut sub = ps[old_idx].clone();
                rewrite_pat(&mut sub, state_ty_id, live_fields, old_to_new, ok);
                kept.push(sub);
            }
            *ps = kept;
        }
        Pattern::Struct(_, ps) | Pattern::Ctor(_, _, ps) | Pattern::Tuple(ps) | Pattern::Or(ps) => {
            for sub in ps {
                rewrite_pat(sub, state_ty_id, live_fields, old_to_new, ok);
            }
        }
        Pattern::Wild
        | Pattern::Bind(_)
        | Pattern::Bool(_)
        | Pattern::Int(_)
        | Pattern::Atom(_, _)
        | Pattern::BitVec(_)
        | Pattern::Float(_)
        | Pattern::Rational(_)
        | Pattern::Char(_)
        | Pattern::Str(_) => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn rewrite_expr(
    p: &Program,
    expr: &mut Expr,
    state_ty: Ty,
    state_ty_id: TypeId,
    state_locals: &HashSet<LocalId>,
    live_fields: &[usize],
    old_to_new: &[Option<usize>],
    ok: &mut bool,
) {
    if !*ok {
        return;
    }
    match &mut expr.kind {
        ExprKind::Field(base, idx) if base.ty == state_ty => {
            rewrite_expr(p, base, state_ty, state_ty_id, state_locals, live_fields, old_to_new, ok);
            match old_to_new.get(*idx as usize).copied().flatten() {
                Some(new_idx) => *idx = new_idx as u32,
                None => *ok = false,
            }
        }
        ExprKind::Struct(id, fields) if *id == state_ty_id => {
            let mut kept = Vec::with_capacity(live_fields.len());
            for &old_idx in live_fields {
                let mut e = fields[old_idx].clone();
                rewrite_expr(
                    p,
                    &mut e,
                    state_ty,
                    state_ty_id,
                    state_locals,
                    live_fields,
                    old_to_new,
                    ok,
                );
                kept.push(e);
            }
            *fields = kept;
        }
        ExprKind::Update { base, updates } if base.ty == state_ty => {
            rewrite_expr(p, base, state_ty, state_ty_id, state_locals, live_fields, old_to_new, ok);
            let mut kept = Vec::new();
            for (mut path, mut val) in std::mem::take(updates) {
                match path.first_mut() {
                    Some(PathStep::Field(idx)) => {
                        if let Some(new_idx) = old_to_new.get(*idx as usize).copied().flatten() {
                            *idx = new_idx as u32;
                            for ps in &mut path[1..] {
                                if let PathStep::Index(ix) = ps {
                                    rewrite_expr(
                                        p,
                                        ix,
                                        state_ty,
                                        state_ty_id,
                                        state_locals,
                                        live_fields,
                                        old_to_new,
                                        ok,
                                    );
                                }
                            }
                            rewrite_expr(
                                p,
                                &mut val,
                                state_ty,
                                state_ty_id,
                                state_locals,
                                live_fields,
                                old_to_new,
                                ok,
                            );
                            kept.push((path, val));
                        }
                    }
                    _ => *ok = false,
                }
            }
            if kept.is_empty() {
                let replacement = (**base).clone();
                *expr = replacement;
            } else {
                *updates = kept;
            }
        }
        ExprKind::Bool(_)
        | ExprKind::Int(_)
        | ExprKind::Atom(_, _)
        | ExprKind::Const(_)
        | ExprKind::Local(_)
        | ExprKind::BitVec(_)
        | ExprKind::Float(_)
        | ExprKind::Rational(_)
        | ExprKind::Char(_)
        | ExprKind::Str(_) => {}
        ExprKind::Unary(_, e) | ExprKind::Field(e, _) | ExprKind::Component(e, _) => {
            rewrite_expr(p, e, state_ty, state_ty_id, state_locals, live_fields, old_to_new, ok);
        }
        ExprKind::Binary(_, a, b) | ExprKind::Index(a, b) => {
            rewrite_expr(p, a, state_ty, state_ty_id, state_locals, live_fields, old_to_new, ok);
            rewrite_expr(p, b, state_ty, state_ty_id, state_locals, live_fields, old_to_new, ok);
        }
        ExprKind::Builtin(_, es)
        | ExprKind::Tuple(es)
        | ExprKind::Set(es)
        | ExprKind::Seq(es)
        | ExprKind::Struct(_, es)
        | ExprKind::Ctor(_, _, es)
        | ExprKind::Call(_, es)
        | ExprKind::Enabled(_, es) => {
            for e in es {
                rewrite_expr(
                    p,
                    e,
                    state_ty,
                    state_ty_id,
                    state_locals,
                    live_fields,
                    old_to_new,
                    ok,
                );
            }
        }
        ExprKind::If { cond, then, otherwise } => {
            rewrite_expr(p, cond, state_ty, state_ty_id, state_locals, live_fields, old_to_new, ok);
            rewrite_expr(p, then, state_ty, state_ty_id, state_locals, live_fields, old_to_new, ok);
            rewrite_expr(
                p,
                otherwise,
                state_ty,
                state_ty_id,
                state_locals,
                live_fields,
                old_to_new,
                ok,
            );
        }
        ExprKind::Match { scrutinee, arms } => {
            rewrite_expr(
                p,
                scrutinee,
                state_ty,
                state_ty_id,
                state_locals,
                live_fields,
                old_to_new,
                ok,
            );
            for (pat, b) in arms {
                rewrite_pat(pat, state_ty_id, live_fields, old_to_new, ok);
                rewrite_expr(
                    p,
                    b,
                    state_ty,
                    state_ty_id,
                    state_locals,
                    live_fields,
                    old_to_new,
                    ok,
                );
            }
        }
        ExprKind::Let { local, value, body } => {
            let mut next_sl;
            let body_sl = if value.ty == state_ty
                && matches!(value.kind, ExprKind::Local(l) if state_locals.contains(&l))
            {
                next_sl = state_locals.clone();
                next_sl.insert(*local);
                &next_sl
            } else if state_locals.contains(local) {
                next_sl = state_locals.clone();
                next_sl.remove(local);
                &next_sl
            } else {
                state_locals
            };
            rewrite_expr(p, body, state_ty, state_ty_id, body_sl, live_fields, old_to_new, ok);
            if !expr_uses_local(body, *local)
                && !expr_can_fail(p, value, state_ty, state_ty_id, state_locals)
            {
                let next = (**body).clone();
                *expr = next;
            } else {
                rewrite_expr(
                    p,
                    value,
                    state_ty,
                    state_ty_id,
                    state_locals,
                    live_fields,
                    old_to_new,
                    ok,
                );
            }
        }
        ExprKind::Map(ps) => {
            for (k, v) in ps {
                rewrite_expr(
                    p,
                    k,
                    state_ty,
                    state_ty_id,
                    state_locals,
                    live_fields,
                    old_to_new,
                    ok,
                );
                rewrite_expr(
                    p,
                    v,
                    state_ty,
                    state_ty_id,
                    state_locals,
                    live_fields,
                    old_to_new,
                    ok,
                );
            }
        }
        ExprKind::Update { base, updates } => {
            rewrite_expr(p, base, state_ty, state_ty_id, state_locals, live_fields, old_to_new, ok);
            for (path, v) in updates {
                for ps in path {
                    if let PathStep::Index(ix) = ps {
                        rewrite_expr(
                            p,
                            ix,
                            state_ty,
                            state_ty_id,
                            state_locals,
                            live_fields,
                            old_to_new,
                            ok,
                        );
                    }
                }
                rewrite_expr(
                    p,
                    v,
                    state_ty,
                    state_ty_id,
                    state_locals,
                    live_fields,
                    old_to_new,
                    ok,
                );
            }
        }
        ExprKind::Quant { binders, body, .. } => {
            for (_, d) in binders {
                if let Domain::Set(e) = d {
                    rewrite_expr(
                        p,
                        e,
                        state_ty,
                        state_ty_id,
                        state_locals,
                        live_fields,
                        old_to_new,
                        ok,
                    );
                }
            }
            rewrite_expr(p, body, state_ty, state_ty_id, state_locals, live_fields, old_to_new, ok);
        }
        ExprKind::Choose { domain, body, .. } => {
            if let Domain::Set(e) = &mut **domain {
                rewrite_expr(
                    p,
                    e,
                    state_ty,
                    state_ty_id,
                    state_locals,
                    live_fields,
                    old_to_new,
                    ok,
                );
            }
            rewrite_expr(p, body, state_ty, state_ty_id, state_locals, live_fields, old_to_new, ok);
        }
        ExprKind::SetOf { binders, filter, value } => {
            for (_, d) in binders {
                if let Domain::Set(e) = d {
                    rewrite_expr(
                        p,
                        e,
                        state_ty,
                        state_ty_id,
                        state_locals,
                        live_fields,
                        old_to_new,
                        ok,
                    );
                }
            }
            if let Some(f) = filter {
                rewrite_expr(
                    p,
                    f,
                    state_ty,
                    state_ty_id,
                    state_locals,
                    live_fields,
                    old_to_new,
                    ok,
                );
            }
            rewrite_expr(
                p,
                value,
                state_ty,
                state_ty_id,
                state_locals,
                live_fields,
                old_to_new,
                ok,
            );
        }
        ExprKind::MapOf { domain, value, .. } => {
            if let Domain::Set(e) = &mut **domain {
                rewrite_expr(
                    p,
                    e,
                    state_ty,
                    state_ty_id,
                    state_locals,
                    live_fields,
                    old_to_new,
                    ok,
                );
            }
            rewrite_expr(
                p,
                value,
                state_ty,
                state_ty_id,
                state_locals,
                live_fields,
                old_to_new,
                ok,
            );
        }
    }
}

fn expr_uses_local(expr: &Expr, target: LocalId) -> bool {
    let mut used = false;
    expr.visit(&mut |e| {
        if matches!(e.kind, ExprKind::Local(l) if l == target) {
            used = true;
        }
    });
    used
}

fn step_uses_local(step: &Step, target: LocalId) -> bool {
    let mut todo = vec![step];
    while let Some(s) = todo.pop() {
        match s {
            Step::Stop => {}
            Step::Yield(e) => {
                if expr_uses_local(e, target) {
                    return true;
                }
            }
            Step::Let { value, then, .. } => {
                if expr_uses_local(value, target) {
                    return true;
                }
                todo.push(then);
            }
            Step::OneOf { domain, then, .. } => {
                if let Domain::Set(e) = domain
                    && expr_uses_local(e, target)
                {
                    return true;
                }
                todo.push(then);
            }
            Step::Random { domain, outcome, .. } => {
                if let Domain::Set(e) = domain
                    && expr_uses_local(e, target)
                {
                    return true;
                }
                if expr_uses_local(outcome, target) {
                    return true;
                }
            }
            Step::Any(bs) => todo.extend(bs.iter()),
            Step::If { cond, then, otherwise } => {
                if expr_uses_local(cond, target) {
                    return true;
                }
                todo.push(then);
                todo.push(otherwise);
            }
            Step::Match { scrutinee, arms } => {
                if expr_uses_local(scrutinee, target) {
                    return true;
                }
                for (_, b) in arms {
                    todo.push(b);
                }
            }
            Step::Bind { args, then, .. } => {
                if args.iter().any(|a| expr_uses_local(a, target)) {
                    return true;
                }
                todo.push(then);
            }
        }
    }
    false
}

fn temporal_is_state_only(t: &crate::Temporal) -> bool {
    use crate::Temporal as T;
    match t {
        T::State(..) => true,
        T::Not(a) | T::Always(a) | T::Eventually(a) | T::All(_, _, a) | T::Any(_, _, a) => {
            temporal_is_state_only(a)
        }
        T::And(xs) | T::Or(xs) => xs.iter().all(temporal_is_state_only),
        T::Implies(a, b) | T::LeadsTo(a, b) => {
            temporal_is_state_only(a) && temporal_is_state_only(b)
        }
        T::Step(..)
        | T::Guarantees(..)
        | T::ExistsVar { .. }
        | T::ForallVar { .. }
        | T::Branch(..)
        | T::Past(..)
        | T::Probability(..) => false,
    }
}

fn collect_temporal_calls(
    t: &crate::Temporal,
    fns: &mut HashSet<FnId>,
    fn_q: &mut Vec<FnId>,
    acts: &mut HashSet<ActionId>,
    act_q: &mut Vec<ActionId>,
) {
    use crate::Temporal as T;
    match t {
        T::State(fid, args) | T::Step(fid, args) => {
            if fns.insert(*fid) {
                fn_q.push(*fid);
            }
            for a in args {
                collect_expr_calls(a, fns, fn_q, acts, act_q);
            }
        }
        T::Not(a) | T::Always(a) | T::Eventually(a) => {
            collect_temporal_calls(a, fns, fn_q, acts, act_q);
        }
        T::All(_, dom, a)
        | T::Any(_, dom, a)
        | T::ExistsVar { domain: dom, body: a, .. }
        | T::ForallVar { domain: dom, body: a, .. } => {
            if let Domain::Set(e) = dom {
                collect_expr_calls(e, fns, fn_q, acts, act_q);
            }
            collect_temporal_calls(a, fns, fn_q, acts, act_q);
        }
        T::And(xs) | T::Or(xs) => {
            for x in xs {
                collect_temporal_calls(x, fns, fn_q, acts, act_q);
            }
        }
        T::Implies(a, b) | T::LeadsTo(a, b) | T::Guarantees(a, b) => {
            collect_temporal_calls(a, fns, fn_q, acts, act_q);
            collect_temporal_calls(b, fns, fn_q, acts, act_q);
        }
        T::Probability(_, fid) => {
            if fns.insert(*fid) {
                fn_q.push(*fid);
            }
        }
        T::Branch(..) | T::Past(..) => {}
    }
}

/// Type-guided static proof that `val` cannot violate `fty`'s TypeOK invariants (including
/// `Range`, `Nat`, and collections containing them such as `Seq<Proc>`, `Set<Proc>`,
/// `Map<Proc, Ticket>`).
#[allow(clippy::too_many_arguments)]
fn expr_is_type_safe(
    p: &Program,
    val: &Expr,
    fty: Ty,
    state_ty: Ty,
    state_locals: &HashSet<LocalId>,
    field_ranges: &[Option<(i64, i64)>],
    local_ranges: &HashMap<LocalId, (i64, i64)>,
    safe_locals: &HashSet<LocalId>,
    local_defs: &HashMap<LocalId, &Expr>,
    depth: usize,
) -> bool {
    if depth > 12 {
        return false;
    }
    if type_is_unconstrained(p, fty) {
        return true;
    }
    // Reading an existing field of `self` with the exact same type is already TypeOK.
    if let ExprKind::Field(base, _) = &val.kind
        && val.ty == fty
        && base.ty == state_ty
        && matches!(base.kind, ExprKind::Local(l) if state_locals.contains(&l))
    {
        return true;
    }
    // Only locals explicitly validated by a typed domain binder (`any x: T`) or whose `let` RHS
    // is proven type-safe can be trusted against `fty`. Function/action parameters behave as
    // unchecked `Int` per RFD0001 and must NOT be trusted from `val.ty == fty` alone.
    if let ExprKind::Local(l) = &val.kind {
        if let Some(def) = local_defs.get(l) {
            return expr_is_type_safe(
                p,
                def,
                fty,
                state_ty,
                state_locals,
                field_ranges,
                local_ranges,
                safe_locals,
                local_defs,
                depth + 1,
            );
        }
        if val.ty == fty && safe_locals.contains(l) {
            return true;
        }
    }
    if let ExprKind::If { then, otherwise, .. } = &val.kind
        && !matches!(p.ty(fty), Type::Range { .. } | Type::Nat)
    {
        return expr_is_type_safe(
            p,
            then,
            fty,
            state_ty,
            state_locals,
            field_ranges,
            local_ranges,
            safe_locals,
            local_defs,
            depth + 1,
        ) && expr_is_type_safe(
            p,
            otherwise,
            fty,
            state_ty,
            state_locals,
            field_ranges,
            local_ranges,
            safe_locals,
            local_defs,
            depth + 1,
        );
    }
    match p.ty(fty).clone() {
        Type::Range { .. } => {
            let Some((lo, hi)) = range_bounds(p, fty) else {
                return false;
            };
            expr_in_range(
                p,
                val,
                lo,
                hi,
                state_ty,
                state_locals,
                field_ranges,
                local_ranges,
                local_defs,
            )
        }
        Type::Nat => {
            matches!(&val.kind, ExprKind::Builtin(Builtin::Len, _))
                || expr_in_range(
                    p,
                    val,
                    0,
                    i64::MAX,
                    state_ty,
                    state_locals,
                    field_ranges,
                    local_ranges,
                    local_defs,
                )
        }
        Type::Seq(elem_ty) => match &val.kind {
            ExprKind::Seq(es) => es.iter().all(|e| {
                expr_is_type_safe(
                    p,
                    e,
                    elem_ty,
                    state_ty,
                    state_locals,
                    field_ranges,
                    local_ranges,
                    safe_locals,
                    local_defs,
                    depth + 1,
                )
            }),
            ExprKind::Builtin(Builtin::Push, args) if args.len() == 2 => {
                expr_is_type_safe(
                    p,
                    &args[0],
                    fty,
                    state_ty,
                    state_locals,
                    field_ranges,
                    local_ranges,
                    safe_locals,
                    local_defs,
                    depth + 1,
                ) && expr_is_type_safe(
                    p,
                    &args[1],
                    elem_ty,
                    state_ty,
                    state_locals,
                    field_ranges,
                    local_ranges,
                    safe_locals,
                    local_defs,
                    depth + 1,
                )
            }
            ExprKind::Builtin(Builtin::Tail | Builtin::Slice, args) if !args.is_empty() => {
                expr_is_type_safe(
                    p,
                    &args[0],
                    fty,
                    state_ty,
                    state_locals,
                    field_ranges,
                    local_ranges,
                    safe_locals,
                    local_defs,
                    depth + 1,
                )
            }
            ExprKind::Binary(BinOp::Concat, a, b) => {
                expr_is_type_safe(
                    p,
                    a,
                    fty,
                    state_ty,
                    state_locals,
                    field_ranges,
                    local_ranges,
                    safe_locals,
                    local_defs,
                    depth + 1,
                ) && expr_is_type_safe(
                    p,
                    b,
                    fty,
                    state_ty,
                    state_locals,
                    field_ranges,
                    local_ranges,
                    safe_locals,
                    local_defs,
                    depth + 1,
                )
            }
            _ => false,
        },
        Type::Set(elem_ty) => match &val.kind {
            ExprKind::Set(es) => es.iter().all(|e| {
                expr_is_type_safe(
                    p,
                    e,
                    elem_ty,
                    state_ty,
                    state_locals,
                    field_ranges,
                    local_ranges,
                    safe_locals,
                    local_defs,
                    depth + 1,
                )
            }),
            ExprKind::Binary(BinOp::Union | BinOp::Intersect | BinOp::Diff, a, b) => {
                expr_is_type_safe(
                    p,
                    a,
                    fty,
                    state_ty,
                    state_locals,
                    field_ranges,
                    local_ranges,
                    safe_locals,
                    local_defs,
                    depth + 1,
                ) && expr_is_type_safe(
                    p,
                    b,
                    fty,
                    state_ty,
                    state_locals,
                    field_ranges,
                    local_ranges,
                    safe_locals,
                    local_defs,
                    depth + 1,
                )
            }
            _ => false,
        },
        Type::Map(kty, vty) => match &val.kind {
            ExprKind::Map(pairs) => pairs.iter().all(|(k, v)| {
                expr_is_type_safe(
                    p,
                    k,
                    kty,
                    state_ty,
                    state_locals,
                    field_ranges,
                    local_ranges,
                    safe_locals,
                    local_defs,
                    depth + 1,
                ) && expr_is_type_safe(
                    p,
                    v,
                    vty,
                    state_ty,
                    state_locals,
                    field_ranges,
                    local_ranges,
                    safe_locals,
                    local_defs,
                    depth + 1,
                )
            }),
            ExprKind::Update { base, updates } => {
                expr_is_type_safe(
                    p,
                    base,
                    fty,
                    state_ty,
                    state_locals,
                    field_ranges,
                    local_ranges,
                    safe_locals,
                    local_defs,
                    depth + 1,
                ) && updates.iter().all(|(path, v)| {
                    if let [PathStep::Index(k)] = path.as_slice() {
                        expr_is_type_safe(
                            p,
                            k,
                            kty,
                            state_ty,
                            state_locals,
                            field_ranges,
                            local_ranges,
                            safe_locals,
                            local_defs,
                            depth + 1,
                        ) && expr_is_type_safe(
                            p,
                            v,
                            vty,
                            state_ty,
                            state_locals,
                            field_ranges,
                            local_ranges,
                            safe_locals,
                            local_defs,
                            depth + 1,
                        )
                    } else {
                        false
                    }
                })
            }
            _ => false,
        },
        Type::Tuple(ts) => match &val.kind {
            ExprKind::Tuple(es) if es.len() == ts.len() => es.iter().zip(ts).all(|(e, t)| {
                expr_is_type_safe(
                    p,
                    e,
                    t,
                    state_ty,
                    state_locals,
                    field_ranges,
                    local_ranges,
                    safe_locals,
                    local_defs,
                    depth + 1,
                )
            }),
            _ => false,
        },
        _ => false,
    }
}
