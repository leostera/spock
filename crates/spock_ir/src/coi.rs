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
/// are still projected out.
pub fn project_dead_fields(program: &Program) -> Option<CoiProgram> {
    let m = &program.model;
    if !m.step_properties.is_empty()
        || !m.step_constraints.is_empty()
        || m.view.is_some()
        || program.probability_model().unwrap_or(true)
    {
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

    // 3. Backward data-flow & control-flow fixpoint.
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
        if !analyzer.changed {
            break;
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
        let act = &self.p.actions[aid.index()];
        let state_locals = state_action_locals(act, self.state_ty);
        let mut local_defs: HashMap<LocalId, &Expr> = HashMap::new();
        let had = self.seed_step_hazards(act, &act.body, &state_locals, &mut local_defs, seen);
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
                let val_fails = expr_can_fail(self.p, value);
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
                let prev = domain_range(self.p, domain)
                    .map(|r| (*local, self.local_ranges.insert(*local, r)));
                self.seed_step_hazards(act, then, state_locals, local_defs, seen_actions);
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
                let haz = expr_can_fail(self.p, cond)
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
                let mut haz = expr_can_fail(self.p, scrutinee) || arms.is_empty();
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
                    if a.ty != self.state_ty && expr_can_fail(self.p, a) {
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
            return expr_can_fail(self.p, expr);
        }
        match &expr.kind {
            ExprKind::Local(l) if state_locals.contains(l) => false,
            ExprKind::Struct(id, fields) if *id == self.state_ty_id => {
                let mut haz = false;
                for (i, val) in fields.iter().enumerate() {
                    if expr_can_fail(self.p, val)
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
                            if expr_can_fail(self.p, val)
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
                let haz = expr_can_fail(self.p, cond) || t_haz || o_haz;
                if haz {
                    let mut sf = HashSet::new();
                    self.mark_expr_reads(cond, state_locals, &mut sf);
                }
                haz
            }
            ExprKind::Let { local, value, body } => {
                let v_haz = expr_can_fail(self.p, value);
                if v_haz {
                    let mut sf = HashSet::new();
                    self.mark_expr_reads(value, state_locals, &mut sf);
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
            T::Step(..) | T::Branch(..) | T::Past(..) | T::Probability(..) => {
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
            for step in act.body.nodes() {
                match step {
                    Step::Bind { action, .. } => stack.push(*action),
                    Step::Yield(e) => {
                        self.mark_ghost_only_yield_expr(e, &state_locals, state_fields);
                    }
                    _ => {}
                }
            }
        }
    }

    fn mark_ghost_only_yield_expr(
        &mut self,
        e: &Expr,
        state_locals: &HashSet<LocalId>,
        state_fields: &[crate::Field],
    ) {
        let is_self_field = |val: &Expr, idx: usize| -> bool {
            matches!(
                &val.kind,
                ExprKind::Field(base, f)
                    if *f as usize == idx
                        && base.ty == self.state_ty
                        && matches!(base.kind, ExprKind::Local(l) if state_locals.contains(&l))
            )
        };
        match &e.kind {
            ExprKind::Update { base, updates }
                if base.ty == self.state_ty
                    && matches!(base.kind, ExprKind::Local(l) if state_locals.contains(&l)) =>
            {
                let mut writes_non_ghost = false;
                let mut ghost_indices = Vec::new();
                for (path, val) in updates {
                    if let Some(PathStep::Field(f)) = path.first() {
                        let idx = *f as usize;
                        if state_fields[idx].is_ghost() {
                            if !is_self_field(val, idx) {
                                ghost_indices.push(idx);
                            }
                        } else if path.len() > 1 || !is_self_field(val, idx) {
                            writes_non_ghost = true;
                        }
                    } else {
                        writes_non_ghost = true;
                    }
                }
                if !writes_non_ghost {
                    for idx in ghost_indices {
                        self.mark_live(idx);
                    }
                }
            }
            ExprKind::Struct(tid, fields) if *tid == self.state_ty_id => {
                let mut writes_non_ghost = false;
                let mut ghost_indices = Vec::new();
                for (idx, val) in fields.iter().enumerate() {
                    if is_self_field(val, idx) {
                        continue;
                    }
                    if state_fields[idx].is_ghost() {
                        ghost_indices.push(idx);
                    } else {
                        writes_non_ghost = true;
                    }
                }
                if !writes_non_ghost {
                    for idx in ghost_indices {
                        self.mark_live(idx);
                    }
                }
            }
            ExprKind::If { then, otherwise, .. } => {
                self.mark_ghost_only_yield_expr(then, state_locals, state_fields);
                self.mark_ghost_only_yield_expr(otherwise, state_locals, state_fields);
            }
            ExprKind::Let { body, .. } => {
                self.mark_ghost_only_yield_expr(body, state_locals, state_fields);
            }
            ExprKind::Match { arms, .. } => {
                for (_, body) in arms {
                    self.mark_ghost_only_yield_expr(body, state_locals, state_fields);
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

/// Conservative check whether evaluating `expr` can raise any runtime error.
fn expr_can_fail(p: &Program, expr: &Expr) -> bool {
    let mut seen_fns = HashSet::new();
    expr_can_fail_inner(p, expr, &mut seen_fns)
}

fn expr_can_fail_inner(p: &Program, expr: &Expr, seen_fns: &mut HashSet<FnId>) -> bool {
    let mut fails = false;
    expr.visit(&mut |e| {
        if fails {
            return;
        }
        match &e.kind {
            ExprKind::Binary(BinOp::Div | BinOp::Rem, _, _)
            | ExprKind::Index(_, _)
            | ExprKind::Choose { .. }
            | ExprKind::Enabled(..)
            | ExprKind::Map(_) => {
                fails = true;
            }
            ExprKind::Update { updates, .. }
                if updates
                    .iter()
                    .any(|(path, _)| path.iter().any(|ps| matches!(ps, PathStep::Index(_)))) =>
            {
                fails = true;
            }
            ExprKind::Builtin(b, _) => {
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
                    fails = true;
                }
            }
            ExprKind::Binary(BinOp::Add | BinOp::Sub | BinOp::Mul, a, b) => {
                if !expr_is_small_int(p, a) || !expr_is_small_int(p, b) {
                    fails = true;
                }
            }
            ExprKind::Unary(UnOp::Neg, a) => {
                if !expr_is_small_int(p, a) {
                    fails = true;
                }
            }
            ExprKind::Const(cid) => {
                if let Some(val) = &p.consts[cid.index()].value
                    && expr_can_fail_inner(p, val, seen_fns)
                {
                    fails = true;
                }
            }
            ExprKind::Call(fid, _)
                if p.fns[fid.index()].recursive
                    || (seen_fns.insert(*fid)
                        && expr_can_fail_inner(p, &p.fns[fid.index()].body, seen_fns)) =>
            {
                fails = true;
            }
            _ => {}
        }
    });
    fails
}

fn expr_is_small_int(p: &Program, e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Int(v) => v.abs() <= 1_000_000,
        _ => {
            matches!(range_bounds(p, e.ty), Some((lo, hi)) if lo.abs() <= 1_000_000 && hi.abs() <= 1_000_000)
        }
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
                matches!(range_bounds(p, expr.ty), Some((a, b)) if a >= lo && b <= hi)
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
        _ => matches!(range_bounds(p, expr.ty), Some((a, b)) if a >= lo && b <= hi),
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

fn domain_range(p: &Program, dom: &Domain) -> Option<(i64, i64)> {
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
            _ => match p.ty(e.ty) {
                Type::Set(elem) => range_bounds(p, *elem),
                _ => None,
            },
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
        rewrite_expr(
            program,
            &mut f.body,
            state_ty,
            state_ty_id,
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
        rewrite_step(
            program,
            &mut a.body,
            state_ty,
            state_ty_id,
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

fn rewrite_step(
    p: &Program,
    step: &mut Step,
    state_ty: Ty,
    state_ty_id: TypeId,
    live_fields: &[usize],
    old_to_new: &[Option<usize>],
    ok: &mut bool,
) {
    if !*ok {
        return;
    }
    match step {
        Step::Stop => {}
        Step::Yield(e) => rewrite_expr(p, e, state_ty, state_ty_id, live_fields, old_to_new, ok),
        Step::Let { local, value, then } => {
            rewrite_step(p, then, state_ty, state_ty_id, live_fields, old_to_new, ok);
            if !step_uses_local(then, *local) && !expr_can_fail(p, value) {
                let next = (**then).clone();
                *step = next;
            } else {
                rewrite_expr(p, value, state_ty, state_ty_id, live_fields, old_to_new, ok);
            }
        }
        Step::OneOf { domain, then, .. } => {
            if let Domain::Set(e) = domain {
                rewrite_expr(p, e, state_ty, state_ty_id, live_fields, old_to_new, ok);
            }
            rewrite_step(p, then, state_ty, state_ty_id, live_fields, old_to_new, ok);
        }
        Step::Random { domain, outcome, .. } => {
            if let Domain::Set(e) = domain {
                rewrite_expr(p, e, state_ty, state_ty_id, live_fields, old_to_new, ok);
            }
            rewrite_expr(p, outcome, state_ty, state_ty_id, live_fields, old_to_new, ok);
        }
        Step::Any(bs) => {
            for b in bs {
                rewrite_step(p, b, state_ty, state_ty_id, live_fields, old_to_new, ok);
            }
        }
        Step::If { cond, then, otherwise } => {
            rewrite_expr(p, cond, state_ty, state_ty_id, live_fields, old_to_new, ok);
            rewrite_step(p, then, state_ty, state_ty_id, live_fields, old_to_new, ok);
            rewrite_step(p, otherwise, state_ty, state_ty_id, live_fields, old_to_new, ok);
        }
        Step::Match { scrutinee, arms } => {
            rewrite_expr(p, scrutinee, state_ty, state_ty_id, live_fields, old_to_new, ok);
            for (pat, b) in arms {
                rewrite_pat(pat, state_ty_id, live_fields, old_to_new, ok);
                rewrite_step(p, b, state_ty, state_ty_id, live_fields, old_to_new, ok);
            }
        }
        Step::Bind { args, then, .. } => {
            for a in args {
                rewrite_expr(p, a, state_ty, state_ty_id, live_fields, old_to_new, ok);
            }
            rewrite_step(p, then, state_ty, state_ty_id, live_fields, old_to_new, ok);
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

fn rewrite_expr(
    p: &Program,
    expr: &mut Expr,
    state_ty: Ty,
    state_ty_id: TypeId,
    live_fields: &[usize],
    old_to_new: &[Option<usize>],
    ok: &mut bool,
) {
    if !*ok {
        return;
    }
    match &mut expr.kind {
        ExprKind::Field(base, idx) if base.ty == state_ty => {
            rewrite_expr(p, base, state_ty, state_ty_id, live_fields, old_to_new, ok);
            match old_to_new.get(*idx as usize).copied().flatten() {
                Some(new_idx) => *idx = new_idx as u32,
                None => *ok = false,
            }
        }
        ExprKind::Struct(id, fields) if *id == state_ty_id => {
            let mut kept = Vec::with_capacity(live_fields.len());
            for &old_idx in live_fields {
                let mut e = fields[old_idx].clone();
                rewrite_expr(p, &mut e, state_ty, state_ty_id, live_fields, old_to_new, ok);
                kept.push(e);
            }
            *fields = kept;
        }
        ExprKind::Update { base, updates } if base.ty == state_ty => {
            rewrite_expr(p, base, state_ty, state_ty_id, live_fields, old_to_new, ok);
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
            rewrite_expr(p, e, state_ty, state_ty_id, live_fields, old_to_new, ok);
        }
        ExprKind::Binary(_, a, b) | ExprKind::Index(a, b) => {
            rewrite_expr(p, a, state_ty, state_ty_id, live_fields, old_to_new, ok);
            rewrite_expr(p, b, state_ty, state_ty_id, live_fields, old_to_new, ok);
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
                rewrite_expr(p, e, state_ty, state_ty_id, live_fields, old_to_new, ok);
            }
        }
        ExprKind::If { cond, then, otherwise } => {
            rewrite_expr(p, cond, state_ty, state_ty_id, live_fields, old_to_new, ok);
            rewrite_expr(p, then, state_ty, state_ty_id, live_fields, old_to_new, ok);
            rewrite_expr(p, otherwise, state_ty, state_ty_id, live_fields, old_to_new, ok);
        }
        ExprKind::Match { scrutinee, arms } => {
            rewrite_expr(p, scrutinee, state_ty, state_ty_id, live_fields, old_to_new, ok);
            for (pat, b) in arms {
                rewrite_pat(pat, state_ty_id, live_fields, old_to_new, ok);
                rewrite_expr(p, b, state_ty, state_ty_id, live_fields, old_to_new, ok);
            }
        }
        ExprKind::Let { local, value, body } => {
            rewrite_expr(p, body, state_ty, state_ty_id, live_fields, old_to_new, ok);
            if !expr_uses_local(body, *local) && !expr_can_fail(p, value) {
                let next = (**body).clone();
                *expr = next;
            } else {
                rewrite_expr(p, value, state_ty, state_ty_id, live_fields, old_to_new, ok);
            }
        }
        ExprKind::Map(ps) => {
            for (k, v) in ps {
                rewrite_expr(p, k, state_ty, state_ty_id, live_fields, old_to_new, ok);
                rewrite_expr(p, v, state_ty, state_ty_id, live_fields, old_to_new, ok);
            }
        }
        ExprKind::Update { base, updates } => {
            rewrite_expr(p, base, state_ty, state_ty_id, live_fields, old_to_new, ok);
            for (path, v) in updates {
                for ps in path {
                    if let PathStep::Index(ix) = ps {
                        rewrite_expr(p, ix, state_ty, state_ty_id, live_fields, old_to_new, ok);
                    }
                }
                rewrite_expr(p, v, state_ty, state_ty_id, live_fields, old_to_new, ok);
            }
        }
        ExprKind::Quant { binders, body, .. } => {
            for (_, d) in binders {
                if let Domain::Set(e) = d {
                    rewrite_expr(p, e, state_ty, state_ty_id, live_fields, old_to_new, ok);
                }
            }
            rewrite_expr(p, body, state_ty, state_ty_id, live_fields, old_to_new, ok);
        }
        ExprKind::Choose { domain, body, .. } => {
            if let Domain::Set(e) = &mut **domain {
                rewrite_expr(p, e, state_ty, state_ty_id, live_fields, old_to_new, ok);
            }
            rewrite_expr(p, body, state_ty, state_ty_id, live_fields, old_to_new, ok);
        }
        ExprKind::SetOf { binders, filter, value } => {
            for (_, d) in binders {
                if let Domain::Set(e) = d {
                    rewrite_expr(p, e, state_ty, state_ty_id, live_fields, old_to_new, ok);
                }
            }
            if let Some(f) = filter {
                rewrite_expr(p, f, state_ty, state_ty_id, live_fields, old_to_new, ok);
            }
            rewrite_expr(p, value, state_ty, state_ty_id, live_fields, old_to_new, ok);
        }
        ExprKind::MapOf { domain, value, .. } => {
            if let Domain::Set(e) = &mut **domain {
                rewrite_expr(p, e, state_ty, state_ty_id, live_fields, old_to_new, ok);
            }
            rewrite_expr(p, value, state_ty, state_ty_id, live_fields, old_to_new, ok);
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
        T::Step(..) | T::Branch(..) | T::Past(..) | T::Probability(..) => false,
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
        T::All(_, dom, a) | T::Any(_, dom, a) => {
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
        T::Implies(a, b) | T::LeadsTo(a, b) => {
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
    // A local bound by a parameter / `any` / quantifier domain (not an untyped `let` RHS)
    // is already validated against its declared type `val.ty`.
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
                local_defs,
                depth + 1,
            );
        }
        if val.ty == fty {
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
                    local_defs,
                    depth + 1,
                )
            }),
            _ => false,
        },
        _ => false,
    }
}
