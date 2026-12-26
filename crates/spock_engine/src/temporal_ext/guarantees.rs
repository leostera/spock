//! Phase 1 (1-bit `env_ok` monitor) and Phase 2 (general LTL safety-closure powerset DFA)
//! checkers for `Temporal::Guarantees(F, G)` (Abadi–Lamport `-+->`, RFD0027).

use std::collections::{HashMap, VecDeque};

use rustc_hash::{FxHashMap, FxHashSet};

use crate::{
    live::{self, Atom, Automaton, Literal, Ltl, Planner, Pred, STUTTER},
    properties::Formula,
    rt::Error,
    word::Word,
};

use super::lower::{AtomCheck, AtomChecks};
use super::{BeliefSet, EvalCtx, ExtEnding, ExtFailure, SafetySpecFns, StateView, automata};

/// Phase 1: exact 1-bit `env_ok` monitor for safety `guarantees(E, M)`.
///
/// Directly implements `safety_guarantees_iff_monitor` and `envOk_stutter_step` from
/// `TypedTLA/TemporalOps.lean`:
/// 1. Check `PrefExt E σ 0` (`∃ s, InitE(s)`). If false, `E -+-> M` holds vacuously.
/// 2. Check `InitM(s0)` on every initial state `s0`.
/// 3. BFS from `{ s0 ∈ initial | InitE(s0) }` maintaining `env_ok == true`: on every
///    non-stuttering edge `u -> v`, require `StepM(u, v)` and advance `v` iff `StepE(u, v)`.
pub(crate) fn check_safety(
    view: &StateView<'_>,
    lhs: &SafetySpecFns,
    rhs: &SafetySpecFns,
    args: &mut [Word],
    ctx: &mut EvalCtx<'_, '_, '_>,
) -> Result<Option<ExtFailure>, Error> {
    if !env_init_satisfiable(view, lhs, args, ctx)? {
        return Ok(None);
    }

    // Depth 0: since `PrefExt E σ 0` holds, every initial state must satisfy `InitM && InvM`.
    for &u0 in view.initial {
        if !ctx.eval_spec_init(view, rhs, u0, args)? {
            return Ok(Some(ExtFailure {
                states: vec![view.visible_state(u0)],
                ending: ExtEnding::Prefix,
            }));
        }
    }

    // BFS over states reachable with `env_ok == true` (once `env_ok` becomes false, it stays
    // false forever and can never trigger a violation of `MonitorHolds`).
    let n = view.graph.states();
    let mut visited = vec![false; n];
    let mut parent = vec![u32::MAX; n];
    let mut queue = VecDeque::new();

    for &u0 in view.initial {
        if !visited[u0 as usize] && ctx.eval_spec_init(view, lhs, u0, args)? {
            visited[u0 as usize] = true;
            queue.push_back(u0);
        }
    }

    while let Some(u) = queue.pop_front() {
        for &v in view.graph.successors(u) {
            // `u` was reached with `env_ok == true`, so `M` must hold on non-stuttering `u -> v`.
            if !ctx.eval_spec_step(view, rhs, u, v, args)? {
                let path = reconstruct_prefix(u, v, &parent, view);
                return Ok(Some(ExtFailure { states: path, ending: ExtEnding::Prefix }));
            }
            if !visited[v as usize] && ctx.eval_spec_step(view, lhs, u, v, args)? {
                visited[v as usize] = true;
                parent[v as usize] = u;
                queue.push_back(v);
            }
        }
    }

    Ok(None)
}

/// Decides `∃ s, InitE(s) ∧ InvE(s)` (`PrefExt E σ 0` in `TemporalOps.lean`).
fn env_init_satisfiable(
    view: &StateView<'_>,
    lhs: &SafetySpecFns,
    args: &mut [Word],
    ctx: &mut EvalCtx<'_, '_, '_>,
) -> Result<bool, Error> {
    if lhs.init_const_false {
        return Ok(false);
    }
    if lhs.init.is_none() && lhs.inv.is_none() {
        return Ok(true);
    }
    // Witness on any reachable state immediately proves satisfiability.
    for u in 0..view.graph.states() as u32 {
        if ctx.eval_spec_init(view, lhs, u, args)? {
            return Ok(true);
        }
    }
    // No reachable state satisfied `InitE`. If `InitE` does not read `self: State`, then its
    // value on any state is identical to its value on the reachable states checked above.
    if !lhs.init_reads_state {
        return Ok(false);
    }
    // For small finite `State` types, check exact existential satisfiability over all states.
    if let Some(sat_fn) = lhs.init_sat {
        return match view.prod {
            None => ctx.eval_const_bool(sat_fn, args),
            Some(dom) => {
                for x in 0..dom.len {
                    dom.write_pre(x, args);
                    if ctx.eval_const_bool(sat_fn, args)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
        };
    }
    // Large or infinite `State` type where `InitE` reads `self` and is not syntactically false:
    // treat as satisfiable over the full state type.
    Ok(true)
}

fn reconstruct_prefix(u: u32, v: u32, parent: &[u32], view: &StateView<'_>) -> Vec<u32> {
    let mut rev = vec![view.visible_state(v), view.visible_state(u)];
    let mut cur = parent[u as usize];
    while cur != u32::MAX {
        rev.push(view.visible_state(cur));
        cur = parent[cur as usize];
    }
    rev.reverse();
    rev
}

/// Phase 2: exact general LTL `guarantees(F, G)` via Abadi–Lamport safety closure
/// `F -+-> G ≡ C(F) -+-> C(G)`:
/// 1. Build GPVW Büchi automata `A_F` and `A_G` for positive `F` and `G`.
/// 2. Prune dead states via Tarjan SCCs (`automata::live_states`) to obtain exact prefix NFAs
///    for `Pref(F)` and `Pref(G)`.
/// 3. Run on-the-fly powerset DFA BFS over `(u, S_F, S_G)`.
pub(crate) fn check_ltl(
    view: &StateView<'_>,
    name: &str,
    lhs: &Formula,
    rhs: &Formula,
    checks: &AtomChecks,
    args: &mut Vec<Word>,
    ctx: &mut EvalCtx<'_, '_, '_>,
) -> Result<Option<ExtFailure>, Error> {
    let mut planner = Planner::for_formula(name.to_owned());
    let (ltl_f, ltl_g) = {
        let any = (ctx.words)(0);
        let mut env = ctx.env(any);
        let f = live::negate(lhs, args, false, &mut env, &mut planner)?;
        let g = live::negate(rhs, args, false, &mut env, &mut planner)?;
        (f, g)
    };

    // A continuation may leave the reachable graph. Check the full state
    // type for every hidden assignment before pruning any automaton branch.
    let mut constants = HashMap::new();
    let mut tables = vec![None; planner.states.len()];
    let hidden = view.prod.map_or(1, |dom| dom.len);
    let states = match checks.domain {
        Some(f) => live::domain(&mut ctx.env((ctx.words)(0)), f, args)?,
        None => Vec::new(),
    };
    // Keep small truth tables for joint checks. Above the cap we can still
    // test constancy and stop at the first counterexample.
    // A hidden-only formula still needs one row per hidden assignment.
    let width = states.len().max(1);
    let rows = hidden * width;
    let keep = rows <= super::MAX_BELIEF_DOMAIN && planner.states.len() > 1;
    'pred: for (idx, (pred, _)) in planner.states.iter().enumerate() {
        let Some(check) = checks.atoms.get(&pred.f) else { continue };
        let mut args = pred.args.clone();
        view.fill_pre(0, &mut args);
        let val = ctx.eval_state_bool(pred.f, 0, &args)?;
        let mut table = Vec::with_capacity(if keep { rows } else { 0 });
        match check {
            AtomCheck::Independent => {
                for x in 0..hidden {
                    view.fill_pre(x as u32, &mut args);
                    let value = if x == 0 { val } else { ctx.eval_state_bool(pred.f, 0, &args)? };
                    if keep {
                        table.extend(std::iter::repeat_n(value, width));
                    } else if value != val {
                        continue 'pred;
                    }
                }
            }
            AtomCheck::Finite(predicate) => {
                args.insert(0, Word::FALSE);
                for x in 0..hidden {
                    view.fill_pre(x as u32, &mut args[1..]);
                    for &state in &states {
                        args[0] = state;
                        let value = ctx.eval_const_bool(*predicate, &args)?;
                        if keep {
                            table.push(value);
                        } else if value != val {
                            continue 'pred;
                        }
                    }
                }
            }
        }
        if table.iter().any(|&v| v != val) {
            tables[idx] = Some(table);
            continue;
        }
        constants.insert(Atom { step: false, pred: idx as u32 }, val);
    }
    'step: for (idx, (pred, _)) in planner.steps.iter().enumerate() {
        let val = match checks.atoms.get(&pred.f) {
            Some(AtomCheck::Independent) => ctx.eval_step_bool(pred.f, 0, 0, &pred.args)?,
            // On a product edge the hidden assignment can change independently.
            // Only enumerate ordinary edges when State is the full alphabet.
            Some(AtomCheck::Finite(predicate)) if view.prod.is_none() && states.len() > 1 => {
                let mut args = vec![states[0], states[1]];
                args.extend_from_slice(&pred.args);
                let first = ctx.eval_const_bool(*predicate, &args)?;
                for &pre in &states {
                    args[0] = pre;
                    for &post in &states {
                        if pre == post {
                            continue; // Stutter truth is supplied by the temporal operator.
                        }
                        args[1] = post;
                        if ctx.eval_const_bool(*predicate, &args)? != first {
                            continue 'step;
                        }
                    }
                }
                first
            }
            _ => continue,
        };
        constants.insert(Atom { step: true, pred: idx as u32 }, val);
    }
    let ltl_f = fold_const_atoms(&ltl_f, &constants);
    let ltl_g = fold_const_atoms(&ltl_g, &constants);

    let mut aut_f = Automaton::new(&ltl_f);
    let mut aut_g = Automaton::new(&ltl_g);
    prune_infeasible_labels(&mut aut_f, &tables);
    prune_infeasible_labels(&mut aut_g, &tables);
    let live_f = automata::live_states(&aut_f);
    let live_g = automata::live_states(&aut_g);

    // Check `PrefExt F σ 0`: if `A_F` has no live initial state, `F` is unsatisfiable and
    // `F -+-> G` holds vacuously.
    if !aut_f.initial.iter().any(|&q| live_f[q as usize]) {
        return Ok(None);
    }

    let mut cache = PredCache::new(&planner.states, &planner.steps);
    let q_f = aut_f.labels.len();
    let q_g = aut_g.labels.len();

    // Depth 0: every initial state must have a nonempty live subset in `A_G`.
    let limit = ctx.product_limit();
    let mut seen: FxHashSet<(u32, BeliefSet, BeliefSet)> = FxHashSet::default();
    let mut parents: Vec<(u32, Option<usize>)> = Vec::new();
    let mut queue: VecDeque<(usize, u32, BeliefSet, BeliefSet)> = VecDeque::new();

    for &u0 in view.initial {
        let sg0 = init_subset(&aut_g, &live_g, q_g, u0, view, &mut cache, ctx)?;
        if sg0.is_empty() {
            return Ok(Some(ExtFailure {
                states: vec![view.visible_state(u0)],
                ending: ExtEnding::Prefix,
            }));
        }
        let sf0 = init_subset(&aut_f, &live_f, q_f, u0, view, &mut cache, ctx)?;
        if !sf0.is_empty() {
            let key = (u0, sf0.clone(), sg0.clone());
            if seen.insert(key) {
                let idx = parents.len();
                parents.push((u0, None));
                queue.push_back((idx, u0, sf0, sg0));
            }
        }
    }

    while let Some((p_idx, u, sf, sg)) = queue.pop_front() {
        for (v, e) in view.graph.steps(u) {
            let sg_next =
                advance_subset(&aut_g, &live_g, q_g, &sg, u, v, e, view, &mut cache, ctx)?;
            if sg_next.is_empty() {
                let states = trace_from_parents(v, Some(p_idx), &parents, view);
                return Ok(Some(ExtFailure { states, ending: ExtEnding::Prefix }));
            }
            let sf_next =
                advance_subset(&aut_f, &live_f, q_f, &sf, u, v, e, view, &mut cache, ctx)?;
            if !sf_next.is_empty() {
                let key = (v, sf_next.clone(), sg_next.clone());
                if !seen.contains(&key) {
                    if seen.len() as u64 >= limit {
                        return Err(Error::new(format!(
                            "`guarantees` safety-closure product exceeded {limit} states"
                        )));
                    }
                    seen.insert(key);
                    let idx = parents.len();
                    parents.push((v, Some(p_idx)));
                    queue.push_back((idx, v, sf_next, sg_next));
                }
            }
        }
    }

    Ok(None)
}

/// Each label is a conjunction at one instant. All its state literals must
/// admit the same (hidden assignment, State) row. A label with no witness
/// cannot reach an accepting cycle, even via a successor with a witness.
fn prune_infeasible_labels(aut: &mut Automaton, tables: &[Option<Vec<bool>>]) {
    let Some(example) = tables.iter().flatten().next() else { return };
    for (label, next) in aut.labels.iter().zip(&mut aut.next) {
        let constraints = label.iter().filter(|l| !l.atom.step).filter_map(|l| {
            tables[l.atom.pred as usize].as_ref().map(|values| (values, l.positive))
        });
        if constraints.clone().nth(1).is_some()
            && !(0..example.len())
                .any(|i| constraints.clone().all(|(values, positive)| values[i] == positive))
        {
            next.clear();
        }
    }
}

fn fold_const_atoms(ltl: &Ltl, consts: &HashMap<Atom, bool>) -> Ltl {
    match ltl {
        Ltl::True | Ltl::False => ltl.clone(),
        Ltl::Lit { atom, positive, stutter } => {
            let Some(&val) = consts.get(atom) else { return ltl.clone() };
            let holds = val == *positive;
            // A step literal has a separate, already signed value on stutters.
            // Only fold when that agrees with its value on every ordinary edge.
            if stutter.is_some_and(|s| s != holds) {
                return ltl.clone();
            }
            if holds { Ltl::True } else { Ltl::False }
        }
        Ltl::And(ps) => {
            let mut out = Vec::new();
            for p in ps {
                match fold_const_atoms(p, consts) {
                    Ltl::False => return Ltl::False,
                    Ltl::True => {}
                    Ltl::And(qs) => out.extend(qs),
                    q => out.push(q),
                }
            }
            match out.len() {
                0 => Ltl::True,
                1 => out.pop().expect("one"),
                _ => Ltl::And(out),
            }
        }
        Ltl::Or(ps) => {
            let mut out = Vec::new();
            for p in ps {
                match fold_const_atoms(p, consts) {
                    Ltl::True => return Ltl::True,
                    Ltl::False => {}
                    Ltl::Or(qs) => out.extend(qs),
                    q => out.push(q),
                }
            }
            match out.len() {
                0 => Ltl::False,
                1 => out.pop().expect("one"),
                _ => Ltl::Or(out),
            }
        }
        Ltl::Always(p) => match fold_const_atoms(p, consts) {
            Ltl::True => Ltl::True,
            Ltl::False => Ltl::False,
            q => Ltl::Always(Box::new(q)),
        },
        Ltl::Eventually(p) => match fold_const_atoms(p, consts) {
            Ltl::True => Ltl::True,
            Ltl::False => Ltl::False,
            q => Ltl::Eventually(Box::new(q)),
        },
    }
}

struct PredCache<'a> {
    state_preds: &'a [(Pred, String)],
    step_preds: &'a [(Pred, String)],
    state_vals: FxHashMap<(u32, u32), bool>,
    step_vals: FxHashMap<(u32, u32, u32), bool>,
}

impl<'a> PredCache<'a> {
    fn new(state_preds: &'a [(Pred, String)], step_preds: &'a [(Pred, String)]) -> Self {
        Self {
            state_preds,
            step_preds,
            state_vals: FxHashMap::default(),
            step_vals: FxHashMap::default(),
        }
    }

    fn eval_state(
        &mut self,
        pred_id: u32,
        u: u32,
        view: &StateView<'_>,
        ctx: &mut EvalCtx<'_, '_, '_>,
    ) -> Result<bool, Error> {
        if let Some(&v) = self.state_vals.get(&(pred_id, u)) {
            return Ok(v);
        }
        let pred = &self.state_preds[pred_id as usize].0;
        let mut args = pred.args.clone();
        view.fill_pre(u, &mut args);
        let val = ctx.eval_state_bool(pred.f, view.visible_state(u), &args)?;
        self.state_vals.insert((pred_id, u), val);
        Ok(val)
    }

    fn eval_step(
        &mut self,
        pred_id: u32,
        u: u32,
        v: u32,
        view: &StateView<'_>,
        ctx: &mut EvalCtx<'_, '_, '_>,
    ) -> Result<bool, Error> {
        if let Some(&res) = self.step_vals.get(&(pred_id, u, v)) {
            return Ok(res);
        }
        let pred = &self.step_preds[pred_id as usize].0;
        let mut args = pred.args.clone();
        view.fill_pre(u, &mut args);
        view.fill_post(v, &mut args);
        let val =
            ctx.eval_step_bool(pred.f, view.visible_state(u), view.visible_state(v), &args)?;
        self.step_vals.insert((pred_id, u, v), val);
        Ok(val)
    }

    fn state_lits_hold(
        &mut self,
        lits: &[Literal],
        u: u32,
        view: &StateView<'_>,
        ctx: &mut EvalCtx<'_, '_, '_>,
    ) -> Result<bool, Error> {
        for l in lits {
            if !l.atom.step && self.eval_state(l.atom.pred, u, view, ctx)? != l.positive {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn step_lits_hold(
        &mut self,
        lits: &[Literal],
        u: u32,
        v: u32,
        e: u32,
        view: &StateView<'_>,
        ctx: &mut EvalCtx<'_, '_, '_>,
    ) -> Result<bool, Error> {
        for l in lits {
            if !l.atom.step {
                continue;
            }
            let holds = if e == STUTTER {
                l.stutter.expect("step literal under temporal operator")
            } else {
                self.eval_step(l.atom.pred, u, v, view, ctx)? == l.positive
            };
            if !holds {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

fn init_subset(
    aut: &Automaton,
    live: &[bool],
    len: usize,
    u0: u32,
    view: &StateView<'_>,
    cache: &mut PredCache<'_>,
    ctx: &mut EvalCtx<'_, '_, '_>,
) -> Result<BeliefSet, Error> {
    let mut set = BeliefSet::empty(len);
    for &q in &aut.initial {
        if live[q as usize] && cache.state_lits_hold(&aut.labels[q as usize], u0, view, ctx)? {
            set.insert(q as usize);
        }
    }
    Ok(set)
}

#[allow(clippy::too_many_arguments)]
fn advance_subset(
    aut: &Automaton,
    live: &[bool],
    len: usize,
    cur: &BeliefSet,
    u: u32,
    v: u32,
    e: u32,
    view: &StateView<'_>,
    cache: &mut PredCache<'_>,
    ctx: &mut EvalCtx<'_, '_, '_>,
) -> Result<BeliefSet, Error> {
    let mut next = BeliefSet::empty(len);
    for q in cur.iter_ones() {
        if !cache.step_lits_hold(&aut.labels[q], u, v, e, view, ctx)? {
            continue;
        }
        for &q2 in &aut.next[q] {
            if live[q2 as usize]
                && !next.contains(q2 as usize)
                && cache.state_lits_hold(&aut.labels[q2 as usize], v, view, ctx)?
            {
                next.insert(q2 as usize);
            }
        }
    }
    Ok(next)
}

fn trace_from_parents(
    last: u32,
    mut parent: Option<usize>,
    parents: &[(u32, Option<usize>)],
    view: &StateView<'_>,
) -> Vec<u32> {
    let mut rev = vec![view.visible_state(last)];
    while let Some(idx) = parent {
        let (u, prev) = parents[idx];
        rev.push(view.visible_state(u));
        parent = prev;
    }
    rev.reverse();
    rev
}
