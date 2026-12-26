//! Phase 1 (1-bit `env_ok` monitor) and Phase 2 (general LTL safety-closure powerset DFA)
//! checkers for `Temporal::Guarantees(F, G)` (Abadi–Lamport `-+->`, RFD0027).

mod classes;

use std::collections::{HashMap, VecDeque};

use rustc_hash::{FxHashMap, FxHashSet};

use crate::{
    live::{self, Atom, Automaton, Literal, Ltl, Planner, Pred, STUTTER},
    properties::Formula,
    rt::Error,
    word::Word,
};

use super::lower::{AtomCheck, AtomChecks, IntegerGuard};
use super::{BeliefSet, EvalCtx, ExtEnding, ExtFailure, SafetySpecFns, StateView, automata};

/// Phase 1: exact 1-bit `env_ok` monitor for safety `guarantees(E, M)`.
///
/// Directly implements `safety_guarantees_iff_monitor` and `envOk_stutter_step` from
/// `TypedTLA/TemporalOps.lean`:
/// 1. Check `PrefExt E σ 0` (`∃ s, InitE(s)`). If false, `E -+-> M` holds vacuously.
/// 2. Check `InitM(s0)` on every fair-extendible initial state `s0`.
/// 3. BFS from `{ s0 ∈ initial | InitE(s0) }` maintaining `env_ok == true`: on every
///    fair-extendible non-stuttering edge `u -> v`, require `StepM(u, v)` and advance `v` iff `StepE(u, v)`.
pub(crate) fn check_safety(
    view: &StateView<'_>,
    lhs: &SafetySpecFns,
    rhs: &SafetySpecFns,
    args: &mut [Word],
    ctx: &mut EvalCtx<'_, '_, '_>,
) -> Result<Option<ExtFailure>, Error> {
    if lhs.initial_witness == Some(false) {
        return Ok(None);
    }

    // Depth 0: since `PrefExt E σ 0` holds, every fair-extendible initial state must satisfy `InitM && InvM`.
    for &u0 in view.initial {
        if !ctx.fair.admits_suffix(view, u0) {
            continue;
        }
        let requirement = ctx.eval_spec_init(view, rhs, u0, args);
        if !matches!(requirement, Ok(true)) {
            // Only a failed initial requirement needs a witness for the
            // empty prefix. Later failures already have a concrete history.
            if !env_init_satisfiable(view, lhs, args, ctx)? {
                return Ok(None);
            }
            requirement?;
            return Ok(Some(ExtFailure {
                states: vec![view.visible_state(u0)],
                ending: ExtEnding::Prefix,
            }));
        }
    }

    // BFS over states reachable with `env_ok == true` (once `env_ok` becomes false, it stays
    // false forever and can never trigger a violation of `MonitorHolds`).
    let n = view.states();
    let mut visited = vec![false; n];
    let mut parent = vec![u32::MAX; n];
    let mut queue = VecDeque::new();

    for &u0 in view.initial {
        if !ctx.fair.admits_suffix(view, u0) {
            continue;
        }
        if !visited[u0 as usize] && ctx.eval_spec_init(view, lhs, u0, args)? {
            visited[u0 as usize] = true;
            queue.push_back(u0);
        }
    }

    while let Some(u) = queue.pop_front() {
        for v in view.successors(u) {
            if !ctx.fair.admits_suffix(view, v) {
                continue;
            }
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
    if let Some(decision) = lhs.initial_witness {
        return Ok(decision);
    }
    if lhs.init.is_none() && lhs.inv.is_none() {
        return Ok(true);
    }
    // Witness on any reachable state immediately proves satisfiability.
    for u in 0..view.states() as u32 {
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
    Err(Error::new(
        "`guarantees` is inconclusive: cannot establish a typed initial environment witness",
    ))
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

/// Phase 2: general LTL `guarantees(F, G)` via Abadi–Lamport safety closure
/// `F -+-> G ≡ C(F) -+-> C(G)`:
/// 1. Build GPVW Büchi automata `A_F` and `A_G` for positive `F` and `G`.
/// 2. Prune dead states via Tarjan SCCs (`automata::live_states`) to bound the prefix languages
///    `Pref(F)` and `Pref(G)`.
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
    if !view.initial.iter().any(|&u| ctx.fair.admits_suffix(view, u)) {
        return Ok(None);
    }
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
    let hidden = view.prod.map_or(1, |dom| dom.len);
    let mut states = match checks.domain {
        Some(f) => live::domain(&mut ctx.env((ctx.words)(0)), f, args)?,
        None => Vec::new(),
    };
    // Keep the joint truth table even when State × hidden is larger
    // than the hidden domain limit. The entry budget below bounds the
    // actual allocation. A constancy check alone loses correlations.
    const MAX_TABLE_ENTRIES: usize = 1 << 22;
    let required_states = planner
        .states
        .iter()
        .filter(|(p, _)| {
            matches!(checks.atoms.get(&p.f), Some(AtomCheck::Independent | AtomCheck::Finite(_)))
        })
        .count();
    // A probe may be the only reason to enumerate State. Preserve the
    // hidden-only representation if expanding mandatory rows would overflow.
    if !checks.required_domain
        && (states.len() * hidden).saturating_mul(required_states) > MAX_TABLE_ENTRIES
    {
        states.clear();
    }
    let width = states.len().max(1);
    let rows = hidden * width;
    let pairs = if states.is_empty() { 0 } else { rows.saturating_mul(rows) };
    let state_entries = rows.saturating_mul(required_states);
    // Uniform steps have one value on every distinct pair, regardless of domain size.
    let dense_steps = planner
        .steps
        .iter()
        .filter(|(p, _)| matches!(checks.atoms.get(&p.f), Some(AtomCheck::Finite(_))))
        .count();
    let required = state_entries.saturating_add(pairs.saturating_mul(dense_steps));
    let Some(mut remaining) = MAX_TABLE_ENTRIES.checked_sub(required) else {
        return Err(Error::new(
            "guarantees continuation truth tables exceed the finite product limit",
        ));
    };
    // Reserve a whole probe, including the cost of a failed attempt. Never
    // cache a speculative error or retain a partial table as evidence.
    let mut reserve_probe = |entries: usize| {
        if entries > remaining {
            return false;
        }
        remaining -= entries;
        true
    };
    let mut tables = vec![None; planner.states.len()];
    'state: for (idx, (pred, _)) in planner.states.iter().enumerate() {
        let Some(check) = checks.atoms.get(&pred.f) else { continue };
        let probe = matches!(check, AtomCheck::Probe(_));
        if probe && (states.is_empty() || !reserve_probe(rows)) {
            continue;
        }
        let mut args = pred.args.clone();
        let mut table = Vec::with_capacity(rows);
        match check {
            AtomCheck::Independent => {
                for x in 0..hidden {
                    view.fill_pre(x as u32, &mut args);
                    let value = ctx.eval_state_bool(pred.f, 0, &args)?;
                    table.extend(std::iter::repeat_n(value, width));
                }
            }
            AtomCheck::Finite(predicate) | AtomCheck::Probe(predicate) => {
                args.insert(0, Word::FALSE);
                for x in 0..hidden {
                    view.fill_pre(x as u32, &mut args[1..]);
                    for &state in &states {
                        args[0] = state;
                        match ctx.eval_const_bool(*predicate, &args) {
                            Ok(value) => table.push(value),
                            Err(_) if probe => continue 'state,
                            Err(err) => return Err(err),
                        }
                    }
                }
            }
        }
        let Some(&val) = table.first() else { continue };
        if table.iter().any(|&v| v != val) {
            tables[idx] = Some(table);
            continue;
        }
        constants.insert(Atom { step: false, pred: idx as u32 }, val);
    }
    let mut step_tables = vec![StepTable::Partial; planner.steps.len()];
    'step: for (idx, (pred, _)) in planner.steps.iter().enumerate() {
        let atom = Atom { step: true, pred: idx as u32 };
        let check = checks.atoms.get(&pred.f);
        let probe = matches!(check, Some(AtomCheck::Probe(_)));
        if probe && !reserve_probe(pairs) {
            continue;
        }
        match check {
            Some(AtomCheck::Independent) => {
                let val = ctx.eval_step_bool(pred.f, 0, 0, &pred.args)?;
                constants.insert(atom, val);
                step_tables[idx] = StepTable::Uniform(val);
            }
            Some(AtomCheck::Finite(predicate) | AtomCheck::Probe(predicate)) if pairs != 0 => {
                let mut args = vec![Word::FALSE; 2];
                args.extend_from_slice(&pred.args);
                let mut values = vec![false; pairs];
                let mut first = None;
                let mut constant = true;
                // Unrestricted continuations may change either component or
                // both. Only equality of the full pair is a stutter. Install
                // binder values once per hidden pair, outside the State loops.
                for pre in 0..hidden {
                    view.fill_pre(pre as u32, &mut args[2..]);
                    for post in 0..hidden {
                        view.fill_post(post as u32, &mut args[2..]);
                        for (i, &s) in states.iter().enumerate() {
                            let x = pre * width + i;
                            args[0] = s;
                            for (j, &t) in states.iter().enumerate() {
                                let y = post * width + j;
                                if x == y {
                                    continue;
                                }
                                args[1] = t;
                                let value = match ctx.eval_const_bool(*predicate, &args) {
                                    Ok(value) => value,
                                    Err(_) if probe => continue 'step,
                                    Err(err) => return Err(err),
                                };
                                values[x * rows + y] = value;
                                constant &= *first.get_or_insert(value) == value;
                            }
                        }
                    }
                }
                if constant && let Some(val) = first {
                    constants.insert(atom, val);
                    step_tables[idx] = StepTable::Uniform(val);
                } else {
                    step_tables[idx] = StepTable::Dense(values);
                }
            }
            _ => {}
        }
    }
    let ltl_f = fold_const_atoms(&ltl_f, &constants);
    let ltl_g = fold_const_atoms(&ltl_g, &constants);

    let mut aut_f = Automaton::new(&ltl_f);
    let mut aut_g = Automaton::new(&ltl_g);
    let integer: Vec<_> = planner.states.iter().map(|(p, _)| checks.integer.get(&p.f)).collect();
    prune_infeasible_labels(&mut aut_f, &tables, &integer);
    prune_infeasible_labels(&mut aut_g, &tables, &integer);
    let classifier = Classifier { checks, planner: &planner, tables: &tables, steps: &step_tables };
    let live_f = classifier.continuations(&mut aut_f, &states, view, ctx)?;
    let live_g = classifier.continuations(&mut aut_g, &states, view, ctx)?;

    // Check `PrefExt F σ 0`: if `A_F` has no live initial state, `F` is unsatisfiable and
    // `F -+-> G` holds vacuously.
    if !aut_f.initial.iter().any(|&q| live_f.can_start(q as usize)) {
        return Ok(None);
    }

    let mut cache = PredCache::new(&planner.states, &planner.steps);
    let q_f = aut_f.labels.len();
    let q_g = aut_g.labels.len();

    // Pass only when every possible F prefix has a witnessed G extension.
    // A counterexample needs a witnessed F prefix and no possible G extension.
    // Keep looking after an undecided prefix: a later failure can be decisive.
    let mut undecided = false;
    // Depth 0: every fair-extendible initial state must have a nonempty live subset in `A_G`.
    let limit = ctx.product_limit();
    let mut seen: FxHashSet<(u32, BeliefSet, BeliefSet)> = FxHashSet::default();
    let mut parents: Vec<(u32, Option<usize>)> = Vec::new();
    let mut queue: VecDeque<(usize, u32, BeliefSet, BeliefSet)> = VecDeque::new();

    for &u0 in view.initial {
        if !ctx.fair.admits_suffix(view, u0) {
            continue;
        }
        let sg0 = init_subset(&aut_g, &live_g, q_g, u0, view, &mut cache, ctx)?;
        let initial_failure =
            || Some(ExtFailure { states: vec![view.visible_state(u0)], ending: ExtEnding::Prefix });
        // An exact live initial control witnesses F on the empty prefix,
        // even if no observed initial state can start that behavior.
        if sg0.is_empty() && live_f.exact() {
            return Ok(initial_failure());
        }
        let sf0 = init_subset(&aut_f, &live_f, q_f, u0, view, &mut cache, ctx)?;
        if sg0.is_empty() && live_f.witnessed(&aut_f, &sf0, u0, &cache) {
            return Ok(initial_failure());
        }
        undecided |= !live_g.witnessed(&aut_g, &sg0, u0, &cache);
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
        for (v, e) in view.steps(u) {
            if !ctx.fair.admits_suffix(view, v) {
                continue;
            }
            let sg_next =
                advance_subset(&aut_g, &live_g, q_g, &sg, u, v, e, view, &mut cache, ctx)?;
            if sg_next.is_empty() && live_f.witnessed(&aut_f, &sf, u, &cache) {
                let states = trace_from_parents(v, Some(p_idx), &parents, view);
                return Ok(Some(ExtFailure { states, ending: ExtEnding::Prefix }));
            }
            undecided |= !live_g.witnessed(&aut_g, &sg_next, v, &cache);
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

    if undecided {
        return Err(Error::new(
            "`guarantees` is inconclusive: cannot establish a typed continuation for this prefix",
        ));
    }
    Ok(None)
}

/// For step formulas, two adjacent edges must agree on the shared State.
/// A live control state alone can overapproximate prefix extensibility.
enum Continuations {
    Control(Vec<bool>),
    /// Relaxed control liveness is a necessary condition only.
    Possible(Vec<bool>),
    Concrete {
        live: Vec<bool>,
        width: usize,
        rows: Vec<usize>,
    },
}

impl Continuations {
    fn exact(&self) -> bool {
        !matches!(self, Self::Possible(_))
    }

    fn witnessed(
        &self,
        aut: &Automaton,
        subset: &BeliefSet,
        u: u32,
        cache: &PredCache<'_>,
    ) -> bool {
        if subset.is_empty() {
            return false;
        }
        if self.exact() {
            return true;
        }
        // Every reached control has a concrete prefix. An accepting suffix
        // that repeats the last valuation extends it without speculatively
        // evaluating a partial predicate. Missing facts give no evidence.
        let mut next = aut.next.clone();
        for (edges, label) in next.iter_mut().zip(&aut.labels) {
            if !label.iter().all(|l| {
                if l.atom.step {
                    l.stutter == Some(true)
                } else {
                    cache.state_vals.get(&(l.atom.pred, u)) == Some(&l.positive)
                }
            }) {
                edges.clear();
            }
        }
        let live = automata::live_product_states(&next, &aut.accepting, 1);
        subset.iter_ones().any(|q| live[q])
    }

    /// The empty prefix may start at any valuation, including unreachable ones.
    fn can_start(&self, q: usize) -> bool {
        match self {
            Self::Control(live) | Self::Possible(live) => live[q],
            Self::Concrete { live, width, .. } => {
                live[q * width..(q + 1) * width].iter().any(|&b| b)
            }
        }
    }

    /// A nonempty prefix fixes the last valuation.
    fn allows(&self, q: usize, u: u32) -> bool {
        match self {
            Self::Control(live) | Self::Possible(live) => live[q],
            Self::Concrete { live, width, rows } => live[q * width + rows[u as usize]],
        }
    }
}

#[derive(Clone)]
enum StepTable {
    Partial,
    Uniform(bool),
    Dense(Vec<bool>),
}

struct Classifier<'a> {
    checks: &'a AtomChecks,
    planner: &'a Planner,
    tables: &'a [Option<Vec<bool>>],
    steps: &'a [StepTable],
}

impl Classifier<'_> {
    fn continuations(
        &self,
        aut: &mut Automaton,
        states: &[Word],
        view: &StateView<'_>,
        ctx: &EvalCtx<'_, '_, '_>,
    ) -> Result<Continuations, Error> {
        let state_tables = self.tables;
        let step_tables = self.steps;
        if !aut.labels.iter().flatten().any(|l| l.atom.step) {
            // A state-only suffix chooses an independent valuation on each
            // letter. The tables and joint solver have already ruled out
            // impossible rows. Hidden-only tables share no visible fields.
            let complete = aut.labels.iter().zip(&aut.next).all(|(label, next)| {
                if next.is_empty() {
                    return true;
                }
                let mut visible = label.iter().filter_map(|l| {
                    let i = l.atom.pred as usize;
                    self.tables[i].is_none().then(|| self.planner.states[i].0.f)
                });
                let Some(first) = visible.next() else {
                    return true;
                };
                if self.checks.remainder.contains(&first) {
                    return visible.next().is_none();
                }
                std::iter::once(first).chain(visible).all(|f| self.checks.integer.contains_key(&f))
            });
            let live = automata::live_states(aut);
            return Ok(if complete {
                Continuations::Control(live)
            } else {
                Continuations::Possible(live)
            });
        }
        if states.is_empty() {
            return Ok(self
                .partition(aut, view, ctx)?
                .unwrap_or_else(|| Continuations::Possible(automata::live_states(aut))));
        }
        let hidden = view.prod.map_or(1, |dom| dom.len);
        let width = states.len() * hidden;
        let step = |l: &Literal| &step_tables[l.atom.pred as usize];
        // Partial atoms must remain lazy, even on hidden-only transitions.
        if aut.labels.iter().flatten().any(|l| {
            if l.atom.step {
                matches!(step(l), StepTable::Partial)
            } else {
                state_tables[l.atom.pred as usize].is_none()
            }
        }) {
            return Ok(Continuations::Possible(automata::live_states(aut)));
        }

        // Without state tests or pair-dependent steps every valuation has the
        // same choices: stay, or move if the alphabet has at least two elements.
        // All literals in a label must agree on that one choice. The successor
        // can make its own choice from any endpoint, so control alone is exact.
        if aut
            .labels
            .iter()
            .flatten()
            .all(|l| l.atom.step && matches!(step(l), StepTable::Uniform(_)))
        {
            for (label, next) in aut.labels.iter().zip(&mut aut.next) {
                let stay = label.iter().all(|l| l.stutter.expect("signed step stutter"));
                let change = width > 1
                    && label
                        .iter()
                        .all(|l| matches!(step(l), StepTable::Uniform(v) if *v == l.positive));
                if !stay && !change {
                    next.clear();
                }
            }
            return Ok(Continuations::Control(automata::live_states(aut)));
        }

        check_size(aut, width)?;
        // Every enumerable State is a tuple of ordinary field slots. The finite
        // domain excludes maps, the only fields that can span multiple slots.
        let index: FxHashMap<_, _> =
            states.iter().enumerate().map(|(i, &word)| (ctx.store.words(word), i)).collect();
        // The observed graph uses visible_id * hidden + assignment. Tables
        // instead enumerate every State within an assignment, including values
        // absent from the observed graph.
        let rows = (0..view.states())
            .map(|u| {
                let visible = view.visible_state(u as u32);
                let i = index.get((ctx.words)(visible)).copied().ok_or_else(|| {
                    Error::new("reachable State is missing from the continuation domain")
                })?;
                Ok::<_, Error>((u % hidden) * states.len() + i)
            })
            .collect::<Result<Vec<_>, _>>()?;

        Ok(product(
            aut,
            width,
            rows,
            |i, x| state_tables[i].as_ref().expect("complete truth tables")[x],
            |i, x, y| match &step_tables[i] {
                StepTable::Uniform(v) => *v,
                StepTable::Dense(table) => table[x * width + y],
                StepTable::Partial => unreachable!("complete truth tables"),
            },
        ))
    }
}

fn check_size(aut: &Automaton, width: usize) -> Result<(), Error> {
    // Bound the dense product before allocating adjacency or traversing pairs.
    const MAX_EDGES: usize = 1 << 22;
    let nodes = aut.labels.len().saturating_mul(width);
    let edges =
        aut.next.iter().map(Vec::len).sum::<usize>().saturating_mul(width.saturating_mul(width));
    if nodes > super::DEFAULT_PRODUCT_LIMIT as usize || edges > MAX_EDGES {
        return Err(Error::new("guarantees continuation graph exceeds the finite product limit"));
    }

    Ok(())
}

fn product(
    aut: &Automaton,
    width: usize,
    rows: Vec<usize>,
    state: impl Fn(usize, usize) -> bool,
    step: impl Fn(usize, usize, usize) -> bool,
) -> Continuations {
    let nodes = aut.labels.len() * width;
    let mut valid = vec![false; nodes];
    for (q, label) in aut.labels.iter().enumerate() {
        for x in 0..width {
            valid[q * width + x] =
                label.iter().all(|l| l.atom.step || state(l.atom.pred as usize, x) == l.positive);
        }
    }
    let mut next = vec![Vec::new(); nodes];
    for (q, successors) in aut.next.iter().enumerate() {
        if successors.is_empty() {
            continue;
        }
        let label = &aut.labels[q];
        for x in 0..width {
            let from = q * width + x;
            if !valid[from] {
                continue;
            }
            for y in 0..width {
                let allowed = label.iter().filter(|l| l.atom.step).all(|l| {
                    if x == y {
                        l.stutter.expect("signed step stutter")
                    } else {
                        step(l.atom.pred as usize, x, y) == l.positive
                    }
                });
                if allowed {
                    for &q2 in successors {
                        let to = q2 as usize * width + y;
                        if valid[to] {
                            next[from].push(to as u32);
                        }
                    }
                }
            }
        }
    }
    let live = automata::live_product_states(&next, &aut.accepting, width);
    Continuations::Concrete { live, width, rows }
}

/// Each label is a conjunction at one instant. All its state literals must
/// admit the same (hidden assignment, State) row. A label with no witness
/// cannot reach an accepting cycle, even via a successor with a witness.
fn prune_infeasible_labels(
    aut: &mut Automaton,
    tables: &[Option<Vec<bool>>],
    integer: &[Option<&IntegerGuard>],
) {
    let example = tables.iter().flatten().next();
    for (label, next) in aut.labels.iter().zip(&mut aut.next) {
        let guards = label
            .iter()
            .filter(|l| !l.atom.step)
            .filter_map(|l| integer[l.atom.pred as usize].map(|g| (g, l.positive)));
        if guards.clone().nth(1).is_some() && !IntegerGuard::compatible(guards) {
            next.clear();
            continue;
        }
        let Some(example) = example else { continue };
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
    live: &Continuations,
    len: usize,
    u0: u32,
    view: &StateView<'_>,
    cache: &mut PredCache<'_>,
    ctx: &mut EvalCtx<'_, '_, '_>,
) -> Result<BeliefSet, Error> {
    let mut set = BeliefSet::empty(len);
    for &q in &aut.initial {
        if live.allows(q as usize, u0)
            && cache.state_lits_hold(&aut.labels[q as usize], u0, view, ctx)?
        {
            set.insert(q as usize);
        }
    }
    Ok(set)
}

#[allow(clippy::too_many_arguments)]
fn advance_subset(
    aut: &Automaton,
    live: &Continuations,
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
            if live.allows(q2 as usize, v)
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
