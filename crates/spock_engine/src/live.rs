//! Liveness under fairness (RFD0006): after the safety search, each liveness part of a
//! property is checked on the graph the search found, in memory.
//!
//! A behavior of the model is a path through the graph, where every state may also step to
//! itself (a stutter), that satisfies the fairness. A part `P` is violated when some behavior
//! satisfies `!P`. The check builds a generalized Büchi automaton for `!P` by the tableau
//! construction of Gerth, Peled, Vardi and Wolper, searches the product of the graph and the
//! automaton with Tarjan's algorithm, and looks for a component that has a cycle, meets every
//! acceptance set, and satisfies the fairness:
//! - `weakly_fair(a)`: a state of the component where `a` isn't enabled, or a step in it that
//!   takes `a`;
//! - `strongly_fair(a)`: a step in it that takes `a`, or no state of it where `a` is enabled.
//!   A component that fails only this is searched again without the states where `a` is
//!   enabled (Emerson and Lei).
//!
//! It runs in steps: [`plan`] finds the predicates the parts and the fairness need, on one
//! thread; the workers evaluate the parts' on every state and step of the graph, as TLC does
//! during its search ([`Job`]); then, for each part, [`PartSearch`] finds the components that
//! violate it if fair, the workers evaluate the fairness's predicates in those, and it looks
//! for a fair one.
//!
//! A step predicate in a temporal formula is TLA's `[P]_state` under `always`, which a stutter
//! satisfies, and `<<P>>_state` under `eventually`, which a stutter doesn't, as `always` of a
//! step is a step property (RFD0001). A step predicate under neither is an error, as in TLA+.
//! So every formula is insensitive to stuttering, and a lasso's stutters can be left out.
//!
//! The result is the same with any number of workers: the graph's states are numbered in the
//! search's order, their steps are sorted, an error is the one in the first state, and the
//! search runs in that order.

use std::{
    collections::{BTreeSet, HashMap, VecDeque},
    ops::Range,
    sync::{
        Arc, Mutex,
        atomic::{AtomicU64, AtomicUsize, Ordering},
    },
};

use rustc_hash::FxHashMap;
use spock_ir::FnId;

use crate::{
    code::Param,
    properties::{Fair, Formula, Live},
    rt::{Error, Heap},
    store::Store,
    vm::Vm,
    word::Word,
};

mod continuations;
pub(crate) use continuations::Continuations;

/// The states the search found and the steps between them, by the states' numbers.
pub(crate) struct Graph {
    /// Where each state's successors start in `succ`, and one past the last state's.
    start: Vec<u32>,
    /// Each state's successors, sorted, without the state itself: every state stutters.
    succ: Vec<u32>,
}

/// A step of the graph: the index of a step in [`Graph::succ`], or a stutter.
pub(crate) const STUTTER: u32 = u32::MAX;

impl Graph {
    /// The graph of `states` states, numbered `0..states`, and `steps` between them, given
    /// as pairs in any order, with repeats and stutters.
    ///
    /// The steps are bucketed by their source, a counting sort, and then each state's few
    /// successors are sorted, so it takes time linear in the steps rather than a sort of
    /// them all.
    pub fn new(states: usize, steps: &[(u32, u32)]) -> Graph {
        let mut start = vec![0u32; states + 1];
        for &(s, t) in steps {
            if s != t {
                start[s as usize + 1] += 1;
            }
        }
        for s in 0..states {
            start[s + 1] += start[s];
        }
        let mut fill = start.clone();
        let mut succ = vec![0u32; start[states] as usize];
        for &(s, t) in steps {
            if s != t {
                succ[fill[s as usize] as usize] = t;
                fill[s as usize] += 1;
            }
        }
        // Sorts and dedups each state's successors, packing them down: `at` never passes `k`,
        // and `start[s + 1]` is read before it is rewritten.
        let mut at = 0;
        for s in 0..states {
            let (lo, hi) = (start[s] as usize, start[s + 1] as usize);
            succ[lo..hi].sort_unstable();
            let first = at;
            start[s] = first as u32;
            for k in lo..hi {
                if at == first || succ[at - 1] != succ[k] {
                    succ[at] = succ[k];
                    at += 1;
                }
            }
        }
        start[states] = at as u32;
        succ.truncate(at);
        Graph { start, succ }
    }

    pub fn states(&self) -> usize {
        self.start.len() - 1
    }

    /// The non-stuttering successors, for the branching-time check.
    pub fn successors(&self, s: u32) -> &[u32] {
        &self.succ[self.edges(s)]
    }

    /// The same edges, reversed, for the backward CTL searches.
    pub fn reverse(&self) -> Graph {
        let n = self.states();
        let mut start = vec![0; n + 1];
        for &t in &self.succ {
            start[t as usize + 1] += 1;
        }
        for s in 0..n {
            start[s + 1] += start[s];
        }
        let mut fill = start.clone();
        let mut succ = vec![0; self.succ.len()];
        for s in 0..n as u32 {
            for &t in self.successors(s) {
                succ[fill[t as usize] as usize] = s;
                fill[t as usize] += 1;
            }
        }
        Graph { start, succ }
    }

    /// The steps of `s`, as indices of `succ`.
    pub(crate) fn edges(&self, s: u32) -> Range<usize> {
        self.start[s as usize] as usize..self.start[s as usize + 1] as usize
    }

    /// The states `s` steps to, each with its step, the stutter included, in order.
    pub(crate) fn steps(&self, s: u32) -> impl Iterator<Item = (u32, u32)> + '_ {
        let edges = self.edges(s);
        let at = edges.start + self.succ[edges.clone()].partition_point(|t| *t < s);
        let step = |e: usize| (self.succ[e], e as u32);
        (edges.start..at)
            .map(step)
            .chain(std::iter::once((s, STUTTER)))
            .chain((at..edges.end).map(step))
    }

    /// The `k`th of [`Graph::steps`], if there are that many.
    fn step(&self, s: u32, k: u32) -> Option<(u32, u32)> {
        let edges = self.edges(s);
        let k = k as usize;
        if k > edges.len() {
            return None;
        }
        let below = self.succ[edges.clone()].partition_point(|t| *t < s);
        Some(match k.cmp(&below) {
            std::cmp::Ordering::Less => (self.succ[edges.start + k], (edges.start + k) as u32),
            std::cmp::Ordering::Equal => (s, STUTTER),
            std::cmp::Ordering::Greater => {
                (self.succ[edges.start + k - 1], (edges.start + k - 1) as u32)
            }
        })
    }
}

#[cfg(test)]
mod tests {
    use super::Graph;

    #[test]
    fn state_masks_match_individual_labels_across_word_boundaries() {
        use super::{Bits, Values};

        for n in [0, 1, 63, 64, 65, 127, 128, 129] {
            let graph = Graph::new(n, &[]);
            let states = [Bits::new(n), Bits::new(n)];
            for i in 0..n.div_ceil(64) {
                states[1].set_word(i, 0xa507_80fd_912d_f803u64.rotate_left(i as u32));
            }
            let values = Values { graph: &graph, states: &states, steps: &[] };
            for pred in [0, 1] {
                let expected: Vec<_> = (0..n as u32).map(|s| values.state(pred, s)).collect();
                assert_eq!(values.state_mask(pred), expected);
            }
        }
    }

    /// The graph `Graph::new` should build: every state's successors sorted and unique,
    /// without the state itself.
    fn obvious(states: usize, steps: &[(u32, u32)]) -> (Vec<u32>, Vec<u32>) {
        let mut start = vec![0];
        let mut succ = Vec::new();
        for s in 0..states as u32 {
            let mut next: Vec<u32> =
                steps.iter().filter(|(a, b)| *a == s && *b != s).map(|(_, b)| *b).collect();
            next.sort_unstable();
            next.dedup();
            succ.extend(next);
            start.push(succ.len() as u32);
        }
        (start, succ)
    }

    #[test]
    fn a_graph_has_each_states_successors_sorted_once_without_stutters() {
        // A small generator, so the steps come in every order, with repeats and stutters,
        // and some states have none.
        let mut seed = 7u64;
        let mut next = |n: u64| {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            ((seed >> 33) % n) as u32
        };
        for states in [1, 2, 5, 40] {
            for _ in 0..50 {
                let count = next(4 * states as u64 + 1) as usize;
                let steps: Vec<(u32, u32)> =
                    (0..count).map(|_| (next(states as u64), next(states as u64))).collect();
                let graph = Graph::new(states, &steps);
                assert_eq!((graph.start, graph.succ), obvious(states, &steps), "{steps:?}");
            }
        }
    }
}

/// A behavior that violates a part: `states` from an initial state, the last of which steps
/// back to `states[back_to]` forever.
pub(crate) struct Lasso {
    pub name: String,
    pub states: Vec<u32>,
    pub back_to: usize,
}

/// A predicate to evaluate on every state or step: `f` with its arguments after the states.
#[derive(Clone, PartialEq, Eq, Hash)]
pub(crate) struct Pred {
    pub f: FnId,
    pub args: Vec<Word>,
}

/// An atom of a formula: a predicate of a state, or of a step, by its index in [`Plan`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct Atom {
    pub step: bool,
    pub pred: u32,
}

/// What planning needs from the search, to evaluate the domains of binders.
pub(crate) struct Env<'a, 'c, 's> {
    pub params: &'c HashMap<FnId, Param>,
    pub store: &'s Store,
    pub heap: &'a mut Heap<'s>,
    pub vm: &'a mut Vm<'c, 's>,
    /// The words of any state: a domain reads none.
    pub any: &'a [Word],
}

/// What the check evaluates, and how it searches.
pub(crate) struct Plan {
    parts: Vec<Part>,
    /// The predicates of a state, and of a step, each with what to say if it fails.
    states: Vec<(Pred, String)>,
    steps: Vec<(Pred, String)>,
    /// The predicates the parts' formulas use, by index.
    formula_states: Vec<u32>,
    formula_steps: Vec<u32>,
}

/// A part of a property, as the automaton of the behaviors that violate it.
struct Part {
    /// Original index in Live::properties, before splitting conjunctions and quantifiers.
    owner: usize,
    name: String,
    automaton: Automaton,
    /// Model fairness plus any fairness conjuncts extracted from the negated property.
    fair: Vec<FairInstance>,
}

/// A fairness, for one combination of its binders, by its predicates.
#[derive(Clone)]
pub(crate) struct FairInstance {
    pub strong: bool,
    /// The state predicate; holds when the action is enabled if `enabled_positive`, or when
    /// disabled if `!enabled_positive`.
    pub enabled: u32,
    pub enabled_positive: bool,
    /// The step predicate: the step is such a step of the action.
    pub taken: u32,
    pub taken_positive: bool,
}

/// Builds a [`Plan`]: the predicates found so far, and which property they are for.
#[derive(Default)]
pub(crate) struct Planner {
    pub states: Vec<(Pred, String)>,
    pub steps: Vec<(Pred, String)>,
    ids: HashMap<(bool, Pred), u32>,
    pub what: String,
    /// Whether the atoms are of a part's formula, and those that are.
    pub formula: bool,
    pub formula_states: BTreeSet<u32>,
    pub formula_steps: BTreeSet<u32>,
}

impl Planner {
    pub(crate) fn for_formula(what: String) -> Self {
        Self { what, formula: true, ..Self::default() }
    }

    pub(crate) fn atom(&mut self, f: FnId, step: bool, args: &[Word]) -> Atom {
        let pred = Pred { f, args: args.to_vec() };
        let list = if step { &mut self.steps } else { &mut self.states };
        let next = list.len() as u32;
        let pred = *self.ids.entry((step, pred.clone())).or_insert_with(|| {
            list.push((pred, self.what.clone()));
            next
        });
        if self.formula {
            if step { &mut self.formula_steps } else { &mut self.formula_states }.insert(pred);
        }
        Atom { step, pred }
    }
}

/// Instantiate the model clauses (including quantified actions) for either path logic.
pub(crate) fn model_fairness(
    clauses: &[Fair],
    planner: &mut Planner,
    env: &mut Env,
) -> Result<Vec<FairInstance>, Error> {
    planner.what = "the fairness".to_owned();
    let mut fair = Vec::new();
    for f in clauses {
        let mut args = vec![Word::FALSE; f.locals];
        let mut all = Vec::new();
        combinations(&f.binders, &mut args, env, &mut all)?;
        for args in all {
            let enabled = planner.atom(f.enabled, false, &args).pred;
            let taken = planner.atom(f.taken, true, &args).pred;
            fair.push(FairInstance {
                strong: f.strong,
                enabled,
                enabled_positive: true,
                taken,
                taken_positive: true,
            });
        }
    }
    Ok(fair)
}

/// The plan for checking `live`: its parts, in order, and the predicates they need.
pub(crate) fn plan(live: &Live, env: &mut Env) -> Result<Plan, Error> {
    let mut planner = Planner::default();
    let fair = model_fairness(&live.fairness, &mut planner, env)?;
    let mut parts = Vec::new();
    planner.formula = true;
    for (owner, property) in live.properties.iter().enumerate() {
        planner.what = property.name.clone();
        let mut instances = Vec::new();
        let mut args = vec![Word::FALSE; property.locals];
        let context = |e: Error| e.context(&property.name);
        for part in &property.parts {
            split(part, &mut args, env, &mut instances).map_err(context)?;
        }
        for (part, mut args) in instances {
            let negated = negate(part, &mut args, true, env, &mut planner).map_err(context)?;
            let (body, extracted) = extract_fairness(negated);
            let mut part_fair = fair.clone();
            part_fair.extend(extracted);
            let automaton = Automaton::new(&body);
            parts.push(Part { owner, name: property.name.clone(), automaton, fair: part_fair });
        }
    }
    Ok(planner.finish(parts))
}

impl Planner {
    fn finish(self, parts: Vec<Part>) -> Plan {
        let Self { states, steps, formula_states, formula_steps, .. } = self;
        Plan {
            parts,
            states,
            steps,
            formula_states: formula_states.into_iter().collect(),
            formula_steps: formula_steps.into_iter().collect(),
        }
    }
}

/// A predicate-only plan for CTL and past safety. The workers use the same
/// evaluation as for LTL, but those checkers read the resulting state labels.
pub(crate) fn state_plan(predicates: &[(FnId, String)]) -> Plan {
    let states: Vec<_> = predicates
        .iter()
        .map(|(f, what)| (Pred { f: *f, args: Vec::new() }, what.clone()))
        .collect();
    let formula_states = (0..states.len() as u32).collect();
    Plan { parts: Vec::new(), states, steps: Vec::new(), formula_states, formula_steps: Vec::new() }
}

/// The elements of the set `domain` gives with `args`.
pub(crate) fn domain(env: &mut Env, f: FnId, args: &[Word]) -> Result<Vec<Word>, Error> {
    let param = env.params.get(&f).expect("every liveness function is compiled");
    let set = env.vm.value_with(env.heap, param, args, env.any, None)?;
    let mut buf = [Word::FALSE; 56];
    Ok(crate::rt::set_words(env.store, set, &mut buf).to_vec())
}

/// Every combination of the values of `binders`, each in `args`.
pub(crate) fn combinations(
    binders: &[(spock_ir::LocalId, FnId)],
    args: &mut Vec<Word>,
    env: &mut Env,
    out: &mut Vec<Vec<Word>>,
) -> Result<(), Error> {
    let Some(((local, d), rest)) = binders.split_first() else {
        out.push(args.clone());
        return Ok(());
    };
    for value in domain(env, *d, args)? {
        args[local.index()] = value;
        combinations(rest, args, env, out)?;
    }
    Ok(())
}

/// The parts that must hold, with their arguments: `formula` split at `&&` and `all`.
fn split<'f>(
    formula: &'f Formula,
    args: &mut Vec<Word>,
    env: &mut Env,
    out: &mut Vec<(&'f Formula, Vec<Word>)>,
) -> Result<(), Error> {
    match formula {
        Formula::And(parts) => {
            for part in parts {
                split(part, args, env, out)?;
            }
        }
        Formula::Quant { exists: false, local, domain: d, body } => {
            for value in domain(env, *d, args)? {
                args[local.index()] = value;
                split(body, args, env, out)?;
            }
        }
        _ => out.push((formula, args.clone())),
    }
    Ok(())
}

/// A formula in negation normal form, with `always` and `eventually`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Ltl {
    True,
    False,
    /// An atom, or its negation if not `positive`. A step atom under `always` or `eventually`
    /// is `stutter` on a stutter, whatever the atom says.
    Lit {
        atom: Atom,
        positive: bool,
        stutter: Option<bool>,
    },
    And(Vec<Ltl>),
    Or(Vec<Ltl>),
    Always(Box<Ltl>),
    Eventually(Box<Ltl>),
}

fn and(parts: Vec<Ltl>) -> Ltl {
    junction(parts, true)
}

fn or(parts: Vec<Ltl>) -> Ltl {
    junction(parts, false)
}

/// The conjunction (`all`) or disjunction of `parts`, flattened and without its units.
fn junction(parts: Vec<Ltl>, all: bool) -> Ltl {
    let (unit, zero) = if all { (Ltl::True, Ltl::False) } else { (Ltl::False, Ltl::True) };
    let mut out = Vec::new();
    for part in parts {
        match part {
            p if p == zero => return zero,
            p if p == unit => {}
            Ltl::And(ps) if all => out.extend(ps),
            Ltl::Or(ps) if !all => out.extend(ps),
            p => out.push(p),
        }
    }
    match out.len() {
        0 => unit,
        1 => out.pop().expect("one part"),
        _ if all => Ltl::And(out),
        _ => Ltl::Or(out),
    }
}

fn always(p: Ltl) -> Ltl {
    Ltl::Always(Box::new(p))
}

fn eventually(p: Ltl) -> Ltl {
    Ltl::Eventually(Box::new(p))
}

/// The temporal operator nearest a formula, once its negations are pushed to its atoms.
#[derive(Clone, Copy)]
enum Under {
    Nothing,
    Always,
    Eventually,
}

/// `formula` with `args`, or its negation if `negated`, in negation normal form, with its
/// binders expanded.
pub(crate) fn negate(
    formula: &Formula,
    args: &mut Vec<Word>,
    negated: bool,
    env: &mut Env,
    plan: &mut Planner,
) -> Result<Ltl, Error> {
    nnf(formula, args, negated, Under::Nothing, env, plan)
}

/// [`negate`], for a formula `under` a temporal operator.
fn nnf(
    formula: &Formula,
    args: &mut Vec<Word>,
    negated: bool,
    under: Under,
    env: &mut Env,
    plan: &mut Planner,
) -> Result<Ltl, Error> {
    let mut go = |f: &Formula, negated: bool, under: Under, args: &mut Vec<Word>, env: &mut Env| {
        nnf(f, args, negated, under, env, plan)
    };
    // `always(p)` and `eventually(p)`, negated, swap.
    let (boxed, diamond) = if negated {
        (Under::Eventually, Under::Always)
    } else {
        (Under::Always, Under::Eventually)
    };
    Ok(match formula {
        Formula::Atom { f, step } => {
            let stutter = match under {
                _ if !*step => None,
                // `Program::validate` rejects it, so only a program that wasn't validated
                // gets here.
                Under::Nothing => {
                    let message = "a step predicate in a temporal formula needs `always` or \
                                   `eventually` around it, as TLA+'s `[][A]_v` and `<><<A>>_v`";
                    return Err(Error::new(message));
                }
                Under::Always => Some(true),
                Under::Eventually => Some(false),
            };
            Ltl::Lit { atom: plan.atom(*f, *step, args), positive: !negated, stutter }
        }
        Formula::Not(p) => go(p, !negated, under, args, env)?,
        Formula::And(ps) | Formula::Or(ps) => {
            let parts =
                ps.iter().map(|p| go(p, negated, under, args, env)).collect::<Result<_, _>>()?;
            let all = matches!(formula, Formula::And(_)) != negated;
            junction(parts, all)
        }
        Formula::Implies(p, q) => {
            let (p, q) = (go(p, !negated, under, args, env)?, go(q, negated, under, args, env)?);
            if negated { and(vec![p, q]) } else { or(vec![p, q]) }
        }
        Formula::Always(p) => {
            let p = go(p, negated, boxed, args, env)?;
            if negated { eventually(p) } else { always(p) }
        }
        Formula::Eventually(p) => {
            let p = go(p, negated, diamond, args, env)?;
            if negated { always(p) } else { eventually(p) }
        }
        Formula::LeadsTo(p, q) => {
            if negated {
                // `eventually(p && always(!q))`.
                let p = go(p, false, Under::Eventually, args, env)?;
                let q = go(q, true, Under::Always, args, env)?;
                eventually(and(vec![p, always(q)]))
            } else {
                // `always(!p || eventually(q))`.
                let p = go(p, true, Under::Always, args, env)?;
                let q = go(q, false, Under::Eventually, args, env)?;
                always(or(vec![p, eventually(q)]))
            }
        }
        Formula::Quant { exists, local, domain: d, body } => {
            let values = domain(env, *d, args)?;
            let mut parts = Vec::with_capacity(values.len());
            for value in values {
                args[local.index()] = value;
                parts.push(go(body, negated, under, args, env)?);
            }
            junction(parts, *exists == negated)
        }
    })
}

/// A generalized Büchi automaton: each state's literals hold where the behavior is in it.
pub(crate) struct Automaton {
    pub initial: Vec<u32>,
    /// Each state's literals: an atom, and whether it holds.
    pub labels: Vec<Vec<Literal>>,
    /// Each state's successors, in order.
    pub next: Vec<Vec<u32>>,
    /// Each acceptance set, as a flag per state.
    pub accepting: Vec<Vec<bool>>,
}

/// Splits top-level `weakly_fair` / `strongly_fair` conjuncts out of a negated property so
/// they are checked on SCCs directly instead of expanding `2^k` tableau states.
pub(crate) fn extract_fairness(formula: Ltl) -> (Ltl, Vec<FairInstance>) {
    let mut extracted = Vec::new();
    let mut rest = Vec::new();
    let items = match formula {
        Ltl::And(ps) => ps,
        other => vec![other],
    };
    for item in items {
        if let Some(fair) = as_fair_instance(&item) {
            extracted.push(fair);
        } else {
            rest.push(item);
        }
    }
    (and(rest), extracted)
}

/// Recognizes the NNF of `weakly_fair(a)` (`always(eventually(L_s)) || always(eventually(L_t))`)
/// and `strongly_fair(a)` (`eventually(always(L_s)) || always(eventually(L_t))`), where `L_s` is
/// a state literal (representing "disabled") and `L_t` is a non-stutter step literal ("taken").
fn as_fair_instance(formula: &Ltl) -> Option<FairInstance> {
    let Ltl::Or(ps) = formula else { return None };
    let [a, b] = ps.as_slice() else { return None };
    let as_taken = |f: &Ltl| -> Option<(u32, bool)> {
        let Ltl::Always(inner) = f else { return None };
        let Ltl::Eventually(lit) = inner.as_ref() else { return None };
        match lit.as_ref() {
            Ltl::Lit { atom, positive, stutter: Some(false) } if atom.step => {
                Some((atom.pred, *positive))
            }
            _ => None,
        }
    };
    let as_disabled = |f: &Ltl| -> Option<(bool, u32, bool)> {
        match f {
            Ltl::Always(inner) => {
                let Ltl::Eventually(lit) = inner.as_ref() else { return None };
                match lit.as_ref() {
                    // `L_s` holds when disabled, so enabled is `!L_s` (`enabled_positive = !positive`).
                    Ltl::Lit { atom, positive, stutter: None } if !atom.step => {
                        Some((false, atom.pred, !*positive))
                    }
                    _ => None,
                }
            }
            Ltl::Eventually(inner) => {
                let Ltl::Always(lit) = inner.as_ref() else { return None };
                match lit.as_ref() {
                    Ltl::Lit { atom, positive, stutter: None } if !atom.step => {
                        Some((true, atom.pred, !*positive))
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    };
    if let (Some((strong, enabled, enabled_positive)), Some((taken, taken_positive))) =
        (as_disabled(a), as_taken(b))
    {
        return Some(FairInstance { strong, enabled, enabled_positive, taken, taken_positive });
    }
    if let (Some((taken, taken_positive)), Some((strong, enabled, enabled_positive))) =
        (as_taken(a), as_disabled(b))
    {
        return Some(FairInstance { strong, enabled, enabled_positive, taken, taken_positive });
    }
    None
}

impl Automaton {
    /// The automaton of the behaviors that satisfy `formula`, by the tableau construction
    /// (Gerth, Peled, Vardi and Wolper, 1995).
    pub(crate) fn new(formula: &Ltl) -> Automaton {
        let mut t = Tableau::default();
        let root = t.id(formula);
        const INIT: u32 = u32::MAX;
        let mut work = vec![Pending {
            incoming: BTreeSet::from([INIT]),
            new: BTreeSet::from([root]),
            old: BTreeSet::new(),
            next: BTreeSet::new(),
        }];
        let mut nodes: Vec<Pending> = Vec::new();
        let mut index: HashMap<(BTreeSet<u32>, BTreeSet<u32>), u32> = HashMap::new();
        while let Some(mut node) = work.pop() {
            let Some(&f) = node.new.iter().next() else {
                let key = (node.old.clone(), node.next.clone());
                if let Some(&same) = index.get(&key) {
                    nodes[same as usize].incoming.extend(node.incoming);
                } else {
                    let k = nodes.len() as u32;
                    let next = node.next.clone();
                    index.insert(key, k);
                    nodes.push(node);
                    work.push(Pending {
                        incoming: BTreeSet::from([k]),
                        new: next,
                        old: BTreeSet::new(),
                        next: BTreeSet::new(),
                    });
                }
                continue;
            };
            node.new.remove(&f);
            if node.old.contains(&f) {
                work.push(node);
                continue;
            }
            let with = |node: &Pending, new: &[u32], next: &[u32]| {
                let mut n = node.clone();
                n.old.insert(f);
                n.new.extend(new.iter().filter(|g| !node.old.contains(g)));
                n.next.extend(next);
                n
            };
            match t.forms[f as usize].clone() {
                Ltl::False => {}
                Ltl::True => work.push(with(&node, &[], &[])),
                Ltl::Lit { atom, positive, stutter } => {
                    // A literal and its opposite can't both hold, except two of a step under
                    // `always`, on a stutter.
                    let clashes = |other: Option<bool>| {
                        let opposite = Ltl::Lit { atom, positive: !positive, stutter: other };
                        !(stutter == Some(true) && other == Some(true))
                            && t.ids.get(&opposite).is_some_and(|o| node.old.contains(o))
                    };
                    if ![None, Some(false), Some(true)].into_iter().any(clashes) {
                        work.push(with(&node, &[], &[]));
                    }
                }
                Ltl::And(ps) => {
                    let ps: Vec<u32> = ps.iter().map(|p| t.id(p)).collect();
                    work.push(with(&node, &ps, &[]));
                }
                Ltl::Or(ps) => {
                    let ps: Vec<u32> = ps.iter().map(|p| t.id(p)).collect();
                    // Reversed, so the first disjunct is expanded first.
                    for p in ps.iter().rev() {
                        work.push(with(&node, &[*p], &[]));
                    }
                }
                // `eventually(p)`: `p` now, or `eventually(p)` next.
                Ltl::Eventually(p) => {
                    let p = t.id(&p);
                    work.push(with(&node, &[p], &[]));
                    work.push(with(&node, &[], &[f]));
                }
                // `always(p)`: `p` now, and `always(p)` next.
                Ltl::Always(p) => {
                    let p = t.id(&p);
                    work.push(with(&node, &[p], &[f]));
                }
            }
        }
        let initial = (0..nodes.len() as u32)
            .filter(|k| nodes[*k as usize].incoming.contains(&INIT))
            .collect();
        let labels = nodes
            .iter()
            .map(|n| {
                let literal = |f: &u32| match &t.forms[*f as usize] {
                    Ltl::Lit { atom, positive, stutter } => {
                        Some(Literal { atom: *atom, positive: *positive, stutter: *stutter })
                    }
                    _ => None,
                };
                n.old.iter().filter_map(literal).collect()
            })
            .collect();
        let mut next = vec![Vec::new(); nodes.len()];
        for (j, n) in nodes.iter().enumerate() {
            for &k in &n.incoming {
                if k != INIT {
                    next[k as usize].push(j as u32);
                }
            }
        }
        next.iter_mut().for_each(|n| n.sort_unstable());
        // A set for each `eventually(q)`: the states where it isn't promised, or `q` holds.
        let promises: Vec<(u32, u32)> = (0..t.forms.len() as u32)
            .filter_map(|f| match &t.forms[f as usize] {
                // A clash can discard every pending branch containing f before
                // expanding it. An uninterned body means f was never expanded,
                // so no completed node can have this promise in its old set.
                Ltl::Eventually(q) => t.ids.get(&**q).map(|&body| (f, body)),
                _ => None,
            })
            .collect();
        let accepting = promises
            .iter()
            .map(|(u, q)| nodes.iter().map(|n| !n.old.contains(u) || n.old.contains(q)).collect())
            .collect();
        Automaton { initial, labels, next, accepting }
    }
}

/// A literal of an automaton state: see [`Ltl::Lit`].
#[derive(Clone, Copy)]
pub(crate) struct Literal {
    pub atom: Atom,
    pub positive: bool,
    pub stutter: Option<bool>,
}

#[derive(Default)]
struct Tableau {
    forms: Vec<Ltl>,
    ids: HashMap<Ltl, u32>,
}

impl Tableau {
    fn id(&mut self, f: &Ltl) -> u32 {
        if let Some(id) = self.ids.get(f) {
            return *id;
        }
        let id = self.forms.len() as u32;
        self.forms.push(f.clone());
        self.ids.insert(f.clone(), id);
        id
    }
}

#[derive(Clone)]
struct Pending {
    incoming: BTreeSet<u32>,
    new: BTreeSet<u32>,
    old: BTreeSet<u32>,
    next: BTreeSet<u32>,
}

/// A bit for each state or step.
struct Bits(Vec<AtomicU64>);

impl Bits {
    fn new(len: usize) -> Bits {
        Bits((0..len.div_ceil(64)).map(|_| AtomicU64::new(0)).collect())
    }

    fn set_word(&self, word: usize, mask: u64) {
        self.0[word].fetch_or(mask, Ordering::Relaxed);
    }

    fn get(&self, i: usize) -> bool {
        self.0[i / 64].load(Ordering::Relaxed) & (1 << (i % 64)) != 0
    }
}

/// The values of a plan's predicates on a graph, as the workers find them.
pub(crate) struct Eval {
    pub graph: Arc<Graph>,
    states: Vec<Pred>,
    steps: Vec<Pred>,
    /// What each predicate is for, to say where an error is: the states', then the steps'.
    what: Vec<String>,
    state_bits: Vec<Bits>,
    step_bits: Vec<Bits>,
}

/// The values of a plan's predicates on a graph.
pub(crate) struct Values<'e> {
    graph: &'e Graph,
    states: &'e [Bits],
    steps: &'e [Bits],
}

impl Eval {
    pub fn new(plan: &Plan, graph: Arc<Graph>) -> Eval {
        let (n, e) = (graph.states(), graph.succ.len());
        let what = plan.states.iter().chain(&plan.steps).map(|(_, what)| what.clone());
        Eval {
            states: plan.states.iter().map(|(p, _)| p.clone()).collect(),
            steps: plan.steps.iter().map(|(p, _)| p.clone()).collect(),
            what: what.collect(),
            state_bits: plan.states.iter().map(|_| Bits::new(n)).collect(),
            step_bits: plan.steps.iter().map(|_| Bits::new(e)).collect(),
            graph,
        }
    }

    /// The bits of predicate `k`: the states', then the steps', as in `what`.
    fn bits(&self, k: usize) -> &Bits {
        match k.checked_sub(self.state_bits.len()) {
            None => &self.state_bits[k],
            Some(k) => &self.step_bits[k],
        }
    }

    /// The values found so far.
    pub fn values(&self) -> Values<'_> {
        Values { graph: &self.graph, states: &self.state_bits, steps: &self.step_bits }
    }
}

/// The bits a worker sets, kept a word for each predicate until it moves on to another
/// word. Workers claim neighbouring units, whose bits share words and cache lines, so setting
/// each bit on its own makes them fight over the lines.
pub(crate) struct LocalBits(Vec<(usize, u64)>);

impl LocalBits {
    pub fn new(eval: &Eval) -> LocalBits {
        LocalBits(vec![(0, 0); eval.what.len()])
    }

    /// Sets bit `i` of predicate `k`, as in [`Eval::bits`].
    fn set(&mut self, eval: &Eval, k: usize, i: usize) {
        let (word, mask) = (i / 64, 1 << (i % 64));
        let pending = &mut self.0[k];
        if pending.0 != word {
            if pending.1 != 0 {
                eval.bits(k).set_word(pending.0, pending.1);
            }
            *pending = (word, 0);
        }
        pending.1 |= mask;
    }

    /// Sets the bits kept, which the other workers and the check then see.
    pub fn flush(&mut self, eval: &Eval) {
        for (k, pending) in self.0.iter_mut().enumerate() {
            if pending.1 != 0 {
                eval.bits(k).set_word(pending.0, pending.1);
            }
            *pending = (0, 0);
        }
    }
}

/// What a job evaluates.
enum Work {
    /// The formulas' predicates on every state and step.
    Formulas { states: Vec<u32>, steps: Vec<u32> },
    /// The fairness's predicates on some states and steps: `(state, step)`.
    Fairness { states: Vec<u32>, steps: Vec<(u32, u32)>, enabled: Vec<u32>, taken: Vec<u32> },
}

/// Predicates for the workers to evaluate, a unit at a time: a state and its steps, or, for
/// the fairness, a state or a step.
pub(crate) struct Job {
    work: Work,
    claim: AtomicUsize,
    /// The first unit with an error: the units after it aren't needed.
    cut: AtomicUsize,
    error: Mutex<Option<(usize, Error)>>,
}

/// How many units a worker claims at a time.
const CLAIM: usize = 64;

impl Job {
    /// The formulas' predicates of `plan`, on every state and step.
    pub fn formulas(plan: &Plan) -> Job {
        let (states, steps) = (plan.formula_states.clone(), plan.formula_steps.clone());
        Job::new(Work::Formulas { states, steps })
    }

    fn new(work: Work) -> Job {
        Job {
            work,
            claim: AtomicUsize::new(0),
            cut: AtomicUsize::new(usize::MAX),
            error: Mutex::new(None),
        }
    }

    fn units(&self, eval: &Eval) -> usize {
        match &self.work {
            Work::Formulas { .. } => eval.graph.states(),
            Work::Fairness { states, steps, .. } => states.len() + steps.len(),
        }
    }

    /// The next units for a worker to evaluate, if any are left.
    pub fn claim(&self, eval: &Eval) -> Option<Range<usize>> {
        let n = self.units(eval);
        let start = self.claim.fetch_add(CLAIM, Ordering::Relaxed);
        (start < n && start <= self.cut.load(Ordering::Relaxed))
            .then(|| start..(start + CLAIM).min(n))
    }

    /// Stops the job, as at an error in its first unit.
    pub fn stop(&self) {
        self.cut.store(0, Ordering::Relaxed);
    }

    /// Evaluates unit `i`: `words` gives a state's words. The bits it sets are in `bits`
    /// until it is flushed.
    #[allow(clippy::too_many_arguments)]
    pub fn run<'s>(
        &self,
        i: usize,
        eval: &Eval,
        params: &HashMap<FnId, Param>,
        vm: &mut Vm<'_, 's>,
        heap: &mut Heap<'s>,
        words: &dyn Fn(u32) -> &'s [Word],
        bits: &mut LocalBits,
    ) {
        if i > self.cut.load(Ordering::Relaxed) {
            return;
        }
        let mut run = Run { eval, params, vm, heap, words, bits };
        let done = match &self.work {
            Work::Formulas { states, steps } => run.formulas(i as u32, states, steps),
            Work::Fairness { states: at, steps, enabled, taken } => match at.get(i) {
                Some(s) => run.states(*s, enabled),
                None => {
                    let (s, e) = steps[i - at.len()];
                    run.steps(s, e, taken)
                }
            },
        };
        if let Err((k, err)) = done {
            let err = err.context(&eval.what[k]);
            let mut error = self.error.lock().expect("the error");
            if error.as_ref().is_none_or(|(first, _)| i < *first) {
                *error = Some((i, err));
            }
            self.cut.fetch_min(i, Ordering::Relaxed);
        }
    }

    /// The error in the first unit that has one, once the workers are done.
    pub fn error(&self) -> Option<Error> {
        self.error.lock().expect("the error").take().map(|(_, err)| err)
    }
}

/// A worker evaluating predicates. An error comes with what it is for.
struct Run<'r, 'c, 's> {
    eval: &'r Eval,
    params: &'r HashMap<FnId, Param>,
    vm: &'r mut Vm<'c, 's>,
    heap: &'r mut Heap<'s>,
    words: &'r dyn Fn(u32) -> &'s [Word],
    bits: &'r mut LocalBits,
}

impl Run<'_, '_, '_> {
    fn value(&mut self, p: &Pred, cur: u32, next: Option<u32>) -> Result<bool, Error> {
        let param = self.params.get(&p.f).expect("every liveness function is compiled");
        let (cur, next) = ((self.words)(cur), next.map(|t| (self.words)(t)));
        let value = self.vm.value_with(self.heap, param, &p.args, cur, next)?;
        Ok(self.heap.as_bool(value))
    }

    fn states(&mut self, s: u32, preds: &[u32]) -> Result<(), (usize, Error)> {
        for &k in preds {
            let eval = self.eval;
            if self.value(&eval.states[k as usize], s, None).map_err(|e| (k as usize, e))? {
                self.bits.set(eval, k as usize, s as usize);
            }
        }
        Ok(())
    }

    fn steps(&mut self, s: u32, e: u32, preds: &[u32]) -> Result<(), (usize, Error)> {
        let eval = self.eval;
        let t = eval.graph.succ[e as usize];
        for &k in preds {
            let what = eval.states.len() + k as usize;
            if self.value(&eval.steps[k as usize], s, Some(t)).map_err(|e| (what, e))? {
                self.bits.set(eval, what, e as usize);
            }
        }
        Ok(())
    }

    fn formulas(&mut self, s: u32, states: &[u32], steps: &[u32]) -> Result<(), (usize, Error)> {
        let eval = self.eval;
        self.states(s, states)?;
        if steps.is_empty() {
            return Ok(());
        }
        for e in eval.graph.edges(s) {
            self.steps(s, e as u32, steps)?;
        }
        Ok(())
    }
}

impl Values<'_> {
    pub fn state(&self, predicate: u32, s: u32) -> bool {
        self.states[predicate as usize].get(s as usize)
    }

    /// CTL needs a whole column. After workers flush their labels, load
    /// each packed word once and ignore the unused bits of the last word.
    pub fn state_mask(&self, predicate: u32) -> Vec<bool> {
        let mut mask = vec![false; self.graph.states()];
        for (chunk, word) in mask.chunks_mut(64).zip(&self.states[predicate as usize].0) {
            let bits = word.load(Ordering::Relaxed);
            for (bit, value) in chunk.iter_mut().enumerate() {
                *value = bits & (1 << bit) != 0;
            }
        }
        mask
    }

    pub fn step(&self, predicate: u32, e: u32) -> bool {
        self.steps[predicate as usize].get(e as usize)
    }

    /// Whether `atom` holds on state `s`, or on its step `e`, which isn't a stutter.
    pub(crate) fn holds(&self, atom: Atom, s: u32, e: u32) -> bool {
        match (atom.step, e) {
            (false, _) => self.states[atom.pred as usize].get(s as usize),
            (true, STUTTER) => unreachable!("a stutter's value is its literal's"),
            (true, e) => self.steps[atom.pred as usize].get(e as usize),
        }
    }
}

/// The search for a behavior that violates a part of a plan.
pub(crate) struct PartSearch<'v> {
    name: &'v str,
    product: Product<'v>,
    roots: Vec<u32>,
    /// The components that have a cycle that meets every acceptance set.
    candidates: Vec<Vec<u32>>,
}

impl<'v> PartSearch<'v> {
    /// Searches the product for part `k` of `plan`: what needs no fairness.
    pub fn new(plan: &'v Plan, k: usize, values: &'v Values<'v>, initial: &[u32]) -> Self {
        let part = &plan.parts[k];
        let mut product = Product::new(values, &part.automaton, &part.fair);
        let roots = product.roots(initial);
        let candidates = product.candidates(&roots);
        PartSearch { name: &part.name, product, roots, candidates }
    }

    /// The fairness's predicates to evaluate in the candidates, if any.
    pub fn fairness(&self) -> Option<Job> {
        let fair = self.product.fair;
        if fair.is_empty() || self.candidates.is_empty() {
            return None;
        }
        let product = &self.product;
        let mut states: Vec<u32> =
            self.candidates.iter().flatten().map(|n| product.state(*n)).collect();
        states.sort_unstable();
        states.dedup();
        let steps = self.internal_steps(&states);
        let enabled = fair.iter().map(|f| f.enabled).collect();
        let taken = fair.iter().map(|f| f.taken).collect();
        Some(Job::new(Work::Fairness { states, steps, enabled, taken }))
    }

    /// Distinct non-stuttering graph edges internal to at least one accepting
    /// product component. Mark base edges directly: many product edges can
    /// represent a single step, especially when the tableau branches.
    fn internal_steps(&self, states: &[u32]) -> Vec<(u32, u32)> {
        // A singleton has only stutters as internal edges.
        if self.candidates.iter().all(|component| component.len() == 1) {
            return Vec::new();
        }
        let product = &self.product;
        let mut edges = vec![0u64; product.graph.succ.len().div_ceil(64)];
        let mut member = vec![false; product.nodes.len()];
        for component in self.candidates.iter().filter(|c| c.len() > 1) {
            for &n in component {
                member[n as usize] = true;
            }
            for &n in component {
                for (m, e) in product.successors(n) {
                    if e != STUTTER && member[m as usize] {
                        edges[e as usize / 64] |= 1 << (e % 64);
                    }
                }
            }
            for &n in component {
                member[n as usize] = false;
            }
        }

        // Keep worker units in (state, edge) order for deterministic errors.
        let count = edges.iter().map(|word| word.count_ones() as usize).sum();
        let mut steps = Vec::with_capacity(count);
        for &s in states {
            for e in product.graph.edges(s) {
                if edges[e / 64] & (1 << (e % 64)) != 0 {
                    steps.push((s, e as u32));
                }
            }
        }
        steps
    }

    /// The shortest behavior that violates the part, once the fairness's predicates are known.
    pub fn finish(mut self) -> Option<Lasso> {
        let candidates = std::mem::take(&mut self.candidates);
        // Strong fairness can split one candidate into several fair components.
        // DFS order among them says nothing about distance from the roots.
        let mut fair = Vec::new();
        for component in candidates {
            self.product.visit_fair(component, &mut |cycle| {
                fair.push(cycle);
                false
            });
        }
        let (states, back_to) = self.product.nearest(&self.roots, &fair)?;
        Some(Lasso { name: self.name.to_owned(), states, back_to })
    }
}

impl Plan {
    pub fn part_owners(&self) -> impl Iterator<Item = usize> + '_ {
        self.parts.iter().map(|part| part.owner)
    }
}

/// The product of the graph and an automaton, built as it is searched.
///
/// A node's successors are the steps of its state that its automaton state's literals allow,
/// to each next automaton state. A search reads them several times: to number the nodes, to
/// find the components, and for each component's fairness. They are kept while they are few
/// ([`Kept`]), and past that walked again wherever they are needed, in the same order: kept,
/// they were most of a liveness check's memory, 2.8 billion of them for one property of
/// bcast_folklore's `four` (22 GB, for 501,552 states), where a node and its walk take 20
/// bytes. Walking them makes that check a quarter to a half longer (RFD0006, The method).
struct Product<'v> {
    values: &'v Values<'v>,
    graph: &'v Graph,
    automaton: &'v Automaton,
    fair: &'v [FairInstance],
    /// Each node's graph state and automaton state.
    nodes: Vec<(u32, u32)>,
    /// The node of each graph state and automaton state.
    ids: Ids,
    /// Whether each node is expanded: every one of its successors is a node.
    expanded: Vec<bool>,
    /// The successors of the expanded nodes, while the product keeps them.
    kept: Option<Kept>,
    /// The most it keeps.
    most: usize,
}

/// The successors of the expanded nodes, kept: each with the graph's step to it, a node's
/// together. A product keeps them until an expansion takes them past [`kept_edges`], and
/// then lets them all go: how many there will be isn't known before they are made.
#[derive(Default)]
struct Kept {
    /// Each node's successors, once it is expanded, as a range of `succ`.
    ranges: Vec<(u32, u32)>,
    succ: Vec<(u32, u32)>,
}

impl Kept {
    /// Expanded node `n`'s successors.
    #[inline]
    fn of(&self, n: u32) -> &[(u32, u32)] {
        let (from, to) = self.ranges[n as usize];
        &self.succ[from as usize..to as usize]
    }
}

/// The most successors a product keeps, 8 bytes each: 1 GiB of them, and 16 MiB in wasm.
/// `SPOCK_LIVE_KEPT_EDGES` gives another number: 0 to walk them always or a few to stop
/// keeping them mid-search, as `tests/live_edges.rs` does to compare the ways, or more on a
/// machine with memory to spare.
fn kept_edges() -> usize {
    const MOST: usize = if cfg!(target_family = "wasm") { 1 << 21 } else { 1 << 27 };
    let most = std::env::var("SPOCK_LIVE_KEPT_EDGES").ok().and_then(|n| n.parse().ok());
    // A range of them is two `u32`s.
    most.unwrap_or(MOST).min(u32::MAX as usize)
}

/// A node's successors, each with the graph's step to it: read where they are kept, or
/// walked again. What looks through many nodes' kept successors reads [`Kept::of`] instead:
/// a loop over this is one over a walk, which a loop over a slice shouldn't pay for.
enum Successors<'p, 'v> {
    Kept(std::slice::Iter<'p, (u32, u32)>),
    Walked { product: &'p Product<'v>, n: u32, at: Cursor },
}

impl Iterator for Successors<'_, '_> {
    type Item = (u32, u32);

    #[inline]
    fn next(&mut self) -> Option<(u32, u32)> {
        match self {
            Successors::Kept(kept) => kept.next().copied(),
            Successors::Walked { product, n, at } => product.next(*n, at),
        }
    }
}

const NONE: u32 = u32::MAX;

/// The most pairs of a graph state and an automaton state [`Ids`] keeps in a table, 4 bytes
/// each: 1 GiB of it, and 16 MiB in wasm. Past that, it keeps the pairs the search reaches in
/// a map, which is slower to look up.
const DENSE_IDS: usize = if cfg!(target_family = "wasm") { 1 << 22 } else { 1 << 28 };

/// The node of each graph state `s` and automaton state `q`: by `s * states + q` in a table,
/// or in a map when the table would be large.
enum Ids {
    Dense(Vec<u32>),
    Sparse(FxHashMap<u64, u32>),
}

/// Where a walk through a node's successors is: at the `k`th step of its state (its stutter
/// among them, in order), to `t` by step `e`, and the `r`th automaton state after it, where
/// `r` is 0 until the step is known to be allowed. Through successors that are kept
/// ([`Kept`]), it is at the `k`th of them, and ends at the `r`th.
#[derive(Clone, Copy)]
struct Cursor {
    k: u32,
    r: u32,
    t: u32,
    e: u32,
}

/// A walk from a node's first successor.
const FIRST: Cursor = Cursor { k: 0, r: 0, t: 0, e: 0 };

/// A walk that has no successors left.
const DONE: Cursor = Cursor { k: u32::MAX, r: 0, t: 0, e: 0 };

impl<'v> Product<'v> {
    fn new(values: &'v Values<'v>, automaton: &'v Automaton, fair: &'v [FairInstance]) -> Self {
        let graph = values.graph;
        let most = kept_edges();
        Product {
            values,
            graph,
            automaton,
            fair,
            nodes: Vec::new(),
            ids: match graph.states().checked_mul(automaton.labels.len()) {
                Some(pairs) if pairs <= DENSE_IDS => Ids::Dense(vec![NONE; pairs]),
                _ => Ids::Sparse(FxHashMap::default()),
            },
            expanded: Vec::new(),
            kept: (most > 0).then(Kept::default),
            most,
        }
    }

    /// The node of graph state `s` and automaton state `q`, made if it is new.
    #[inline(always)]
    fn node(&mut self, s: u32, q: u32) -> u32 {
        let states = self.automaton.labels.len();
        let fresh = self.nodes.len() as u32;
        let id = match &mut self.ids {
            Ids::Dense(ids) => {
                let id = &mut ids[s as usize * states + q as usize];
                if *id == NONE {
                    *id = fresh;
                }
                *id
            }
            Ids::Sparse(ids) => {
                *ids.entry(u64::from(s) * states as u64 + u64::from(q)).or_insert(fresh)
            }
        };
        if id == fresh {
            self.nodes.push((s, q));
            self.expanded.push(false);
            if let Some(kept) = &mut self.kept {
                kept.ranges.push((0, 0));
            }
        }
        id
    }

    /// The node of graph state `s` and automaton state `q`, which is one: a successor of an
    /// expanded node.
    #[inline]
    fn id(&self, s: u32, q: u32) -> u32 {
        let states = self.automaton.labels.len();
        let id = match &self.ids {
            Ids::Dense(ids) => ids[s as usize * states + q as usize],
            Ids::Sparse(ids) => {
                ids.get(&(u64::from(s) * states as u64 + u64::from(q))).copied().unwrap_or(NONE)
            }
        };
        debug_assert_ne!(id, NONE, "a successor of an expanded node is a node");
        id
    }

    /// Whether literal `l` holds on state `s`, or its step `e`.
    fn holds(&self, l: &Literal, s: u32, e: u32) -> bool {
        match l.stutter {
            Some(value) if l.atom.step && e == STUTTER => value,
            _ => self.values.holds(l.atom, s, e) == l.positive,
        }
    }

    /// Whether node `n` has successors at all: whether its automaton state's literals on
    /// states hold on its state.
    #[inline(always)]
    fn open(&self, n: u32) -> bool {
        let (s, q) = self.nodes[n as usize];
        self.automaton.labels[q as usize].iter().all(|l| l.atom.step || self.holds(l, s, STUTTER))
    }

    /// A walk through expanded node `n`'s successors, from the first.
    fn cursor(&self, n: u32) -> Cursor {
        if let Some(kept) = &self.kept {
            let (from, to) = kept.ranges[n as usize];
            return Cursor { k: from, r: to, t: 0, e: 0 };
        }
        if self.open(n) { FIRST } else { DONE }
    }

    /// The successor of expanded node `n` at `at`, with the graph's step to it, and moves `at`
    /// past it.
    #[inline(always)]
    fn next(&self, n: u32, at: &mut Cursor) -> Option<(u32, u32)> {
        if let Some(kept) = &self.kept {
            if at.k == at.r {
                return None;
            }
            at.k += 1;
            return Some(kept.succ[at.k as usize - 1]);
        }
        let (t, r, e) = self.walk(n, at)?;
        Some((self.id(t, r), e))
    }

    /// The successor of node `n` at `at`, as its graph state, its automaton state and the
    /// graph's step to it, and moves `at` past it: the steps of `n`'s state that its automaton
    /// state's literals on steps allow, each to every next automaton state, in order. For a
    /// product that doesn't keep them.
    #[inline]
    fn walk(&self, n: u32, at: &mut Cursor) -> Option<(u32, u32, u32)> {
        let q = self.nodes[n as usize].1;
        if at.r != 0 {
            if let Some(&r) = self.automaton.next[q as usize].get(at.r as usize) {
                at.r += 1;
                return Some((at.t, r, at.e));
            }
            at.k += 1;
            at.r = 0;
        }
        self.next_step(n, at)
    }

    /// [`Product::walk`] from the start of step `at.k`: the first successor of the next step
    /// the literals on steps allow.
    fn next_step(&self, n: u32, at: &mut Cursor) -> Option<(u32, u32, u32)> {
        let (s, q) = self.nodes[n as usize];
        let label = &self.automaton.labels[q as usize];
        let &first = self.automaton.next[q as usize].first()?;
        loop {
            let (t, e) = self.graph.step(s, at.k)?;
            if label.iter().all(|l| !l.atom.step || self.holds(l, s, e)) {
                (at.t, at.e, at.r) = (t, e, 1);
                return Some((t, first, e));
            }
            at.k += 1;
        }
    }

    /// Expands node `n`, once: makes each of its successors a node, in order, so the nodes are
    /// numbered the same whether the successors are kept or walked again.
    ///
    /// If this takes the successors kept past the most the product keeps, it stops keeping
    /// them, and returns the range each expanded node's were at: a walk through kept
    /// successors that is under way has to go on as one that isn't ([`Product::rewalk`]).
    #[must_use]
    fn expand(&mut self, n: u32) -> Option<Vec<(u32, u32)>> {
        if self.expanded[n as usize] {
            return None;
        }
        let (s, q) = self.nodes[n as usize];
        let (graph, automaton) = (self.graph, self.automaton);
        let label = &automaton.labels[q as usize];
        let from = self.kept.as_ref().map_or(0, |kept| kept.succ.len());
        if self.open(n) {
            for (t, e) in graph.steps(s) {
                if label.iter().all(|l| !l.atom.step || self.holds(l, s, e)) {
                    for &r in &automaton.next[q as usize] {
                        let m = self.node(t, r);
                        if let Some(kept) = &mut self.kept {
                            kept.succ.push((m, e));
                        }
                    }
                }
            }
        }
        self.expanded[n as usize] = true;
        let kept = self.kept.as_mut()?;
        match u32::try_from(kept.succ.len()) {
            // `from` is no more than `most`, which fits a `u32` too.
            Ok(to) if kept.succ.len() <= self.most => {
                kept.ranges[n as usize] = (from as u32, to);
                None
            }
            _ => self.kept.take().map(|kept| kept.ranges),
        }
    }

    /// The walk through expanded node `n`'s successors that has passed `passed` of them, for
    /// a product that doesn't keep them.
    fn rewalk(&self, n: u32, passed: u32) -> Cursor {
        debug_assert!(self.kept.is_none());
        let mut at = self.cursor(n);
        for _ in 0..passed {
            self.walk(n, &mut at);
        }
        at
    }

    /// The successors of expanded node `n`, each with the graph's step to it.
    #[inline]
    fn successors(&self, n: u32) -> Successors<'_, 'v> {
        debug_assert!(self.expanded[n as usize], "an expanded node");
        match &self.kept {
            Some(kept) => Successors::Kept(kept.of(n).iter()),
            None => Successors::Walked { product: self, n, at: self.cursor(n) },
        }
    }

    /// The successor of expanded node `n` at `at`, and moves `at` past it.
    #[inline(always)]
    fn successor_at(&self, n: u32, at: &mut Cursor) -> Option<u32> {
        self.next(n, at).map(|(m, _)| m)
    }

    /// The nodes of the initial states, with the automaton's initial states.
    fn roots(&mut self, initial: &[u32]) -> Vec<u32> {
        let mut roots = Vec::new();
        let automaton = self.automaton;
        for &s in initial {
            for &q in &automaton.initial {
                roots.push(self.node(s, q));
            }
        }
        roots
    }

    /// The components reachable from `roots` that have a cycle that meets every acceptance
    /// set, each sorted.
    fn candidates(&mut self, roots: &[u32]) -> Vec<Vec<u32>> {
        let mut marks = Marks::dense();
        let mut candidates = Vec::new();
        for &root in roots {
            if marks.get(root).is_none() {
                self.tarjan(root, None, &mut marks, &mut |this, component| {
                    if this.accepting(&component) {
                        candidates.push(component);
                    }
                    false
                });
            }
        }
        candidates
    }

    /// Whether `component`, sorted, has a cycle, and a node in every acceptance set. A
    /// component of two or more nodes has a cycle; one node has one if it steps to itself.
    fn accepting(&self, component: &[u32]) -> bool {
        let cycle = match component {
            [n] => self.loops(*n),
            _ => true,
        };
        let q = |n: &u32| self.nodes[*n as usize].1 as usize;
        cycle && self.automaton.accepting.iter().all(|set| component.iter().any(|n| set[q(n)]))
    }

    /// Whether expanded node `n` is one of its successors. The graph has no steps from a state
    /// to itself but the stutter, so only a stutter to the same automaton state can be.
    fn loops(&self, n: u32) -> bool {
        if let Some(kept) = &self.kept {
            return kept.of(n).iter().any(|(m, _)| *m == n);
        }
        let (s, q) = self.nodes[n as usize];
        let label = &self.automaton.labels[q as usize];
        self.open(n)
            && self.automaton.next[q as usize].contains(&q)
            && label.iter().all(|l| !l.atom.step || self.holds(l, s, STUTTER))
    }

    /// The lasso to the fair component nearest `roots`, if any. Tarjan's algorithm finds the
    /// components farthest from the roots first, so this looks at all.
    fn nearest(&self, roots: &[u32], fair: &[FairCycle]) -> Option<(Vec<u32>, usize)> {
        let of: HashMap<u32, usize> = fair
            .iter()
            .enumerate()
            .flat_map(|(k, cycle)| cycle.component.iter().map(move |n| (*n, k)))
            .collect();
        if of.is_empty() {
            return None;
        }
        // The path to the first fair node is also a shortest path to its
        // component. Keep it instead of running BFS again for that component.
        let prefix = self.path(roots, |n| of.contains_key(&n));
        let nearest = *prefix.last().expect("a node");
        let FairCycle { component } = &fair[of[&nearest]];
        Some(self.lasso(&prefix, component))
    }

    /// Tarjan's algorithm from `root`, within the sorted `within` if given, calling `emit` on
    /// each component, sorted, until it returns true.
    fn tarjan(
        &mut self,
        root: u32,
        within: Option<&[u32]>,
        marks: &mut Marks,
        emit: &mut Emit<'_, Self>,
    ) -> bool {
        let inside = |m: u32| within.is_none_or(|w| w.binary_search(&m).is_ok());
        let mut stack: Vec<u32> = Vec::new();
        let mut calls: Vec<(u32, Cursor)> = Vec::new();
        marks.visit(root);
        // No walk is under way yet.
        let _ = self.expand(root);
        stack.push(root);
        calls.push((root, self.cursor(root)));
        while let Some((n, at)) = calls.last_mut() {
            let n = *n;
            let next = self.successor_at(n, at);
            match next {
                Some(m) if inside(m) => match marks.get(m) {
                    None => {
                        marks.visit(m);
                        if let Some(ranges) = self.expand(m) {
                            // The walks under way were through successors that are kept no
                            // longer: each goes on from as many as it had passed.
                            for (n, at) in &mut calls {
                                *at = self.rewalk(*n, at.k - ranges[*n as usize].0);
                            }
                        }
                        stack.push(m);
                        calls.push((m, self.cursor(m)));
                    }
                    Some(mark) if mark.on_stack => marks.lower(n, mark.index),
                    Some(_) => {}
                },
                Some(_) => {}
                None => {
                    calls.pop();
                    let mark = marks.get(n).expect("marked");
                    if let Some(&(parent, _)) = calls.last() {
                        marks.lower(parent, mark.low);
                    }
                    if mark.low == mark.index {
                        let mut component = Vec::new();
                        loop {
                            let m = stack.pop().expect("on the stack");
                            marks.leave(m);
                            component.push(m);
                            if m == n {
                                break;
                            }
                        }
                        component.sort_unstable();
                        if emit(self, component) {
                            return true;
                        }
                    }
                }
            }
        }
        false
    }

    /// A single fair seed suffices for backward reachability. Each node in
    /// the original SCC can reach every fair subcomponent of it.
    fn fair_component(&mut self, component: Vec<u32>) -> Option<FairCycle> {
        let mut found = None;
        self.visit_fair(component, &mut |cycle| {
            found = Some(cycle);
            true
        });
        found
    }

    /// Visit fair subcomponents of an accepting SCC until the caller stops.
    /// Every recursive SCC must still contain a cycle meeting all acceptance sets.
    fn visit_fair(&mut self, component: Vec<u32>, emit: &mut dyn FnMut(FairCycle) -> bool) -> bool {
        // The component's steps, which each fairness may look through: gathered once while
        // the product keeps its successors, and walked again each time once it doesn't, when
        // one component can have more of them than fit.
        // A single fairness clause scans at most once, often stopping early.
        // Gathering every internal edge first would just duplicate the graph.
        let gathered = self.kept.as_ref().filter(|_| self.fair.len() > 1).map(|kept| {
            let mut steps = Vec::new();
            for &n in &component {
                let inside = kept.of(n).iter().filter(|(m, _)| component.binary_search(m).is_ok());
                steps.extend(inside.map(|&(m, e)| (n, m, e)));
            }
            steps
        });
        let gathered = gathered.as_deref();
        let values = self.values;
        for instance in self.fair {
            let taken = self.step_inside(gathered, &component, |n, e| {
                e != STUTTER
                    && values.holds(Atom { step: true, pred: instance.taken }, self.state(n), e)
                        == instance.taken_positive
            });
            if taken.is_some() {
                continue;
            }
            let enabled = |n: &u32| {
                values.holds(Atom { step: false, pred: instance.enabled }, self.state(*n), STUTTER)
                    == instance.enabled_positive
            };
            if !component.iter().any(enabled) {
                continue;
            }
            if !instance.strong {
                if component.iter().all(enabled) {
                    return false;
                }
                continue;
            }
            // Strong fairness: a fair cycle must avoid every state where the action is enabled.
            let rest: Vec<u32> = component.iter().copied().filter(|n| !enabled(n)).collect();
            let mut marks = Marks::sparse();
            for &root in &rest {
                if marks.get(root).is_none()
                    && self.tarjan(root, Some(&rest), &mut marks, &mut |this, inner| {
                        this.accepting(&inner) && this.visit_fair(inner, emit)
                    })
                {
                    return true;
                }
            }
            return false;
        }
        emit(FairCycle { component })
    }

    fn state(&self, n: u32) -> u32 {
        self.nodes[n as usize].0
    }

    /// The first step inside `component` whose source and graph step `holds` of: of those
    /// `gathered`, if they were, and else of [`Product::inside`], which are the same.
    fn step_inside(
        &self,
        gathered: Option<&[(u32, u32, u32)]>,
        component: &[u32],
        holds: impl Fn(u32, u32) -> bool,
    ) -> Option<(u32, u32, u32)> {
        match gathered {
            Some(steps) => steps.iter().copied().find(|&(n, _, e)| holds(n, e)),
            None => self.inside(component).find(|&(n, _, e)| holds(n, e)),
        }
    }

    /// The steps inside `component`, sorted: from a node of it to a node of it, with the
    /// graph's step.
    fn inside<'a>(&'a self, component: &'a [u32]) -> impl Iterator<Item = (u32, u32, u32)> + 'a {
        component
            .iter()
            .flat_map(move |&n| self.successors(n).map(move |(m, e)| (n, m, e)))
            .filter(move |(_, m, _)| component.binary_search(m).is_ok())
    }

    /// A shortest path from a root to `component`, then a cycle in it that meets every
    /// acceptance set and satisfies every fairness clause without forcing witnesses that the
    /// cycle already satisfies, as graph states without stutters, and the index the last steps
    /// back to.
    fn lasso(&self, prefix: &[u32], component: &[u32]) -> (Vec<u32>, usize) {
        let entry = *prefix.last().expect("a path to the component");
        let mut cycle_nodes = vec![entry];
        let mut cycle_edges: Vec<(u32, u32, u32)> = Vec::new();
        let values = self.values;

        let is_enabled = |instance: &FairInstance, n: u32| {
            values.holds(Atom { step: false, pred: instance.enabled }, self.state(n), STUTTER)
                == instance.enabled_positive
        };
        let is_taken = |instance: &FairInstance, n: u32, e: u32| {
            e != STUTTER
                && values.holds(Atom { step: true, pred: instance.taken }, self.state(n), e)
                    == instance.taken_positive
        };

        // 1. Acceptance sets (monotone): only extend if not already visited by the cycle so far.
        for set in &self.automaton.accepting {
            if !cycle_nodes.iter().any(|&n| set[self.nodes[n as usize].1 as usize]) {
                let at = *cycle_nodes.last().expect("a node");
                let (nodes, edges) = self
                    .walk_to_edge(at, component, |_, m, _| set[self.nodes[m as usize].1 as usize]);
                cycle_nodes.extend(nodes);
                cycle_edges.extend(edges);
            }
        }

        // 2. Weak fairness (monotone): satisfied by either a disabled state or a taken step.
        //    Skip if already satisfied; otherwise BFS to whichever witness is closer.
        for instance in self.fair.iter().filter(|f| !f.strong) {
            let satisfied = cycle_nodes.iter().any(|&n| !is_enabled(instance, n))
                || cycle_edges.iter().any(|&(n, _, e)| is_taken(instance, n, e));
            if !satisfied {
                let at = *cycle_nodes.last().expect("a node");
                let (nodes, edges) = self.walk_to_edge(at, component, |n, m, e| {
                    !is_enabled(instance, m) || is_taken(instance, n, e)
                });
                cycle_nodes.extend(nodes);
                cycle_edges.extend(edges);
            }
        }

        // 3. Close back to `entry` by at least one edge.
        let at = *cycle_nodes.last().expect("a node");
        if cycle_edges.is_empty() || at != entry {
            let (nodes, edges) = self.walk_to_edge(at, component, |_, m, _| m == entry);
            cycle_nodes.extend(nodes);
            cycle_edges.extend(edges);
        }

        // 4. Strong fairness (non-monotone: extending the cycle can touch an enabled state of
        //    another clause). Re-check until every strong clause holds; each extension permanently
        //    satisfies one clause by taking it, so this terminates within `|strong|` passes.
        loop {
            let mut extended = false;
            for instance in self.fair.iter().filter(|f| f.strong) {
                let enabled_in_cycle = cycle_nodes.iter().any(|&n| is_enabled(instance, n));
                if !enabled_in_cycle {
                    continue;
                }
                if cycle_edges.iter().any(|&(n, _, e)| is_taken(instance, n, e)) {
                    continue;
                }
                let at = *cycle_nodes.last().expect("a node");
                let (nodes, edges) =
                    self.walk_to_edge(at, component, |n, _, e| is_taken(instance, n, e));
                cycle_nodes.extend(nodes);
                cycle_edges.extend(edges);
                let now = *cycle_nodes.last().expect("a node");
                if now != entry {
                    let (back_nodes, back_edges) =
                        self.walk_to_edge(now, component, |_, m, _| m == entry);
                    cycle_nodes.extend(back_nodes);
                    cycle_edges.extend(back_edges);
                }
                extended = true;
            }
            if !extended {
                break;
            }
        }

        let mut states: Vec<u32> = Vec::new();
        for &n in prefix {
            if states.last() != Some(&self.state(n)) {
                states.push(self.state(n));
            }
        }
        let back_to = states.len() - 1;
        for &n in &cycle_nodes[1..] {
            if states.last() != Some(&self.state(n)) {
                states.push(self.state(n));
            }
        }
        // The cycle's last state steps back to the entry: drop it if it is the entry.
        if states.len() - 1 > back_to && states.last() == Some(&states[back_to]) {
            states.pop();
        }
        shortest(&mut states, back_to)
    }

    /// Shortest non-empty walk inside sorted `component` starting at `from` and ending with
    /// the first edge `(n, m, e)` that `accepts(n, m, e)` accepts.
    /// Returns `(nodes_after_from, edges)`.
    fn walk_to_edge(
        &self,
        from: u32,
        component: &[u32],
        accepts: impl Fn(u32, u32, u32) -> bool,
    ) -> (Vec<u32>, Vec<(u32, u32, u32)>) {
        let mut parent: HashMap<u32, (u32, u32)> = HashMap::new();
        let mut queue = VecDeque::new();
        parent.insert(from, (from, STUTTER));
        queue.push_back(from);
        while let Some(n) = queue.pop_front() {
            if !self.expanded[n as usize] {
                continue;
            }
            for (m, e) in self.successors(n) {
                if component.binary_search(&m).is_err() {
                    continue;
                }
                if accepts(n, m, e) {
                    let (mut nodes, mut edges) = reconstruct_walk(from, n, &parent);
                    nodes.push(m);
                    edges.push((n, m, e));
                    return (nodes, edges);
                }
                if let std::collections::hash_map::Entry::Vacant(slot) = parent.entry(m) {
                    slot.insert((n, e));
                    queue.push_back(m);
                }
            }
        }
        unreachable!("the target edge is in the strongly connected component")
    }

    /// A shortest path of expanded nodes from one of `from` to a node `to` accepts.
    fn path(&self, from: &[u32], to: impl Fn(u32) -> bool) -> Vec<u32> {
        let mut parent: HashMap<u32, u32> = HashMap::new();
        let mut queue = VecDeque::new();
        for &n in from {
            if parent.insert(n, n).is_none() {
                queue.push_back(n);
            }
        }
        while let Some(n) = queue.pop_front() {
            if to(n) {
                let mut path = vec![n];
                let mut at = n;
                while parent[&at] != at {
                    at = parent[&at];
                    path.push(at);
                }
                path.reverse();
                return path;
            }
            if !self.expanded[n as usize] {
                continue;
            }
            for (m, _) in self.successors(n) {
                if let std::collections::hash_map::Entry::Vacant(slot) = parent.entry(m) {
                    slot.insert(n);
                    queue.push_back(m);
                }
            }
        }
        unreachable!("the component is reachable, and strongly connected")
    }
}

/// Tarjan's bookkeeping for a node.
#[derive(Clone, Copy)]
struct Mark {
    index: u32,
    low: u32,
    on_stack: bool,
}

/// Tarjan's bookkeeping for every node, across the searches from each root: by node, or, for
/// the few nodes of a component searched again, in a map.
struct Marks {
    dense: Vec<Option<Mark>>,
    sparse: Option<HashMap<u32, Mark>>,
    counter: u32,
}

impl Marks {
    fn dense() -> Marks {
        Marks { dense: Vec::new(), sparse: None, counter: 0 }
    }

    fn sparse() -> Marks {
        Marks { dense: Vec::new(), sparse: Some(HashMap::new()), counter: 0 }
    }

    fn get(&self, n: u32) -> Option<Mark> {
        match &self.sparse {
            Some(marks) => marks.get(&n).copied(),
            None => self.dense.get(n as usize).copied().flatten(),
        }
    }

    fn mark(&mut self, n: u32) -> &mut Mark {
        match &mut self.sparse {
            Some(marks) => marks.get_mut(&n).expect("marked"),
            None => self.dense[n as usize].as_mut().expect("marked"),
        }
    }

    fn visit(&mut self, n: u32) {
        let index = self.counter;
        let mark = Mark { index, low: index, on_stack: true };
        self.counter += 1;
        match &mut self.sparse {
            Some(marks) => {
                marks.insert(n, mark);
            }
            None => {
                if self.dense.len() <= n as usize {
                    self.dense.resize(n as usize + 1, None);
                }
                self.dense[n as usize] = Some(mark);
            }
        }
    }

    fn lower(&mut self, n: u32, low: u32) {
        let mark = self.mark(n);
        mark.low = mark.low.min(low);
    }

    fn leave(&mut self, n: u32) {
        self.mark(n).on_stack = false;
    }
}

/// The shortest lasso for the same behavior as `states` stepping back to `states[back_to]`:
/// the loop without repeats, and as early as it can start.
pub(crate) fn shortest(states: &mut Vec<u32>, mut back_to: usize) -> (Vec<u32>, usize) {
    let cycle = &states[back_to..];
    let n = cycle.len();
    let period = (1..=n)
        .find(|p| n.is_multiple_of(*p) && (0..n).all(|i| cycle[i] == cycle[i % p]))
        .expect("a cycle is its own period");
    states.truncate(back_to + period);
    // `.. x, [c0 .. x]` is `.., [x, c0 ..]`.
    while back_to > 0 && states[back_to - 1] == *states.last().expect("a state") {
        states.pop();
        back_to -= 1;
    }
    (std::mem::take(states), back_to)
}

/// Reconstructs `(nodes_after_from, edges)` from `from` to `end` via a BFS parent map.
fn reconstruct_walk(
    from: u32,
    end: u32,
    parent: &HashMap<u32, (u32, u32)>,
) -> (Vec<u32>, Vec<(u32, u32, u32)>) {
    let mut nodes = Vec::new();
    let mut edges = Vec::new();
    let mut at = end;
    while at != from {
        let (prev, e) = parent[&at];
        nodes.push(at);
        edges.push((prev, at, e));
        at = prev;
    }
    nodes.reverse();
    edges.reverse();
    (nodes, edges)
}

/// What Tarjan's algorithm calls with each component: true stops it.
type Emit<'a, P> = dyn FnMut(&mut P, Vec<u32>) -> bool + 'a;

/// A component with a fair cycle that meets every acceptance set.
struct FairCycle {
    component: Vec<u32>,
}

/// Exported liveness predicate for external backends (e.g. `spock_gpu`): a function `f`
/// together with its decoded constant binder arguments (after the state/next parameters).
#[derive(Clone, Debug)]
pub struct LivePred {
    pub f: FnId,
    pub args: Vec<crate::report::Value>,
    pub label: String,
}

/// Exported automaton literal referencing a predicate in `LivePlan::states` or `LivePlan::steps`.
#[derive(Clone, Copy, Debug)]
pub struct LiveLiteral {
    pub step: bool,
    pub pred: u32,
    pub positive: bool,
    pub stutter: Option<bool>,
}

/// Exported generalized Büchi automaton for the negation of one liveness part.
#[derive(Clone, Debug)]
pub struct LiveAutomaton {
    pub initial: Vec<u32>,
    pub labels: Vec<Vec<LiveLiteral>>,
    pub next: Vec<Vec<u32>>,
    pub accepting: Vec<Vec<bool>>,
}

/// Exported fairness instance (weak or strong) referencing state/step predicates in `LivePlan`.
#[derive(Clone, Copy, Debug)]
pub struct LiveFair {
    pub strong: bool,
    pub enabled: u32,
    pub enabled_positive: bool,
    pub taken: u32,
    pub taken_positive: bool,
}

/// Exported liveness property part (negated GBA + fairness constraints).
#[derive(Clone, Debug)]
pub struct LivePart {
    pub name: String,
    pub automaton: LiveAutomaton,
    pub fair: Vec<LiveFair>,
}

/// Complete exported liveness plan (with decoded binder arguments) for GPU liveness checking.
#[derive(Clone, Debug)]
pub struct LivePlan {
    pub states: Vec<LivePred>,
    pub steps: Vec<LivePred>,
    pub parts: Vec<LivePart>,
}

impl Plan {
    /// Exports this liveness plan with decoded constant arguments for external backends.
    pub(crate) fn export(&self, program: &spock_ir::Program, store: &Store) -> LivePlan {
        let decode_pred = |(pred, label): &(Pred, String), state_params: usize| -> LivePred {
            let f = &program.fns[pred.f.index()];
            let args = pred
                .args
                .iter()
                .enumerate()
                .map(|(i, &w)| {
                    let ty = f.locals[state_params + i].ty;
                    crate::report::decode(program, store, w, ty)
                })
                .collect();
            LivePred { f: pred.f, args, label: label.clone() }
        };
        let states = self.states.iter().map(|p| decode_pred(p, 1)).collect();
        let steps = self.steps.iter().map(|p| decode_pred(p, 2)).collect();
        let parts = self
            .parts
            .iter()
            .map(|part| LivePart {
                name: part.name.clone(),
                automaton: LiveAutomaton {
                    initial: part.automaton.initial.clone(),
                    labels: part
                        .automaton
                        .labels
                        .iter()
                        .map(|lits| {
                            lits.iter()
                                .map(|l| LiveLiteral {
                                    step: l.atom.step,
                                    pred: l.atom.pred,
                                    positive: l.positive,
                                    stutter: l.stutter,
                                })
                                .collect()
                        })
                        .collect(),
                    next: part.automaton.next.clone(),
                    accepting: part.automaton.accepting.clone(),
                },
                fair: part
                    .fair
                    .iter()
                    .map(|f| LiveFair {
                        strong: f.strong,
                        enabled: f.enabled,
                        enabled_positive: f.enabled_positive,
                        taken: f.taken,
                        taken_positive: f.taken_positive,
                    })
                    .collect(),
            })
            .collect();
        LivePlan { states, steps, parts }
    }
}
