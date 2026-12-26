//! CTL over progressing behaviors (`Branching.lean`, `Bounded.lean`). A path takes
//! non-stuttering successors until it stops at a deadlock or changes states forever.
//! Finite prefixes can always be extended to such a path.

use std::cell::OnceCell;
use std::collections::HashMap;

use spock_ir::{BranchFormula as Formula, BranchOp, FnId, Program, Property, Temporal, Type};

use crate::live::Graph;
use crate::report::WitnessKind;
use crate::rt::Error;

#[cfg(test)]
mod tests;

#[derive(Default)]
pub(crate) struct Properties<'p> {
    pub formulas: Vec<(&'p str, &'p Formula)>,
    pub predicates: Vec<(FnId, String)>,
    pub indices: HashMap<FnId, u32>,
}

impl<'p> Properties<'p> {
    pub fn uses_fair_paths(&self) -> bool {
        self.formulas
            .iter()
            .any(|(_, f)| f.path_ops().any(|op| matches!(op, BranchOp::PossiblyFair(_))))
    }

    pub fn uses_ordinary_paths(&self) -> bool {
        self.formulas
            .iter()
            .any(|(_, f)| f.path_ops().any(|op| !matches!(op, BranchOp::PossiblyFair(_))))
    }

    pub fn add(&mut self, program: &Program, property: &'p Property) -> Result<(), Error> {
        let Temporal::Branch(formula) = &property.formula else {
            if contains_branch(&property.formula) {
                return Err(Error::new("branching formulas must be at the root of a property")
                    .at(property.span));
            }
            return Ok(());
        };
        formula.check_depth().map_err(|why| Error::new(why).at(property.span))?;
        try_leaves(formula, &mut |f| {
            let valid = program.fns.get(f.index()).is_some_and(|pred| {
                pred.params == 1
                    && pred.locals.first().is_some_and(|local| {
                        program.tys.get(local.ty.index()) == Some(&Type::Def(program.state))
                    })
                    && program.tys.get(pred.ret.index()) == Some(&Type::Bool)
            });
            if !valid {
                return Err(Error::new(
                    "a branching predicate must take one state and return Bool",
                )
                .at(property.span));
            }
            self.indices.entry(f).or_insert_with(|| {
                let k = self.predicates.len() as u32;
                self.predicates.push((f, property.name.clone()));
                k
            });
            Ok(())
        })?;
        self.formulas.push((&property.name, formula));
        Ok(())
    }
}

fn contains_branch(formula: &Temporal) -> bool {
    let mut nodes = vec![formula];
    while let Some(node) = nodes.pop() {
        match node {
            Temporal::Branch(_) => return true,
            Temporal::Not(p)
            | Temporal::Always(p)
            | Temporal::Eventually(p)
            | Temporal::All(_, _, p)
            | Temporal::Any(_, _, p)
            | Temporal::ExistsVar { body: p, .. }
            | Temporal::ForallVar { body: p, .. } => nodes.push(p),
            Temporal::Implies(p, q) | Temporal::LeadsTo(p, q) | Temporal::Guarantees(p, q) => {
                nodes.push(p);
                nodes.push(q);
            }
            Temporal::And(ps) | Temporal::Or(ps) => nodes.extend(ps),
            Temporal::State(..)
            | Temporal::Step(..)
            | Temporal::Past(_)
            | Temporal::Probability(..) => {}
        }
    }
    false
}

/// The functions a formula reads, in syntactic order.
fn try_leaves(
    formula: &Formula,
    visit: &mut impl FnMut(FnId) -> Result<(), Error>,
) -> Result<(), Error> {
    match formula {
        Formula::State(f) => visit(*f),
        Formula::Not(p) | Formula::Paths(_, p) => try_leaves(p, visit),
        Formula::And(p, q) | Formula::Or(p, q) | Formula::Implies(p, q) => {
            try_leaves(p, visit)?;
            try_leaves(q, visit)
        }
    }
}

/// A counterexample when a single path proves the failure, otherwise only a diagnostic.
/// For example, no path by itself can prove that EF fails.
pub(crate) struct Failure {
    pub states: Vec<u32>,
    pub end: End,
}

pub(crate) enum End {
    Diagnostic,
    Deadlock,
    Cycle(usize),
}

pub(crate) enum Decision {
    Holds,
    Witness { kind: WitnessKind, states: Vec<u32> },
    Fails(Failure),
}

pub(crate) struct Check<'a> {
    next: &'a Graph,
    // EX and zero-change budgets need no reverse edges.
    prev: OnceCell<Graph>,
    /// Absent when there are no fairness obligations: every state has a valid continuation.
    fair_states: Option<Vec<bool>>,
}

// Ranks are measured in changes. Since every state is admitted at most once, every
// finite rank is less than the number of states, even when k is u32::MAX.
const NEVER: u32 = u32::MAX;

fn within(rank: u32, bound: Option<u32>) -> bool {
    rank != NEVER && bound.is_none_or(|k| rank <= k)
}

impl<'a> Check<'a> {
    pub fn new(next: &'a Graph) -> Self {
        Self { next, prev: OnceCell::new(), fair_states: None }
    }

    /// Shift invariance: any valid finite prefix can precede a fair continuation.
    pub fn with_fair_cycles(mut self, seeds: &[bool]) -> Self {
        self.fair_states = Some(self.fair_predecessors(seeds));
        self
    }

    pub fn fair_predecessors(&self, seeds: &[bool]) -> Vec<bool> {
        self.ranks(seeds, false, None).into_iter().map(|r| r != NEVER).collect()
    }

    fn reach_ranks(&self, mut target: Vec<bool>, op: &BranchOp, bound: Option<u32>) -> Vec<u32> {
        if matches!(op, BranchOp::PossiblyFair(_))
            && let Some(fair) = &self.fair_states
        {
            for (holds, admits_fair_suffix) in target.iter_mut().zip(fair) {
                *holds &= *admits_fair_suffix;
            }
        }
        self.ranks(&target, false, bound)
    }

    /// Backward BFS (EF), or the same layered queue with universal admission (AF).
    /// AF admits a non-target only when it has successors and every one has been
    /// admitted. Its rank is one more than the greatest of those successors' ranks.
    /// A finite budget needs exact ranks only up to the deadline. Larger
    /// ranks and unreachable states both fail every remaining budget.
    fn ranks(&self, target: &[bool], all: bool, bound: Option<u32>) -> Vec<u32> {
        if bound == Some(0) {
            return target.iter().map(|&holds| if holds { 0 } else { NEVER }).collect();
        }
        let mut ranks = vec![NEVER; target.len()];
        let mut queue = Vec::new();
        for (s, &holds) in target.iter().enumerate() {
            if holds {
                ranks[s] = 0;
                queue.push(s as u32);
            }
        }
        if queue.is_empty() || queue.len() == target.len() {
            return ranks;
        }
        let prev = self.prev.get_or_init(|| self.next.reverse());
        let mut left: Vec<_> = if all {
            (0..target.len()).map(|s| self.next.successors(s as u32).len()).collect()
        } else {
            Vec::new()
        };
        let mut head = 0;
        while let Some(&t) = queue.get(head) {
            // Queue ranks are nondecreasing, including for universal admission.
            if Some(ranks[t as usize]) == bound {
                break;
            }
            head += 1;
            for &s in prev.successors(t) {
                let i = s as usize;
                if ranks[i] != NEVER {
                    continue;
                }
                if all {
                    left[i] -= 1;
                    if left[i] > 0 {
                        continue;
                    }
                }
                ranks[i] = ranks[t as usize] + 1;
                queue.push(s);
            }
        }
        ranks
    }

    fn unary(&self, op: &BranchOp, mut p: Vec<bool>) -> Vec<bool> {
        let ranks = match op {
            BranchOp::PossiblyNext => {
                return (0..p.len())
                    .map(|s| self.next.successors(s as u32).iter().any(|&t| p[t as usize]))
                    .collect();
            }
            BranchOp::Possibly(k) | BranchOp::PossiblyFair(k) => self.reach_ranks(p, op, *k),
            BranchOp::Inevitably(k) => self.ranks(&p, true, *k),
            BranchOp::Always(_) | BranchOp::PotentiallyAlways => {
                for b in &mut p {
                    *b = !*b;
                }
                match op {
                    BranchOp::Always(k) => self.ranks(&p, false, *k),
                    _ => self.ranks(&p, true, None),
                }
            }
        };
        ranks
            .into_iter()
            .map(|rank| match op {
                BranchOp::Possibly(k) | BranchOp::PossiblyFair(k) | BranchOp::Inevitably(k) => {
                    within(rank, *k)
                }
                BranchOp::Always(k) => !within(rank, *k),
                BranchOp::PotentiallyAlways => rank == NEVER,
                BranchOp::PossiblyNext => unreachable!(),
            })
            .collect()
    }

    fn truth(&self, formula: &Formula, atom: &impl Fn(FnId, u32) -> bool) -> Vec<bool> {
        match formula {
            Formula::State(f) => (0..self.next.states()).map(|s| atom(*f, s as u32)).collect(),
            Formula::Not(p) => self.truth(p, atom).into_iter().map(|b| !b).collect(),
            Formula::Paths(op, p) => self.unary(op, self.truth(p, atom)),
            Formula::And(p, q) | Formula::Or(p, q) | Formula::Implies(p, q) => self
                .truth(p, atom)
                .into_iter()
                .zip(self.truth(q, atom))
                .map(|(p, q)| match formula {
                    Formula::And(..) => p && q,
                    Formula::Or(..) => p || q,
                    Formula::Implies(..) => !p || q,
                    _ => unreachable!(),
                })
                .collect(),
        }
    }

    /// Follow strictly decreasing distances, breaking ties in the graph's stable BFS order.
    fn shortest(&self, mut s: u32, ranks: &[u32]) -> Vec<u32> {
        let mut states = vec![s];
        while ranks[s as usize] != 0 {
            let rank = ranks[s as usize] - 1;
            s = *self
                .next
                .successors(s)
                .iter()
                .find(|&&t| ranks[t as usize] == rank)
                .expect("a step toward a ranked target");
            states.push(s);
        }
        states
    }

    pub fn decide(
        &self,
        formula: &Formula,
        initial: &[u32],
        atom: impl Fn(FnId, u32) -> bool,
    ) -> Decision {
        if let Formula::Paths(op @ (BranchOp::Possibly(k) | BranchOp::PossiblyFair(k)), p) = formula
        {
            let ranks = self.reach_ranks(self.truth(p, &atom), op, *k);
            if let Some(&s) = initial.iter().find(|&&s| !within(ranks[s as usize], *k)) {
                return Decision::Fails(Failure { states: vec![s], end: End::Diagnostic });
            }
            // Every initial was checked. Show one shortest example, not a proof for the others.
            let Some(&s) = initial.iter().min_by_key(|&&s| ranks[s as usize]) else {
                return Decision::Holds;
            };
            let kind = if matches!(op, BranchOp::PossiblyFair(_)) {
                WitnessKind::FairReachability
            } else {
                WitnessKind::Reachability
            };
            return Decision::Witness { kind, states: self.shortest(s, &ranks) };
        }
        match self.failure(formula, initial, &atom) {
            None => Decision::Holds,
            Some(failure) => Decision::Fails(failure),
        }
    }

    fn failure(
        &self,
        formula: &Formula,
        initial: &[u32],
        atom: impl Fn(FnId, u32) -> bool,
    ) -> Option<Failure> {
        match formula {
            Formula::Paths(BranchOp::Always(k), p) => {
                let mut bad = self.truth(p, &atom);
                for b in &mut bad {
                    *b = !*b;
                }
                let ranks = self.ranks(&bad, false, *k);
                // Shortest prefix across all initial states, breaking ties in BFS order.
                let s = initial
                    .iter()
                    .copied()
                    .filter(|&s| within(ranks[s as usize], *k))
                    .min_by_key(|&s| ranks[s as usize])?;
                Some(Failure { states: self.shortest(s, &ranks), end: End::Diagnostic })
            }
            Formula::Paths(BranchOp::Inevitably(k), p) => {
                let ranks = self.ranks(&self.truth(p, &atom), true, *k);
                let s = initial.iter().copied().find(|&s| !within(ranks[s as usize], *k))?;
                Some(self.avoiding(s, &ranks, *k))
            }
            _ => {
                let truth = self.truth(formula, &atom);
                let s = initial.iter().copied().find(|&s| !truth[s as usize])?;
                Some(Failure { states: vec![s], end: End::Diagnostic })
            }
        }
    }

    fn avoiding(&self, mut s: u32, ranks: &[u32], mut budget: Option<u32>) -> Failure {
        let mut states = Vec::new();
        let mut seen = HashMap::new();
        let end = loop {
            if let Some(to) = seen.insert(s, states.len()) {
                break End::Cycle(to);
            }
            states.push(s);
            let successors = self.next.successors(s);
            if successors.is_empty() {
                break End::Deadlock;
            }
            if budget == Some(0) {
                break End::Diagnostic;
            }
            budget = budget.map(|k| k - 1);
            s = *successors
                .iter()
                .find(|&&t| !within(ranks[t as usize], budget))
                .expect("a step that avoids the AF goal within the remaining budget");
        };
        Failure { states, end }
    }
}
