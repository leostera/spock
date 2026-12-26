//! Exact finite MDP reachability, following `TypedTLA/Probability.lean`.
//!
//! The scheduler picks a choice, then nature picks an outcome from that choice's
//! nonempty support. Each listed outcome must have strictly positive probability;
//! zero-probability outcomes do not belong in the support. Only membership matters,
//! not weights or multiplicity. The solver does not add stutter choices or filter
//! explicit self-loops. At a deadlock the scheduler can only stay at the same state.

/// A candidate choice before validation. Disabled choices are not offered to the scheduler.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Choice {
    Disabled,
    /// One choice, with a nonempty list of positive-probability outcomes.
    Enabled(Vec<usize>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum InvalidMdp {
    EmptySupport { state: usize, choice: usize },
    UnknownOutcome { state: usize, choice: usize, outcome: usize },
}

impl std::fmt::Display for InvalidMdp {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::EmptySupport { state, choice } => {
                write!(f, "state {state}, choice {choice}: enabled support is empty")
            }
            Self::UnknownOutcome { state, choice, outcome } => {
                write!(f, "state {state}, choice {choice}: unknown outcome {outcome}")
            }
        }
    }
}

impl std::error::Error for InvalidMdp {}

/// Validated finite MDP over dense state indices. The reverse index keeps a
/// separate identity for every enabled choice, even ones with identical supports.
pub struct Mdp {
    enabled_counts: Vec<usize>,
    choice_sources: Vec<usize>,
    incoming_choices: Vec<Vec<usize>>,
}

/// Membership by state index; the caller decides which states are initial.
#[derive(Debug, PartialEq, Eq)]
pub struct Reachability {
    /// Some scheduler gives `Pr(eventually target) > 0`.
    pub positively_exists: Vec<bool>,
    /// Every scheduler gives `Pr(eventually target) > 0`.
    pub positively_all: Vec<bool>,
    /// Every scheduler gives `Pr(eventually target) = 1`.
    pub almost_surely: Vec<bool>,
}

impl Mdp {
    /// The outer index is the source state, including states with no enabled
    /// choices. An empty enabled support is invalid, not a deadlock or a stutter.
    pub fn new(rows: &[Vec<Choice>]) -> Result<Self, InvalidMdp> {
        let mut mdp = Self::empty(rows.len());
        for (state, choices) in rows.iter().enumerate() {
            mdp.add_row(state, choices)?;
        }
        Ok(mdp)
    }

    pub(crate) fn empty(states: usize) -> Self {
        Self {
            enabled_counts: vec![0; states],
            choice_sources: Vec::new(),
            incoming_choices: vec![Vec::new(); states],
        }
    }

    /// Build the reverse index as each source is replayed. The caller may
    /// discard its supports immediately and must discard the MDP on error.
    pub(crate) fn add_row(&mut self, state: usize, choices: &[Choice]) -> Result<(), InvalidMdp> {
        for (choice, candidate) in choices.iter().enumerate() {
            let Choice::Enabled(outcomes) = candidate else {
                continue;
            };
            if outcomes.is_empty() {
                return Err(InvalidMdp::EmptySupport { state, choice });
            }
            let id = self.choice_sources.len();
            self.choice_sources.push(state);
            self.enabled_counts[state] += 1;
            for &outcome in outcomes {
                let incoming = self
                    .incoming_choices
                    .get_mut(outcome)
                    .ok_or(InvalidMdp::UnknownOutcome { state, choice, outcome })?;
                incoming.push(id);
            }
        }
        Ok(())
    }

    /// Compute all three qualitative regions in time linear in the size of the MDP.
    /// A state where `target` already holds wins, even if it is deadlocked.
    pub fn reachability(&self, target: impl FnMut(usize) -> bool) -> Reachability {
        let target: Vec<_> = (0..self.enabled_counts.len()).map(target).collect();
        let positively_exists = self.reach_before_masks(target.clone(), |_| false);
        let positively_all = self.positive_attractor(target.clone());

        // The complement of PositivelyAll is the greatest target-free trap:
        // outside the attractor a state is not a target and is either deadlocked
        // or has a choice with all outcomes outside. No trap can intersect the
        // attractor, by induction on the order in which it acquires states.
        let trap = positively_all.iter().map(|&hit| !hit).collect();
        // Lean's almostSurely_iff_no_trap_before_target: a later trap cannot
        // spoil a run that has already visited the target.
        let almost_surely = self
            .reach_before_masks(trap, |s| target[s])
            .into_iter()
            .map(|reaches_trap| !reaches_trap)
            .collect();
        Reachability { positively_exists, positively_all, almost_surely }
    }

    /// Positive reachability under some scheduler without passing through `avoid`
    /// first. As in Lean's `ReachBefore`, `target` wins if both hold at the same state.
    pub fn reach_before(
        &self,
        avoid: impl FnMut(usize) -> bool,
        target: impl FnMut(usize) -> bool,
    ) -> Vec<bool> {
        let states = 0..self.enabled_counts.len();
        let avoid: Vec<_> = states.clone().map(avoid).collect();
        self.reach_before_masks(states.map(target).collect(), |s| avoid[s])
    }

    fn reach_before_masks(
        &self,
        mut reached: Vec<bool>,
        avoid: impl Fn(usize) -> bool,
    ) -> Vec<bool> {
        let mut work = seed(&reached);
        while let Some(outcome) = work.pop() {
            for &choice in &self.incoming_choices[outcome] {
                let source = self.choice_sources[choice];
                if !reached[source] && !avoid(source) {
                    reached[source] = true;
                    work.push(source);
                }
            }
        }
        reached
    }

    /// Least fixed point of Lean's `posAllStep`. Each enabled choice must have
    /// at least one outcome in the attractor. Deadlocks never acquire a state
    /// unless seeded as targets: there is no choice to decrement their counter.
    fn positive_attractor(&self, mut reached: Vec<bool>) -> Vec<bool> {
        let mut work = seed(&reached);
        let mut pending = self.enabled_counts.clone();
        let mut choice_hits = vec![false; self.choice_sources.len()];
        while let Some(outcome) = work.pop() {
            for &choice in &self.incoming_choices[outcome] {
                if choice_hits[choice] {
                    continue;
                }
                choice_hits[choice] = true;
                let source = self.choice_sources[choice];
                pending[source] -= 1;
                if pending[source] == 0 && !reached[source] {
                    reached[source] = true;
                    work.push(source);
                }
            }
        }
        reached
    }
}

fn seed(states: &[bool]) -> Vec<usize> {
    states.iter().enumerate().filter_map(|(state, &included)| included.then_some(state)).collect()
}

#[cfg(test)]
#[path = "probability_tests.rs"]
mod tests;
