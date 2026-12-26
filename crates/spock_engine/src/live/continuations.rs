//! Fair continuations of an arbitrary reachable state, not violations of an LTL property.
use super::*;

/// The one-state automaton accepts every behavior (including an infinite stutter);
/// only the model's fairness restricts the suffix. FairValid in Branching.lean does
/// not add weak fairness to Next unless the model declares it.
pub(crate) struct Continuations {
    pub predicates: Plan,
}

impl Continuations {
    pub fn new(clauses: &[Fair], env: &mut Env) -> Result<Self, Error> {
        let mut planner = Planner::default();
        let fair = model_fairness(clauses, &mut planner, env)?;
        Ok(Self::from_instances(planner, fair))
    }

    pub(crate) fn from_instances(planner: Planner, fair: Vec<FairInstance>) -> Self {
        let automaton = Automaton {
            initial: vec![0],
            labels: vec![vec![]],
            next: vec![vec![0]],
            accepting: vec![],
        };
        let part = Part { owner: 0, name: "fair continuation".into(), automaton, fair };
        Self { predicates: planner.finish(vec![part]) }
    }

    /// One state on a fair walk per qualifying reachable SCC is enough: the branch
    /// checker closes these seeds backwards *before* intersecting with any target.
    pub fn cycle_seeds(
        &self,
        values: &Values,
        initial: &[u32],
        evaluate: impl FnOnce(Job) -> Result<(), Error>,
    ) -> Result<Vec<bool>, Error> {
        let search = PartSearch::new(&self.predicates, 0, values, initial);
        if let Some(job) = search.fairness() {
            evaluate(job)?;
        }
        Ok(Self::mark_seeds(search, values.graph.states()))
    }

    /// Extended temporal properties already evaluated the predicates on the whole graph.
    pub fn evaluated_cycle_seeds(&self, values: &Values, initial: &[u32]) -> Vec<bool> {
        let search = PartSearch::new(&self.predicates, 0, values, initial);
        Self::mark_seeds(search, values.graph.states())
    }

    fn mark_seeds(mut search: PartSearch<'_>, states: usize) -> Vec<bool> {
        let mut seeds = vec![false; states];
        for component in std::mem::take(&mut search.candidates) {
            if let Some(cycle) = search.product.fair_component(component) {
                seeds[search.product.state(cycle.component[0]) as usize] = true;
            }
        }
        seeds
    }
}
