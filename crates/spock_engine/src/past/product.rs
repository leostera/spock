//! `always(pure_past)` on the completed, exact user-state graph.

use std::{collections::VecDeque, rc::Rc};

use rustc_hash::FxHashSet;
use spock_ir::Model;

use super::{MonitorBits, MonitorPlan, Node, UserStep};
use crate::{live::Graph, rt::Error};

/// The base graph's size bound does not bound the number of histories per state.
const DEFAULT_PRODUCT_LIMIT: u64 = 1_000_000;

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Failure {
    /// The failing root's position in the monitor plan.
    pub root: usize,
    /// Shortest prefix in base graph numbers, with repeats for stutters.
    pub states: Vec<u32>,
}

/// Refuse settings for which checking all prefixes of this graph would not
/// establish safety in the model. Call at setup even if Init yields no states.
pub(crate) fn check_model(model: &Model) -> Result<(), Error> {
    let why = if !model.symmetry.is_empty() || model.view.is_some() {
        "symmetry and views can merge unequal user states"
    } else if !model.constraints.is_empty() || !model.step_constraints.is_empty() {
        "the graph omits successors cut by state or step constraints"
    } else if !model.fairness.is_empty() {
        "the check does not restrict prefixes to those with fair extensions"
    } else {
        return Ok(());
    };
    Err(Error::new(format!("cannot check pure-past safety: {why}")).at(model.span))
}

/// Check all designated `always` roots in a single product search. The caller
/// supplies the complete reachable graph from a successful base search, with
/// one ID per whole user state, and all its initial IDs. It must lower only
/// pure-past formulas (no future, action or branching-time operands).
/// `max_distinct` bounds product states separately from the base search.
/// Exceeding it or failing to evaluate an atom is an error, never success.
pub(crate) fn check<A>(
    model: &Model,
    graph: &Graph,
    initial: &[u32],
    plan: &MonitorPlan<A>,
    max_distinct: Option<u64>,
    mut atom: impl FnMut(u32, &A) -> Result<bool, Error>,
) -> Result<Option<Failure>, Error> {
    check_model(model)?;
    if initial.iter().any(|&s| s as usize >= graph.states()) {
        return Err(Error::new("a pure-past initial state is outside the reachable graph"));
    }
    let mut product = Product::new(plan, max_distinct.unwrap_or(DEFAULT_PRODUCT_LIMIT));
    // Reuse both buffers on every edge. Copy the key only when it names
    // a new history, since many incoming edges lead to the same pair.
    let mut now = Vec::with_capacity(plan.nodes.len());
    let mut probe = (0, plan.empty_bits());
    for &state in initial {
        probe.0 = state;
        plan.observe(None, |a| atom(state, a), &mut now, &mut probe.1)?;
        if let Some(failure) = product.discover(&probe, None)? {
            return Ok(Some(failure));
        }
    }
    // With no raw previous anywhere, a stutter is a self-loop in
    // the product. Even prev_distinct keeps its previous-run sample.
    // Check all nodes, because a nested raw previous can change a
    // hidden latch while the root labels stay the same.
    let count_ticks =
        plan.nodes.iter().any(|node| matches!(node, Node::Previously(_) | Node::WeakPreviously(_)));
    while let Some((parent, key)) = product.pending.pop_front() {
        let (from, bits) = &*key;
        // Graph drops explicit self-edges. Supply observable stutters
        // in sorted order, including at dead ends.
        let others = graph.successors(*from);
        let at = if count_ticks { others.partition_point(|to| to < from) } else { 0 };
        let stutter = count_ticks.then_some(*from);
        for to in others[..at].iter().copied().chain(stutter).chain(others[at..].iter().copied()) {
            let step = if *from == to { UserStep::Stutter } else { UserStep::Change };
            probe.0 = to;
            plan.observe(Some((bits, step)), |a| atom(to, a), &mut now, &mut probe.1)?;
            if let Some(failure) = product.discover(&probe, Some(parent))? {
                return Ok(Some(failure));
            }
        }
    }
    Ok(None)
}

/// The queue and the seen set share a key while it is pending. Backlinks need
/// only the original state number, including when the product edge stutters.
struct Product<'a, A> {
    plan: &'a MonitorPlan<A>,
    limit: u64,
    seen: FxHashSet<Rc<(u32, MonitorBits)>>,
    pending: VecDeque<(usize, Rc<(u32, MonitorBits)>)>,
    parents: Vec<(u32, Option<usize>)>,
}

impl<'a, A> Product<'a, A> {
    fn new(plan: &'a MonitorPlan<A>, limit: u64) -> Self {
        Self {
            plan,
            limit,
            seen: FxHashSet::default(),
            pending: VecDeque::new(),
            parents: Vec::new(),
        }
    }

    fn discover(
        &mut self,
        key: &(u32, MonitorBits),
        parent: Option<usize>,
    ) -> Result<Option<Failure>, Error> {
        if self.seen.contains(key) {
            return Ok(None);
        }
        // All initial states are discovered before edges; FIFO then discovers
        // every prefix length before the next. Report a known violation even
        // if we have no room to enqueue another state.
        let state = key.0;
        let root = (0..self.plan.roots.len()).find(|&i| self.plan.label(&key.1, i) == Some(false));
        if let Some(root) = root {
            return Ok(Some(Failure { root, states: self.trace(state, parent) }));
        }
        if self.seen.len() as u64 >= self.limit {
            return Err(Error::new(format!(
                "pure-past product would exceed {} distinct states",
                self.limit
            )));
        }
        let key = Rc::new(key.clone());
        self.seen.insert(Rc::clone(&key));
        self.pending.push_back((self.parents.len(), key));
        self.parents.push((state, parent));
        Ok(None)
    }

    fn trace(&self, state: u32, mut parent: Option<usize>) -> Vec<u32> {
        let mut trace = vec![state];
        while let Some(index) = parent {
            let (state, prev) = self.parents[index];
            trace.push(state);
            parent = prev;
        }
        trace.reverse();
        trace
    }
}

#[cfg(test)]
#[path = "product_tests.rs"]
mod tests;
