//! Finite-prefix monitors for the pure-past fragment of `TypedTLA/Past.lean`.
//!
//! Explore `(user_state, MonitorBits)`, not just `user_state`: two paths can
//! reach the same user state with different histories. The monitor doesn't
//! change what `Next`, fairness, or a state predicate sees as the user state.

mod lower;
pub(crate) mod product;
pub(crate) use lower::Properties;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct NodeId(pub(crate) usize);

/// A pure-past formula DAG in dependency order. Leaves are state predicates,
/// not action predicates or future formulas; lowering must reject those.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Node<A> {
    Atom(A),
    Not(NodeId),
    And(NodeId, NodeId),
    Or(NodeId, NodeId),
    Implies(NodeId, NodeId),
    Once(NodeId),
    Historically(NodeId),
    Since(NodeId, NodeId),
    Previously(NodeId),
    WeakPreviously(NodeId),
    PrevDistinct(NodeId),
}

impl<A> Node<A> {
    fn operands(&self) -> [Option<NodeId>; 2] {
        match *self {
            Self::Atom(_) => [None, None],
            Self::Not(a)
            | Self::Once(a)
            | Self::Historically(a)
            | Self::Previously(a)
            | Self::WeakPreviously(a)
            | Self::PrevDistinct(a) => [Some(a), None],
            Self::And(a, b) | Self::Or(a, b) | Self::Implies(a, b) | Self::Since(a, b) => {
                [Some(a), Some(b)]
            }
        }
    }
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) enum PlanError {
    /// Cyclic, forward, or nonexistent operand.
    InvalidOperand {
        node: NodeId,
        operand: NodeId,
    },
    InvalidRoot(NodeId),
}

/// An edge between adjacent indices, classified by exact equality of the
/// original user states, not the monitor bits, a view, or an atom valuation.
#[derive(Clone, Copy, Debug)]
pub(crate) enum UserStep {
    Stutter,
    Change,
}

/// An opaque product-state component, comparable/hashable within one plan.
/// Includes visible root labels and just the values needed by future steps.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) enum MonitorBits {
    // Most plans fit in one word. Keep it in the history key itself
    // instead of allocating a second object for every discovered pair.
    Single(u64),
    Multiple(Box<[u64]>),
}

impl MonitorBits {
    fn words(&self) -> &[u64] {
        match self {
            Self::Single(word) => std::slice::from_ref(word),
            Self::Multiple(words) => words,
        }
    }

    fn words_mut(&mut self) -> &mut [u64] {
        match self {
            Self::Single(word) => std::slice::from_mut(word),
            Self::Multiple(words) => words,
        }
    }

    fn get(&self, index: usize) -> bool {
        self.words()[index / 64] & (1 << (index % 64)) != 0
    }

    fn set(&mut self, index: usize) {
        self.words_mut()[index / 64] |= 1 << (index % 64);
    }
}

pub(crate) struct MonitorPlan<A> {
    nodes: Vec<Node<A>>,
    /// Node slots in the packed state; None means evaluation scratch only.
    slots: Vec<Option<usize>>,
    roots: Vec<usize>,
    bit_count: usize,
}

impl<A> MonitorPlan<A> {
    /// `roots` are the formulas the caller will read, in label order.
    pub(crate) fn new(nodes: Vec<Node<A>>, roots: &[NodeId]) -> Result<Self, PlanError> {
        let mut retained = vec![false; nodes.len()];
        for &root in roots {
            *retained.get_mut(root.0).ok_or(PlanError::InvalidRoot(root))? = true;
        }
        for (index, node) in nodes.iter().enumerate() {
            for operand in node.operands().into_iter().flatten() {
                if operand.0 >= index {
                    return Err(PlanError::InvalidOperand { node: NodeId(index), operand });
                }
            }
            match *node {
                Node::Once(_) | Node::Historically(_) | Node::Since(_, _) => retained[index] = true,
                Node::Previously(a) | Node::WeakPreviously(a) => retained[a.0] = true,
                Node::PrevDistinct(a) => {
                    retained[a.0] = true;
                    retained[index] = true;
                }
                _ => {}
            }
        }
        let mut bit_count = 0;
        let slots: Vec<_> = retained
            .into_iter()
            .map(|keep| {
                keep.then(|| {
                    let slot = bit_count;
                    bit_count += 1;
                    slot
                })
            })
            .collect();
        let roots = roots
            .iter()
            .map(|&root| slots[root.0].ok_or(PlanError::InvalidRoot(root)))
            .collect::<Result<_, _>>()?;
        Ok(Self { nodes, slots, roots, bit_count })
    }

    fn empty_bits(&self) -> MonitorBits {
        match self.bit_count.div_ceil(64) {
            1 => MonitorBits::Single(0),
            n => MonitorBits::Multiple(vec![0; n].into_boxed_slice()),
        }
    }

    /// Observe index zero. `atom` evaluates leaves on this index's user state.
    /// Evaluation is eager, including operands whose values may be needed at
    /// later indices. A fallible leaf aborts rather than supplying a truth value.
    #[cfg(test)]
    fn initialize<E>(&self, atom: impl FnMut(&A) -> Result<bool, E>) -> Result<MonitorBits, E> {
        let mut bits = self.empty_bits();
        self.observe(None, atom, &mut Vec::new(), &mut bits)?;
        Ok(bits)
    }

    /// Observe the next index. `previous` must come from this plan. Even a
    /// stutter must be supplied: `previously` can change its output on one,
    /// including when it occurs under another past operator.
    #[cfg(test)]
    fn advance<E>(
        &self,
        previous: &MonitorBits,
        step: UserStep,
        atom: impl FnMut(&A) -> Result<bool, E>,
    ) -> Result<MonitorBits, E> {
        assert_eq!(previous.words().len(), self.bit_count.div_ceil(64));
        let mut bits = self.empty_bits();
        self.observe(Some((previous, step)), atom, &mut Vec::new(), &mut bits)?;
        Ok(bits)
    }

    /// Read a designated root by its position in the plan's `roots` list.
    /// `bits` must come from this plan.
    pub(crate) fn label(&self, bits: &MonitorBits, root: usize) -> Option<bool> {
        assert_eq!(bits.words().len(), self.bit_count.div_ceil(64));
        self.roots.get(root).map(|&slot| bits.get(slot))
    }

    fn observe<E>(
        &self,
        previous: Option<(&MonitorBits, UserStep)>,
        mut atom: impl FnMut(&A) -> Result<bool, E>,
        now: &mut Vec<bool>,
        bits: &mut MonitorBits,
    ) -> Result<(), E> {
        now.clear();
        bits.words_mut().fill(0);
        let prior = |bits: &MonitorBits, node: NodeId| {
            let slot = self.slots[node.0].expect("`new` retains every node a past operator reads");
            bits.get(slot)
        };
        for (index, node) in self.nodes.iter().enumerate() {
            let me = NodeId(index);
            let value = match *node {
                Node::Atom(ref atom_id) => atom(atom_id)?,
                Node::Not(a) => !now[a.0],
                Node::And(a, b) => now[a.0] && now[b.0],
                Node::Or(a, b) => now[a.0] || now[b.0],
                Node::Implies(a, b) => !now[a.0] || now[b.0],
                Node::Once(a) => now[a.0] || previous.is_some_and(|(p, _)| prior(p, me)),
                Node::Historically(a) => now[a.0] && previous.is_none_or(|(p, _)| prior(p, me)),
                Node::Since(a, b) => {
                    now[b.0] || (now[a.0] && previous.is_some_and(|(p, _)| prior(p, me)))
                }
                Node::Previously(a) => previous.is_some_and(|(p, _)| prior(p, a)),
                Node::WeakPreviously(a) => previous.is_none_or(|(p, _)| prior(p, a)),
                Node::PrevDistinct(a) => match previous {
                    None => false,
                    Some((p, UserStep::Change)) => prior(p, a),
                    // The previous run's last index is unchanged on a stutter.
                    Some((p, UserStep::Stutter)) => prior(p, me),
                },
            };
            now.push(value);
            if let Some(slot) = self.slots[index]
                && value
            {
                bits.set(slot);
            }
        }
        Ok(())
    }
}

#[cfg(test)]
#[path = "past/tests.rs"]
mod tests;
