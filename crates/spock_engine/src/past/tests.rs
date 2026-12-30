use super::*;
use std::{collections::HashSet, convert::Infallible};

// Four distinct user states, including 1 and 3 with identical atom
// valuations. The reference and the advancing monitor compare full states.
fn atom(id: &usize, state: u8) -> Result<bool, Infallible> {
    let values = [0b00, 0b01, 0b10, 0b01];
    Ok(values[usize::from(state)] & (1 << id) != 0)
}

// Direct bounded quantification over the trace, not a second implementation
// of the update equations. In particular, `Since` searches for a witness.
fn satisfies(nodes: &[Node<usize>], n: NodeId, trace: &[u8], i: usize) -> bool {
    let at = |id, j| satisfies(nodes, id, trace, j);
    match nodes[n.0] {
        Node::Atom(id) => atom(&id, trace[i]).unwrap(),
        Node::Not(a) => !at(a, i),
        Node::And(a, b) => at(a, i) && at(b, i),
        Node::Or(a, b) => at(a, i) || at(b, i),
        Node::Implies(a, b) => !at(a, i) || at(b, i),
        Node::Once(a) => (0..=i).any(|j| at(a, j)),
        Node::Historically(a) => (0..=i).all(|j| at(a, j)),
        Node::Since(a, b) => (0..=i).any(|j| at(b, j) && (j + 1..=i).all(|k| at(a, k))),
        Node::Previously(a) => i > 0 && at(a, i - 1),
        Node::WeakPreviously(a) => i == 0 || at(a, i - 1),
        Node::PrevDistinct(a) => (0..i).any(|j| {
            trace[j] != trace[i] && trace[j + 1..=i].iter().all(|s| *s == trace[i]) && at(a, j)
        }),
    }
}

fn formulas(depth: usize, raw_previous: bool, prev_distinct: bool) -> Vec<Node<usize>> {
    let mut nodes = vec![Node::Atom(0), Node::Atom(1)];
    let mut lower = 0;
    for _ in 0..depth {
        let upper = nodes.len();
        for a in (0..upper).map(NodeId) {
            if a.0 >= lower {
                nodes.extend([Node::Not(a), Node::Once(a), Node::Historically(a)]);
                if raw_previous {
                    nodes.extend([Node::Previously(a), Node::WeakPreviously(a)]);
                }
                if prev_distinct {
                    nodes.push(Node::PrevDistinct(a));
                }
            }
            for b in (0..upper).map(NodeId) {
                if a.0 >= lower || b.0 >= lower {
                    nodes.extend([
                        Node::And(a, b),
                        Node::Or(a, b),
                        Node::Implies(a, b),
                        Node::Since(a, b),
                    ]);
                }
            }
        }
        lower = upper;
    }
    nodes
}

fn all_prefixes(max_len: usize, mut visit: impl FnMut(&[u8])) {
    for len in 1..=max_len {
        let mut trace = vec![0; len];
        for mut encoded in 0..4_usize.pow(len as u32) {
            for state in &mut trace {
                *state = (encoded % 4) as u8;
                encoded /= 4;
            }
            visit(&trace);
        }
    }
}

fn step(from: u8, to: u8) -> UserStep {
    if from == to { UserStep::Stutter } else { UserStep::Change }
}

fn observe_prefix(plan: &MonitorPlan<usize>, trace: &[u8]) -> MonitorBits {
    let mut bits = plan.initialize(|id| atom(id, trace[0])).unwrap();
    for pair in trace.windows(2) {
        bits = plan.advance(&bits, step(pair[0], pair[1]), |id| atom(id, pair[1])).unwrap();
    }
    bits
}

#[test]
fn matches_all_depth_two_formulas_on_all_prefixes_through_length_four() {
    let nodes = formulas(2, true, true);
    let roots: Vec<_> = (0..nodes.len()).map(NodeId).collect();
    let plan = MonitorPlan::new(nodes.clone(), &roots).unwrap();
    all_prefixes(4, |trace| {
        let bits = observe_prefix(&plan, trace);
        for (label, &root) in roots.iter().enumerate() {
            assert_eq!(
                plan.label(&bits, label),
                Some(satisfies(&nodes, root, trace, trace.len() - 1)),
                "formula {:?} at {root:?} on {trace:?}",
                nodes[root.0]
            );
        }
    });
}

#[test]
fn bitwise_idempotence_without_raw_previous() {
    let nodes = formulas(2, false, true);
    let roots: Vec<_> = (0..nodes.len()).map(NodeId).collect();
    let plan = MonitorPlan::new(nodes, &roots).unwrap();
    all_prefixes(4, |trace| {
        let bits = observe_prefix(&plan, trace);
        let same = *trace.last().unwrap();
        assert_eq!(bits, plan.advance(&bits, UserStep::Stutter, |id| atom(id, same)).unwrap());
    });
}

#[test]
fn bitwise_idempotence_including_prev_distinct() {
    let nodes = formulas(2, false, true);
    let roots: Vec<_> = (0..nodes.len()).map(NodeId).collect();
    let plan = MonitorPlan::new(nodes, &roots).unwrap();
    all_prefixes(4, |trace| {
        let bits = observe_prefix(&plan, trace);
        let same = *trace.last().unwrap();
        assert_eq!(bits, plan.advance(&bits, UserStep::Stutter, |id| atom(id, same)).unwrap());
    });
}

#[test]
fn prev_distinct_samples_the_last_index_of_the_previous_run() {
    let nodes = vec![Node::Atom(0), Node::Previously(NodeId(0)), Node::PrevDistinct(NodeId(1))];
    let plan = MonitorPlan::new(nodes, &[NodeId(2)]).unwrap();
    // States 1 and 3 have the same valuation but form distinct runs. At the
    // end of [1, 1], previously(atom 0) is true; at its start it was false.
    let first = observe_prefix(&plan, &[1]);
    let last = observe_prefix(&plan, &[1, 1]);
    assert_eq!(plan.label(&first, 0), plan.label(&last, 0));
    assert_ne!(first, last, "hidden latches matter even when every root agrees");
    for (trace, expected) in [(&[1, 3][..], false), (&[1, 1, 3, 3][..], true)] {
        assert_eq!(plan.label(&observe_prefix(&plan, trace), 0), Some(expected));
    }
}

#[test]
fn raw_previous_changes_latches_on_stutter_even_under_other_operators() {
    let nodes = vec![
        Node::Atom(0),
        Node::Previously(NodeId(0)),
        Node::WeakPreviously(NodeId(0)),
        Node::Once(NodeId(1)),
        Node::Historically(NodeId(2)),
        Node::Since(NodeId(0), NodeId(1)),
    ];
    let plan = MonitorPlan::new(nodes, &[NodeId(3), NodeId(4), NodeId(5)]).unwrap();
    let one = observe_prefix(&plan, &[1]);
    let repeated_one = observe_prefix(&plan, &[1, 1]);
    for root in [0, 2] {
        assert_eq!(plan.label(&one, root), Some(false));
        assert_eq!(plan.label(&repeated_one, root), Some(true));
    }
    assert_eq!(plan.label(&observe_prefix(&plan, &[0]), 1), Some(true));
    assert_eq!(plan.label(&observe_prefix(&plan, &[0, 0]), 1), Some(false));
}

#[test]
fn visits_include_history_only_when_it_can_matter() {
    let plan = MonitorPlan::new(vec![Node::Atom(0), Node::Once(NodeId(0))], &[NodeId(1)]).unwrap();
    let mut seen = HashSet::new();
    for trace in [&[0][..], &[1, 0], &[1, 0, 0]] {
        let bits = observe_prefix(&plan, trace);
        assert_eq!(seen.insert((0, bits)), trace.len() <= 2);
    }
    assert_eq!(seen.len(), 2);
}

#[test]
fn a_single_word_stays_inline_through_the_last_bit() {
    for count in [64, 65] {
        let nodes = (0..count).map(Node::Atom).collect();
        let roots: Vec<_> = (0..count).map(NodeId).collect();
        let plan = MonitorPlan::new(nodes, &roots).unwrap();
        let bits = plan.initialize(|&i| Ok::<_, Infallible>(i == count - 1)).unwrap();
        assert_eq!(matches!(bits, MonitorBits::Single(_)), count == 64);
        assert_eq!(plan.label(&bits, count - 1), Some(true));
        assert_eq!(plan.label(&bits, count - 2), Some(false));
    }
}

#[test]
fn packed_state_crosses_multiple_word_boundaries() {
    let mut nodes = vec![Node::Atom(0)];
    // First 129 latched nodes each look one index further into the past.
    nodes.extend((0..129).map(|i| Node::Previously(NodeId(i))));
    let roots: Vec<_> = (1..nodes.len()).map(NodeId).collect();
    let plan = MonitorPlan::new(nodes, &roots).unwrap();
    let mut bits = plan.initialize(|id| atom(id, 1)).unwrap();
    for i in 0..=129 {
        for label in 0..129 {
            assert_eq!(plan.label(&bits, label), Some(i == label + 1), "at {i}, label {label}");
        }
        let edge = if i == 0 { UserStep::Change } else { UserStep::Stutter };
        bits = plan.advance(&bits, edge, |id| atom(id, 0)).unwrap();
    }
    assert_eq!(plan.label(&bits, 129), None);
}

#[test]
fn rejects_bad_dependencies_and_propagates_leaf_failures() {
    assert_eq!(
        MonitorPlan::<usize>::new(vec![], &[NodeId(0)]).err(),
        Some(PlanError::InvalidRoot(NodeId(0)))
    );
    for operand in [NodeId(0), NodeId(1), NodeId(9)] {
        let nodes = vec![Node::Not(operand), Node::Atom(0)];
        assert_eq!(
            MonitorPlan::new(nodes, &[NodeId(0)]).err(),
            Some(PlanError::InvalidOperand { node: NodeId(0), operand })
        );
    }
    let plan =
        MonitorPlan::new(vec![Node::Atom(0), Node::Previously(NodeId(0))], &[NodeId(1)]).unwrap();
    assert_eq!(plan.initialize(|_| Err("unavailable")), Err("unavailable"));
    let bits = plan.initialize(|_| Ok::<_, Infallible>(true)).unwrap();
    assert_eq!(plan.advance(&bits, UserStep::Stutter, |_| Err("unavailable")), Err("unavailable"));
}

#[test]
#[should_panic]
fn label_rejects_mismatched_monitor_bits() {
    let small = MonitorPlan::new(vec![Node::Atom(0)], &[NodeId(0)]).unwrap();
    let mut nodes = vec![Node::Atom(0)];
    nodes.extend((0..65).map(|i| Node::Previously(NodeId(i))));
    let large = MonitorPlan::new(nodes, &[NodeId(65)]).unwrap();
    // `large_bits` has 2 words while `small` expects 1 word. Slot 0 is in
    // bounds of `large_bits`, so only the width assertion rejects this call.
    let large_bits = large.initialize(|_| Ok::<_, Infallible>(true)).unwrap();
    let _ = small.label(&large_bits, 0);
}
