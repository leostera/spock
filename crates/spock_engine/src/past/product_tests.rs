use spock_ir::{ActionId, Fairness, FnId, Span, TypeId};

use super::*;
use crate::past::{Node, NodeId};

fn model() -> Model {
    Model {
        name: "past".into(),
        init: ActionId(0),
        next: ActionId(1),
        hidden: vec![],
        assumptions: vec![],
        invariants: vec![],
        inductive: vec![],
        step_properties: vec![],
        constraints: vec![],
        step_constraints: vec![],
        properties: vec![],
        fairness: vec![],
        symmetry: vec![],
        view: None,
        deadlock: false,
        terminal: None,
        span: Span { file: 0, lo: 10, hi: 20 },
    }
}

#[test]
fn diamond_keeps_distinct_histories_at_the_join() {
    let graph = Graph::new(5, &[(0, 1), (0, 2), (1, 3), (2, 3), (3, 4)]);
    // At state 4, require having visited 1, but the first path to 3 goes
    // through 1. Deduplication by base ID suppresses the violating path.
    let nodes = vec![
        Node::Atom(1),
        Node::Once(NodeId(0)),
        Node::Atom(4),
        Node::Implies(NodeId(2), NodeId(1)),
    ];
    let plan = MonitorPlan::new(nodes, &[NodeId(3)]).unwrap();
    let failure = check(&model(), &graph, &[0], &plan, None, |s, a| Ok(s == *a)).unwrap();
    assert_eq!(failure, Some(Failure { root: 0, states: vec![0, 2, 3, 4] }));
}

#[test]
fn nearest_failure_wins_across_initial_states_and_roots() {
    let graph = Graph::new(5, &[(0, 2), (2, 4), (1, 3)]);
    let nodes = vec![Node::Atom(4), Node::Not(NodeId(0)), Node::Atom(3), Node::Not(NodeId(2))];
    let plan = MonitorPlan::new(nodes, &[NodeId(1), NodeId(3)]).unwrap();
    let failure = check(&model(), &graph, &[0, 1], &plan, None, |s, a| Ok(s == *a)).unwrap();
    assert_eq!(failure, Some(Failure { root: 1, states: vec![1, 3] }));
}

#[test]
fn implicit_stutter_can_fail_at_a_dead_end() {
    let graph = Graph::new(1, &[]);
    let nodes = vec![Node::Atom(()), Node::Previously(NodeId(0)), Node::Not(NodeId(1))];
    let plan = MonitorPlan::new(nodes, &[NodeId(2)]).unwrap();
    let failure = check(&model(), &graph, &[0], &plan, Some(1), |_, _| Ok(true)).unwrap();
    assert_eq!(failure, Some(Failure { root: 0, states: vec![0, 0] }));
    assert_eq!(check(&model(), &graph, &[0], &plan, Some(1), |_, _| Ok(false)).unwrap(), None);
}

#[test]
fn stutter_changes_a_hidden_previous_before_the_run_ends() {
    let graph = Graph::new(2, &[(0, 1)]);
    let nodes = vec![
        Node::Atom(()),
        Node::Previously(NodeId(0)),
        Node::PrevDistinct(NodeId(1)),
        Node::Not(NodeId(2)),
    ];
    let plan = MonitorPlan::new(nodes, &[NodeId(3)]).unwrap();
    let failure = check(&model(), &graph, &[0], &plan, None, |_, _| Ok(true)).unwrap();
    assert_eq!(failure, Some(Failure { root: 0, states: vec![0, 0, 1] }));
}

#[test]
fn refuses_product_over_limit_without_proving_safety() {
    let graph = Graph::new(2, &[(0, 1)]);
    let plan = MonitorPlan::new(vec![Node::Atom(())], &[NodeId(0)]).unwrap();
    let error = check(&model(), &graph, &[0], &plan, Some(1), |_, _| Ok(true)).unwrap_err();
    assert!(error.message.contains("exceed 1 distinct states"));
    assert_eq!(check(&model(), &graph, &[0], &plan, Some(2), |_, _| Ok(true)).unwrap(), None);
}

#[test]
fn different_user_states_with_identical_atoms_are_not_stutters() {
    let graph = Graph::new(2, &[(0, 1)]);
    let nodes = vec![Node::Atom(()), Node::PrevDistinct(NodeId(0)), Node::Not(NodeId(1))];
    let plan = MonitorPlan::new(nodes, &[NodeId(2)]).unwrap();
    let failure = check(&model(), &graph, &[0], &plan, None, |_, _| Ok(true)).unwrap();
    assert_eq!(failure, Some(Failure { root: 0, states: vec![0, 1] }));
}

#[test]
fn all_monitor_words_are_cleared_between_sibling_edges() {
    let graph = Graph::new(3, &[(0, 1), (0, 2)]);
    // Two words of true roots on the first edge must not mask the last
    // root becoming false on the second edge.
    let nodes: Vec<_> = (0..65).map(Node::Atom).collect();
    let roots: Vec<_> = (0..65).map(NodeId).collect();
    let plan = MonitorPlan::new(nodes, &roots).unwrap();
    let result = check(&model(), &graph, &[0], &plan, None, |s, &a| Ok(s != 2 || a != 64)).unwrap();
    assert_eq!(result, Some(Failure { root: 64, states: vec![0, 2] }));
}

#[test]
fn rejects_unsupported_models_even_with_empty_initial() {
    let mut view = model();
    view.view = Some(FnId(0));
    let mut symmetry = model();
    symmetry.symmetry.push(TypeId(0));
    let mut state_constraint = model();
    state_constraint.constraints.push(FnId(0));
    let mut step_constraint = model();
    step_constraint.step_constraints.push(FnId(0));
    let mut fair = model();
    fair.fairness.push(Fairness {
        strong: false,
        locals: vec![],
        binders: vec![],
        action: ActionId(1),
        args: vec![],
        changes: None,
        span: fair.span,
    });
    let plan = MonitorPlan::new(vec![Node::Atom(())], &[NodeId(0)]).unwrap();
    let graph = Graph::new(0, &[]);
    for (model, why) in [
        (view, "merge unequal"),
        (symmetry, "merge unequal"),
        (state_constraint, "omits successors"),
        (step_constraint, "omits successors"),
        (fair, "fair extensions"),
    ] {
        let error = check(&model, &graph, &[], &plan, None, |_, _| unreachable!()).unwrap_err();
        assert!(error.message.contains(why), "{}", error.message);
        assert_eq!(error.span, Some(model.span));
    }
    assert_eq!(check(&model(), &graph, &[], &plan, None, |_, _| unreachable!()).unwrap(), None);
}

#[test]
fn propagates_leaf_error_instead_of_proving_safety() {
    let graph = Graph::new(1, &[]);
    let plan = MonitorPlan::new(vec![Node::Atom(())], &[NodeId(0)]).unwrap();
    let error =
        check(&model(), &graph, &[0], &plan, None, |_, _| Err(Error::new("bad atom"))).unwrap_err();
    assert_eq!(error.message, "bad atom");
}
