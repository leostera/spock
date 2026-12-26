use super::*;

/// Explicit forward path enumeration, independent of predecessor/rank algorithms.
/// For unbounded F/G, a simple path suffices to find a label; for AF/EG, a path
/// avoiding the goal forever either gets stuck or repeats a state within n changes.
fn paths(edges: &[(u32, u32)], trace: &mut Vec<u32>, limit: usize, visit: &mut impl FnMut(&[u32])) {
    let s = *trace.last().unwrap();
    if trace.len() > limit {
        visit(trace);
        return;
    }
    let mut dead = true;
    for &(_, t) in edges.iter().filter(|&&(from, to)| from == s && to != s) {
        dead = false;
        trace.push(t);
        paths(edges, trace, limit, visit);
        trace.pop();
    }
    if dead {
        visit(trace);
    }
}

#[test]
fn exact_on_every_three_state_graph_and_labelling() {
    const N: usize = 3;
    let pairs: Vec<_> = (0..N as u32).flat_map(|s| (0..N as u32).map(move |t| (s, t))).collect();
    for mask in 0..(1 << pairs.len()) {
        let edges: Vec<_> = pairs
            .iter()
            .enumerate()
            .filter(|(k, _)| mask & (1 << k) != 0)
            .map(|(_, &p)| p)
            .collect();
        let graph = Graph::new(N, &edges);
        let check = Check::new(&graph);
        for labels in 0..(1 << N) {
            let holds = |s| labels & (1 << s) != 0;
            let p: Vec<_> = (0..N as u32).map(holds).collect();
            for k in [Some(0), Some(1), Some(2), Some(3), Some(u32::MAX), None] {
                let bound = k.unwrap_or(N as u32).min(N as u32) as usize;
                let ef = check.unary(&BranchOp::Possibly(k), p.clone());
                let ag = check.unary(&BranchOp::Always(k), p.clone());
                let af = check.unary(&BranchOp::Inevitably(k), p.clone());
                let eg = check.unary(&BranchOp::PotentiallyAlways, p.clone());
                let ex = check.unary(&BranchOp::PossiblyNext, p.clone());
                for s in 0..N {
                    let (mut some_hit, mut every_hit, mut every_safe, mut some_safe) =
                        (false, true, true, false);
                    let mut shortest = None;
                    paths(&edges, &mut vec![s as u32], bound, &mut |path| {
                        if let Some(i) = path.iter().copied().position(holds) {
                            shortest = Some(shortest.map_or(i, |d: usize| d.min(i)));
                        }
                        some_hit |= path.iter().copied().any(holds);
                        every_hit &= path.iter().copied().any(holds);
                        every_safe &= path.iter().copied().all(holds);
                        some_safe |= path.iter().copied().all(holds);
                    });
                    assert_eq!(
                        (ef[s], ag[s], af[s]),
                        (some_hit, every_safe, every_hit),
                        "edges {edges:?}, labels {labels}, start {s}, bound {k:?}"
                    );
                    let ef_query =
                        Formula::Paths(BranchOp::Possibly(k), Box::new(Formula::State(FnId(0))));
                    let decision = check.decide(&ef_query, &[s as u32], |_, t| holds(t));
                    match (shortest, decision) {
                        (None, Decision::Fails(f)) => assert_eq!(f.states, [s as u32]),
                        (
                            Some(d),
                            Decision::Witness { kind: WitnessKind::Reachability, states },
                        ) => {
                            assert_eq!(states.len(), d + 1);
                            assert_eq!(states[0], s as u32);
                            assert!(holds(*states.last().unwrap()));
                            assert!(
                                states
                                    .windows(2)
                                    .all(|e| e[0] != e[1] && edges.contains(&(e[0], e[1])))
                            );
                        }
                        _ => panic!("wrong EF evidence for {edges:?}, {labels}, {s}, {k:?}"),
                    }
                    if k.is_none() {
                        assert_eq!(eg[s], some_safe);
                        assert_eq!(
                            ex[s],
                            edges.iter().any(|&(a, b)| a == s as u32 && a != b && holds(b))
                        );
                    }
                }
            }
        }
    }
}

#[test]
fn bounded_search_stops_at_the_last_required_layer() {
    let graph = Graph::new(4, &[(0, 1), (1, 2), (2, 3)]);
    let check = Check::new(&graph);
    let target = [false, false, false, true];
    assert_eq!(check.ranks(&target, true, Some(0)), [NEVER, NEVER, NEVER, 0]);
    assert!(check.prev.get().is_none());
    for all in [false, true] {
        assert_eq!(check.ranks(&target, all, Some(1)), [NEVER, NEVER, 1, 0]);
        assert_eq!(check.ranks(&target, all, None), [3, 2, 1, 0]);
    }
    // Truncated AF ranks must still yield a valid prefix through the deadline.
    let af = Formula::Paths(BranchOp::Inevitably(Some(2)), Box::new(Formula::State(FnId(0))));
    let Decision::Fails(f) = check.decide(&af, &[0], |_, s| target[s as usize]) else {
        panic!("the goal needs three changes")
    };
    assert_eq!(f.states, [0, 1, 2]);
    assert!(matches!(f.end, End::Diagnostic));
}
