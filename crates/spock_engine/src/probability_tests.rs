use super::*;
use Choice::{Disabled, Enabled};

#[test]
fn rejects_invalid_enabled_choices() {
    assert_eq!(
        Mdp::new(&[vec![Disabled, Enabled(vec![])]]).err(),
        Some(InvalidMdp::EmptySupport { state: 0, choice: 1 })
    );
    assert_eq!(
        Mdp::new(&[vec![Enabled(vec![0, 1])]]).err(),
        Some(InvalidMdp::UnknownOutcome { state: 0, choice: 0, outcome: 1 })
    );
}

#[test]
fn disabled_choices_do_not_create_stuttering_or_failures() {
    let mdp = Mdp::new(&[vec![Disabled, Enabled(vec![1]), Disabled], vec![Disabled]]).unwrap();
    let hit = mdp.reachability(|s| s == 1);
    assert_eq!(hit.positively_exists, [true, true]);
    assert_eq!(hit.positively_all, [true, true]);
    assert_eq!(hit.almost_surely, [true, true]);
    let miss = mdp.reachability(|s| s == 0);
    assert_eq!(miss.positively_exists, [true, false]);
    assert_eq!(miss.positively_all, [true, false]);
    assert_eq!(miss.almost_surely, [true, false]);
}

#[test]
fn streamed_rows_keep_forward_references_distinct_from_deadlocks() {
    let mut mdp = Mdp::empty(4);
    mdp.add_row(0, &[Enabled(vec![1, 2])]).unwrap();
    mdp.add_row(1, &[]).unwrap();
    mdp.add_row(2, &[Enabled(vec![2, 3])]).unwrap();
    mdp.add_row(3, &[Disabled]).unwrap();
    let hit = mdp.reachability(|s| s == 3);
    assert_eq!(hit.positively_exists, [true, false, true, true]);
    assert_eq!(hit.positively_all, [true, false, true, true]);
    assert_eq!(hit.almost_surely, [false, false, true, true]);
}

#[test]
fn random_retry_differs_from_demonic_stutter() {
    let random = Mdp::new(&[vec![Enabled(vec![0, 1])], vec![]]).unwrap();
    let demonic = Mdp::new(&[vec![Enabled(vec![0]), Enabled(vec![1])], vec![]]).unwrap();
    let target = |s| s == 1;
    assert_eq!(random.reachability(target).almost_surely, [true, true]);
    assert_eq!(demonic.reachability(target).positively_exists, [true, true]);
    assert_eq!(demonic.reachability(target).positively_all, [false, true]);
    assert_eq!(demonic.reachability(target).almost_surely, [false, true]);
}

#[test]
fn all_positive_is_not_almost_sure_and_traps_after_target_do_not_count() {
    let mdp = Mdp::new(&[
        vec![Enabled(vec![1, 2])], // One positive outcome reaches a deadlock.
        vec![Enabled(vec![2])],    // Hitting the target now counts despite its next step.
        vec![],
        vec![Enabled(vec![1])],
    ])
    .unwrap();
    let hit = mdp.reachability(|s| s == 1);
    assert_eq!(hit.positively_exists, [true, true, false, true]);
    assert_eq!(hit.positively_all, [true, true, false, true]);
    assert_eq!(hit.almost_surely, [false, true, false, true]);
    assert_eq!(mdp.reach_before(|s| s == 1, |s| s == 2), [true, false, true, false]);
    assert_eq!(mdp.reach_before(|s| s == 1, |s| s != 0), [true, true, true, true]);
}

#[test]
fn a_choice_is_counted_only_once_but_identical_choices_are_both_counted() {
    let mdp = Mdp::new(&[
        vec![Enabled(vec![1, 1]), Enabled(vec![0])],
        vec![],
        vec![Enabled(vec![1, 1]), Enabled(vec![1, 1])],
    ])
    .unwrap();
    let hit = mdp.reachability(|s| s == 1);
    assert_eq!(hit.positively_all, [false, true, true]);
    assert_eq!(hit.almost_surely, [false, true, true]);
}

// Independent small-instance oracle: enumerate deterministic memoryless policies
// and solve their induced Markov chains by a transitive-closure matrix. An
// absorbing target has been visited; no behavior after the hit is relevant.
// In a finite chain a target is hit almost surely iff every reachable state can
// still reach it (otherwise a target-free recurrent class is reachable).
fn policies(rows: &[Vec<Choice>]) -> Vec<Vec<&[usize]>> {
    let mut policies = vec![vec![]];
    for row in rows {
        let mut options: Vec<&[_]> = row
            .iter()
            .filter_map(|choice| match choice {
                Disabled => None,
                Enabled(outcomes) => Some(outcomes.as_slice()),
            })
            .collect();
        if options.is_empty() {
            options.push(&[]); // Absorbing deadlock in the induced chain.
        }
        policies = policies
            .iter()
            .flat_map(|prefix| {
                options.iter().map(move |&outcomes| {
                    let mut policy = prefix.clone();
                    policy.push(outcomes);
                    policy
                })
            })
            .collect();
    }
    policies
}

fn contains(mask: usize, s: usize) -> bool {
    mask & (1 << s) != 0
}

fn closure(policy: &[&[usize]], absorbing: usize) -> Vec<Vec<bool>> {
    let n = policy.len();
    let mut path = vec![vec![false; n]; n];
    for (s, outcomes) in policy.iter().enumerate() {
        path[s][s] = true;
        if !contains(absorbing, s) {
            for &t in *outcomes {
                path[s][t] = true;
            }
        }
    }
    for k in 0..n {
        for s in 0..n {
            for t in 0..n {
                path[s][t] |= path[s][k] && path[k][t];
            }
        }
    }
    path
}

fn can_hit(paths: &[bool], target: usize) -> bool {
    paths.iter().enumerate().any(|(t, &seen)| seen && contains(target, t))
}

fn oracle(policies: &[Vec<&[usize]>], target: usize) -> Reachability {
    let n = policies[0].len();
    let mut result = Reachability {
        positively_exists: vec![false; n],
        positively_all: vec![true; n],
        almost_surely: vec![true; n],
    };
    for policy in policies {
        let path = closure(policy, target);
        let positive: Vec<_> = path.iter().map(|paths| can_hit(paths, target)).collect();
        for (s, paths) in path.iter().enumerate() {
            result.positively_exists[s] |= positive[s];
            result.positively_all[s] &= positive[s];
            result.almost_surely[s] &=
                paths.iter().zip(&positive).all(|(&seen, &hit)| !seen || hit);
        }
    }
    result
}

fn row(n: usize, mask: usize) -> Vec<Choice> {
    (1..1 << n)
        .filter(|&support| contains(mask, support - 1))
        .map(|support| Enabled((0..n).filter(|&s| contains(support, s)).collect()))
        .collect()
}

fn compare(rows: &[Vec<Choice>], check_avoid: bool) {
    let mdp = Mdp::new(rows).unwrap();
    let policies = policies(rows);
    for target in 0..1 << rows.len() {
        assert_eq!(
            mdp.reachability(|s| contains(target, s)),
            oracle(&policies, target),
            "rows={rows:?}, target={target:#b}"
        );
        if check_avoid {
            for avoid in 0..1 << rows.len() {
                let mut expected = vec![false; rows.len()];
                for policy in &policies {
                    let path = closure(policy, target | avoid);
                    for (s, paths) in path.iter().enumerate() {
                        expected[s] |= can_hit(paths, target);
                    }
                }
                assert_eq!(
                    mdp.reach_before(|s| contains(avoid, s), |s| contains(target, s)),
                    expected,
                    "rows={rows:?}, target={target:#b}, avoid={avoid:#b}"
                );
            }
        }
    }
}

#[test]
fn agrees_with_policy_oracle_on_small_mdps() {
    compare(&[], true);
    for a in 0..8 {
        for b in 0..8 {
            compare(&[row(2, a), row(2, b)], true);
        }
    }
    // Every three-state chain with optional deadlocks, plus up to two choices
    // at one state. Exhaustively varying targets covers all role permutations.
    let chain_rows = [0, 1, 2, 4, 8, 16, 32, 64];
    for a in (0u32..128).filter(|mask| mask.count_ones() <= 2) {
        for b in chain_rows {
            for c in chain_rows {
                compare(&[row(3, a as usize), row(3, b), row(3, c)], false);
            }
        }
    }
}
