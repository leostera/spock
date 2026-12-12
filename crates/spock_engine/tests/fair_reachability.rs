//! Compare an independent finite-walk oracle with source lowered and run on both CPUs.
//! State 3 is outside the plant: a fairness action can be enabled without Next taking it.
mod common;

use spock_engine::{Backend, Ending, Options, Outcome, Value, WitnessKind, check_on};
use std::collections::VecDeque;

const N: usize = 3;
const INF: usize = 99;
fn edge(s: usize, t: usize) -> u16 {
    1 << (4 * s + t)
}

#[derive(Debug)]
struct Case {
    next: u16,
    weak: u16,
    strong: u16,
    initial: u8,
    goal: u8,
    bound: Option<usize>,
}

impl Case {
    /// Enumerate closed walks from the anchor, remembering all states visited and
    /// obligations taken. Repeating a closed walk is fair exactly when it satisfies
    /// both clauses on that loop. There is no SCC decomposition or pruning here.
    fn fair_loop(&self, anchor: usize) -> bool {
        let enabled = |action: u16, s| (0..=N).any(|t| t != s && action & edge(s, t) != 0);
        let mut queue = VecDeque::from([(anchor, 1u8 << anchor, 0u8)]);
        let mut seen = [[[false; 4]; 1 << N]; N];
        while let Some((s, visited, taken)) = queue.pop_front() {
            for (t, histories) in seen.iter_mut().enumerate() {
                let step = edge(s, t);
                // TLA allows a stutter everywhere, but it never discharges an obligation.
                if s != t && self.next & step == 0 {
                    continue;
                }
                let visits = visited | (1 << t);
                let mut takes = taken;
                if s != t && self.weak & step != 0 {
                    takes |= 1;
                }
                if s != t && self.strong & step != 0 {
                    takes |= 2;
                }
                let on_loop = |v: &usize| visits & (1 << v) != 0;
                if t == anchor
                    && (takes & 1 != 0 || (0..N).filter(on_loop).any(|v| !enabled(self.weak, v)))
                    && (takes & 2 != 0 || (0..N).filter(on_loop).all(|v| !enabled(self.strong, v)))
                {
                    return true;
                }
                if !std::mem::replace(&mut histories[visits as usize][takes as usize], true) {
                    queue.push_back((t, visits, takes));
                }
            }
        }
        false
    }

    fn distances(&self) -> [[usize; N]; N] {
        let mut d = std::array::from_fn(|s| {
            std::array::from_fn(|t| {
                if s == t {
                    0
                } else if self.next & edge(s, t) != 0 {
                    1
                } else {
                    INF
                }
            })
        });
        for via in 0..N {
            for s in 0..N {
                for t in 0..N {
                    d[s][t] = d[s][t].min(d[s][via] + d[via][t]);
                }
            }
        }
        d
    }

    fn source(&self) -> String {
        fn set(mask: u16) -> String {
            let members: Vec<_> =
                (0..16).filter(|i| mask & (1 << i) != 0).map(|i| i.to_string()).collect();
            format!("{{{}}}", members.join(", "))
        }
        let query = "possibly_fair(fn(s: State) { s.x in GOAL })";
        let query =
            self.bound.map_or_else(|| query.to_owned(), |k| format!("within({k}) {{ {query} }}"));
        format!(
            r#"
            const NEXT: Set<Int>; const WEAK: Set<Int>; const STRONG: Set<Int>;
            const INITIAL: Set<Int>; const GOAL: Set<Int>;
            struct State {{ x: Int }}
            impl State {{
                action init() -> State {{ any x in INITIAL {{ State {{ x: x }} }} }}
                action go(self, t: Int) -> State {{ State {{ x: t }} }}
                action take(self, moves: Set<Int>) -> State {{
                    any t in 0..=3 {{ require (4 * self.x + t) in moves; self.go(t) }}
                }}
                action next(self) -> State {{ self.take(NEXT) }}
                fn query() -> Temporal {{ {query} }}
            }}
            model m {{
                init = State::init; next = State::next; deadlock = false;
                const NEXT = {}; const WEAK = {}; const STRONG = {}; const INITIAL = {}; const GOAL = {};
                fairness = [weakly_fair(fn(s: State) {{ s.take(WEAK) }}), strongly_fair(fn(s: State) {{ s.take(STRONG) }})];
                properties = [State::query];
            }}"#,
            set(self.next),
            set(self.weak),
            set(self.strong),
            set(self.initial.into()),
            set(self.goal.into())
        )
    }

    fn compare(&self) {
        let d = self.distances();
        let loops = (0..N).map(|s| self.fair_loop(s)).collect::<Vec<_>>();
        let targets: Vec<_> = (0..N)
            .filter(|&t| self.goal & (1 << t) != 0 && (0..N).any(|a| d[t][a] < INF && loops[a]))
            .collect();
        let distance = |s: usize| targets.iter().map(|&t| d[s][t]).min().unwrap_or(INF);
        let roots: Vec<_> = (0..N).filter(|s| self.initial & (1 << s) != 0).collect();
        let good = |s| distance(s) < INF && self.bound.is_none_or(|k| distance(s) <= k);
        let pass = roots.iter().all(|&s| good(s));
        let p = common::load(&self.source(), "m");
        assert_eq!(p.validate(), Ok(()));
        let x = |state: &spock_engine::State| match state.fields[..] {
            [Value::Int(n)] => n as usize,
            _ => panic!("not a graph state"),
        };
        for (backend, workers) in [(Backend::MachineCode, 3), (Backend::Vm, 1)] {
            let r = check_on(
                &p,
                &Options { workers, progress: false, max_distinct: Some(4), ..Options::default() },
                backend,
            );
            assert!(r.unchecked.is_empty(), "{self:?} {r:?}");
            if !pass {
                let Outcome::TemporalViolated { name, trace, ending: Ending::Branch } = r.outcome
                else {
                    panic!("{self:?} {r:?}")
                };
                assert_eq!(name, "State::query");
                assert!(trace.len() == 1 && roots.contains(&x(&trace[0])) && !good(x(&trace[0])));
                assert!(r.witnesses.is_empty());
                continue;
            }
            assert_eq!(r.outcome, Outcome::Ok, "{self:?}");
            let Some(best) = roots.iter().copied().map(distance).min() else {
                assert!(r.witnesses.is_empty());
                continue;
            };
            let [w] = &r.witnesses[..] else { panic!("expected one witness: {r:?}") };
            assert_eq!((&*w.name, w.kind), ("State::query", WitnessKind::FairReachability));
            assert_eq!(w.trace.len(), best + 1, "{self:?}");
            assert!(w.trace[0].action.is_none() && roots.contains(&x(&w.trace[0])));
            assert!(targets.contains(&x(w.trace.last().unwrap())));
            for pair in w.trace.windows(2) {
                let (s, t) = (x(&pair[0]), x(&pair[1]));
                assert!(s != t && self.next & edge(s, t) != 0);
                assert_eq!(p.actions[pair[1].action.unwrap().index()].name, "State::go");
                assert_eq!(pair[1].args, [Value::Int(t as i64)]);
            }
        }
    }
}

#[test]
fn fair_witnesses_match_forward_lassos_on_every_three_state_next_relation() {
    let changes: Vec<_> =
        (0..N).flat_map(|s| (0..N).filter(move |&t| s != t).map(move |t| edge(s, t))).collect();
    let mut rng = 17u32;
    let mut sample = || {
        rng = rng.wrapping_mul(1664525).wrapping_add(1013904223);
        (rng >> 16) as u16
    };
    for mask in 0..64 {
        let next = changes
            .iter()
            .enumerate()
            .filter(|(i, _)| mask & (1 << i) != 0)
            .fold(0, |a, (_, e)| a | e);
        for bound in [None, Some((mask % 3) as usize)] {
            Case {
                next,
                weak: sample() & 0xfff,
                strong: sample() & 0xfff,
                initial: (sample() % 7 + 1) as u8,
                goal: (sample() % 8) as u8,
                bound,
            }
            .compare();
        }
    }
}

#[test]
fn distinguish_weak_strong_and_stutter_without_implicit_fairness_to_next() {
    let cycle = edge(0, 1) | edge(1, 0);
    let unavailable = edge(1, 3);
    // WF(Next) forces changes. Adding an occasionally enabled action outside Next:
    // weak fairness permits the loop, strong fairness forbids it.
    Case { next: cycle, weak: unavailable, strong: cycle, initial: 1, goal: 2, bound: None }
        .compare();
    Case { next: cycle, weak: cycle, strong: unavailable, initial: 1, goal: 2, bound: None }
        .compare();
    // Strong fairness may prune 1 and find an infinite stutter at 0; the prefix
    // from 1 to that subcomponent is allowed. No implicit WF(Next).
    Case { next: cycle, weak: 0, strong: unavailable, initial: 2, goal: 2, bound: Some(0) }
        .compare();
    // Two weakly connected regions: do not use a fair suffix inaccessible from the target.
    Case {
        next: edge(0, 1) | edge(0, 2),
        weak: edge(1, 3),
        strong: 0,
        initial: 1,
        goal: 2,
        bound: None,
    }
    .compare();
    Case { next: cycle, weak: cycle, strong: unavailable, initial: 0, goal: 0, bound: None }
        .compare();
    // Both obligations are always enabled. A fair loop must visit both petals, not
    // merely repeat one simple cycle or settle at a state with an implicit stutter.
    let petals = cycle | edge(0, 2) | edge(2, 0);
    let outside = edge(0, 3) | edge(1, 3) | edge(2, 3);
    Case {
        next: petals,
        weak: outside | edge(0, 1),
        strong: outside | edge(0, 2),
        initial: 5,
        goal: 4,
        bound: Some(1),
    }
    .compare();
}
