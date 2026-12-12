//! A liveness check reads the successors of its product's nodes several times. The product
//! keeps them while they are few, and past `SPOCK_LIVE_KEPT_EDGES` of them walks them again
//! where it needs them (RFD0006, The method): whichever it does, and wherever in the search it
//! lets them go, the report is the same, to the lasso.
//!
//! The variable is the process's, so this is the binary's only test: it sets it between runs,
//! when no check is under way, and the models of a run are checked on threads that only read
//! it. `redteam/engine/live_edges_diff.py` compares the ways on every model in `specs/`, in
//! full, on a release build.

use std::sync::Mutex;

use spock_engine::{Options, Outcome, Report, check};

/// The ways: how many successors a product keeps. Kept for good (the default is far more than
/// these models have), never, or let go once there are a few, a hundred, or a few thousand:
/// with the search's walks at their first steps, or deep in it.
const WAYS: [(&str, Option<&str>); 5] = [
    ("kept", None),
    ("walked", Some("0")),
    ("let go after 7", Some("7")),
    ("let go after 100", Some("100")),
    ("let go after 3000", Some("3000")),
];

/// Models with temporal properties that a debug build checks in well under a second: some
/// hold and some don't, under weak fairness, strong fairness, and none.
const MODELS: &[(&str, &str)] = &[
    ("alternating_bit.spock", "two_data"),
    ("chang_roberts.spock", "three"),
    ("dining_philosophers.spock", "five"),
    ("ewd840.spock", "ring_of_3"),
    ("hour_clock.spock", "live"),
    ("prisoners.spock", "four"),
    ("real_time_hour_clock.spock", "mc"),
    ("replicated_log.spock", "exec_fair"),
    ("replicated_log.spock", "stuttering"),
    ("replicated_log.spock", "insufficiently_fair_a"),
    ("replicated_log.spock", "insufficiently_fair_b"),
    ("replicated_log.spock", "insufficiently_fair_c"),
    ("scheduling_allocator.spock", "three_clients"),
    ("simple_allocator.spock", "three_clients"),
    ("span_tree.spock", "five_nodes"),
    ("sync_termination_detection.spock", "seven"),
    ("tcp.spock", "two_peers"),
    ("tlcmc.spock", "graph_7"),
    // Not a file: `BEHIND`.
    ("behind", "m"),
];

/// A violation that a search can only reach through a successor it hadn't got to when it let
/// the kept ones go. From the first state, `one` starts a chain of 4,000 steps that ends
/// `done`, and `two` starts a loop that never is. The product's search goes down the chain
/// first, far past the few successors it keeps, with `two` still to come at the first state:
/// a walk that went on from the wrong place would never get to the loop, and report ok.
const BEHIND: &str = "
struct State { way: 0..=2, n: 0..=4000, done: Bool }
impl State {
    action init() -> State { State { way: 0, n: 0, done: false } }
    action one(self) -> State { require self.way == 0; Self { ..self, way: 1 } }
    action two(self) -> State { require self.way == 0; Self { ..self, way: 2 } }
    action chain(self) -> State {
        require self.way == 1 && !self.done;
        if self.n == 4000 { Self { ..self, done: true } } else { Self { ..self, n: self.n + 1 } }
    }
    action spin(self) -> State { require self.way == 2; Self { ..self, n: 1 - self.n } }
    action next(self) -> State { any { self.one(), self.two(), self.chain(), self.spin() } }
    fn finishes() -> Temporal { eventually(fn(s: State) { s.done }) }
}
model m {
    init = State::init;
    next = State::next;
    properties = [State::finishes];
    fairness = [weakly_fair(fn(s: State) { s.next() })];
    deadlock = false;
}";

/// What a report says, without the time it took.
fn answer(r: &Report) -> impl PartialEq + std::fmt::Debug + use<> {
    (r.distinct, r.generated, r.depth, r.outcome.clone(), r.unchecked.clone())
}

/// Every model's report, with the products keeping as many successors as `kept` says.
fn reports(kept: Option<&str>) -> Vec<Report> {
    // SAFETY: the binary's only test sets the variable here, between runs: every thread of
    // the run before has been joined, and no other thread exists to read the environment.
    unsafe {
        match kept {
            Some(n) => std::env::set_var("SPOCK_LIVE_KEPT_EDGES", n),
            None => std::env::remove_var("SPOCK_LIVE_KEPT_EDGES"),
        }
    }
    let dir = format!("{}/../../specs", env!("CARGO_MANIFEST_DIR"));
    let options =
        Options { workers: 1, progress: false, max_distinct: Some(100_000), ..Options::default() };
    let next = Mutex::new(0);
    let out: Mutex<Vec<Option<Report>>> = Mutex::new(MODELS.iter().map(|_| None).collect());
    let threads = std::thread::available_parallelism().map_or(4, |n| n.get()).min(8);
    std::thread::scope(|s| {
        for _ in 0..threads {
            s.spawn(|| {
                loop {
                    let k = {
                        let mut next = next.lock().expect("the next model");
                        *next += 1;
                        *next - 1
                    };
                    let Some((file, model)) = MODELS.get(k) else { return };
                    let path = format!("{dir}/{file}");
                    let source = match *file {
                        "behind" => BEHIND.to_owned(),
                        _ => std::fs::read_to_string(&path).expect("a spec"),
                    };
                    let program = spock_types::load(&path, &source, Some(model))
                        .unwrap_or_else(|d| panic!("{}", d.render(&path, &source)));
                    let report = check(&program, &options);
                    out.lock().expect("the reports")[k] = Some(report);
                }
            });
        }
    });
    out.into_inner().expect("the reports").into_iter().map(|r| r.expect("a report")).collect()
}

#[test]
fn a_liveness_check_reports_the_same_whether_its_product_keeps_its_successors_or_walks_them() {
    let kept = reports(WAYS[0].1);
    // The models are worth comparing: each was checked to the end, and some properties fail.
    for ((file, model), report) in MODELS.iter().zip(&kept) {
        assert!(report.unchecked.is_empty(), "{file} {model} stopped before liveness");
        assert!(!matches!(report.outcome, Outcome::Error { .. }), "{file} {model}: {report:?}");
    }
    let violated =
        kept.iter().filter(|r| matches!(r.outcome, Outcome::TemporalViolated { .. })).count();
    assert!(violated >= 6, "only {violated} models violate a temporal property");
    // `BEHIND`'s loop, not its chain: the first state, then the two of the loop.
    let behind = kept.last().expect("a report");
    let Outcome::TemporalViolated { trace, .. } = &behind.outcome else {
        panic!("behind: {:?}", behind.outcome);
    };
    assert_eq!((behind.distinct, trace.len()), (4005, 3));

    for (way, edges) in &WAYS[1..] {
        let other = reports(*edges);
        for (((file, model), kept), other) in MODELS.iter().zip(&kept).zip(&other) {
            assert_eq!(answer(kept), answer(other), "{file} {model}: kept, and {way}");
        }
    }
    // SAFETY: as in `reports`.
    unsafe { std::env::remove_var("SPOCK_LIVE_KEPT_EDGES") };
}
