//! Symmetry (RFD0007): a state and its renamings count once, as TLC's `SYMMETRY` counts
//! them. Each model's counts are worked out by hand: its full state graph, and the classes
//! of states that a renaming of the permuted atoms takes to each other (the orbits).

mod common;

use spock_engine::{Outcome, Report, Value};
use spock_ir::Program;

use common::{check_both, load};

/// `body` with the model `m`, whose settings are `model`.
fn spec(body: &str, model: &str) -> Program {
    load(&format!("{body}\nmodel m {{ {model} }}"), "m")
}

fn counts(report: &Report) -> (u64, u32) {
    assert_eq!(report.outcome, Outcome::Ok, "{:?}", report.outcome);
    (report.distinct, report.depth)
}

/// Three processes, each idle, waiting or critical, with at most one critical: a map field
/// with a slot per process, so a renaming moves slots.
const MUTEX: &str = "type Proc;
    type Pc = | Idle | Waiting | Critical
    struct State { pc: Map<Proc, Pc> }
    impl State {
        action init() -> State { State { pc: { p -> Idle for p: Proc } } }
        action wait(self, p: Proc) -> State {
            require self.pc[p] == Idle;
            Self { ..self, pc: self.pc.update(p, Waiting) }
        }
        action enter(self, p: Proc) -> State {
            require self.pc[p] == Waiting && all q: Proc { self.pc[q] != Critical };
            Self { ..self, pc: self.pc.update(p, Critical) }
        }
        action leave(self, p: Proc) -> State {
            require self.pc[p] == Critical;
            Self { ..self, pc: self.pc.update(p, Idle) }
        }
        action next(self) -> State {
            any p: Proc { any { self.wait(p), self.enter(p), self.leave(p) } }
        }
        fn nobody_critical(self) -> Bool { all p: Proc { self.pc[p] != Critical } }
    }";

#[test]
fn renamed_states_count_once_in_a_map_with_a_slot_per_key() {
    // 3^3 = 27 assignments, less the 7 with two or more critical: 20 states. Up to renaming,
    // a state is how many processes are idle, waiting and critical: 4 with none critical
    // and 3 with one, 7 classes. The last reached is one critical and two waiting, at the
    // fifth level.
    let model = "type Proc = {a, b, c}; init = State::init; next = State::next;";
    assert_eq!(counts(&check_both(&spec(MUTEX, model))), (20, 5));
    let symmetric = format!("{model} symmetry = [Proc];");
    assert_eq!(counts(&check_both(&spec(MUTEX, &symmetric))), (7, 5));
}

#[test]
fn a_violation_under_symmetry_has_a_real_shortest_trace() {
    let model = "type Proc = {a, b, c}; init = State::init; next = State::next;
        invariants = [State::nobody_critical]; symmetry = [Proc];";
    let program = spec(MUTEX, model);
    let report = check_both(&program);
    let Outcome::InvariantViolated { name, trace } = &report.outcome else {
        panic!("not a violation: {:?}", report.outcome)
    };
    assert_eq!(name, "State::nobody_critical");
    // The first state found of each class is kept, so a waits, then a enters: a behavior.
    let steps: Vec<(String, Vec<Value>)> = trace
        .iter()
        .skip(1)
        .map(|s| {
            let action = s.action.expect("a step").index();
            (program.actions[action].name.clone(), s.args.clone())
        })
        .collect();
    let a = |name: &str| (name.to_owned(), vec![Value::Atom(spock_ir::TypeId(0), 0)]);
    assert_eq!(steps, [a("State::wait"), a("State::enter")]);
    // Idle, a's class waiting (1), then critical, before which level 2 found a's class.
    assert_eq!((report.distinct, report.depth), (3, 3));
}

#[test]
fn renamed_sets_and_constructors_are_sorted_again() {
    // waiting is a set, and holder a constructor with an atom inside. With no holder, any
    // subset of three waits: 8 states; with a holder, the other two may wait: 3 * 4 = 12.
    // Up to renaming: 4 sizes of waiting without a holder, 3 with one.
    let body = "type Proc;
        struct State { waiting: Set<Proc>, holder: Option<Proc> }
        impl State {
            action init() -> State { State { waiting: {}, holder: None } }
            action request(self, p: Proc) -> State {
                require !(p in self.waiting) && self.holder != Some(p);
                Self { ..self, waiting: self.waiting | {p} }
            }
            action grant(self, p: Proc) -> State {
                require self.holder == None && p in self.waiting;
                State { waiting: self.waiting - {p}, holder: Some(p) }
            }
            action release(self) -> State {
                require self.holder != None;
                Self { ..self, holder: None }
            }
            action next(self) -> State {
                any { any p: Proc { any { self.request(p), self.grant(p) } }, self.release() }
            }
        }";
    let model = "type Proc = {a, b, c}; init = State::init; next = State::next;";
    assert_eq!(counts(&check_both(&spec(body, model))), (20, 5));
    let symmetric = format!("{model} symmetry = [Proc];");
    assert_eq!(counts(&check_both(&spec(body, &symmetric))), (7, 5));
}

#[test]
fn two_types_are_permuted_together() {
    // Each of three processes votes once, for one of two values: 3^3 = 27 states. Up to
    // renaming both, a state is a multiset of three of none, x and y (10), with x and y
    // swappable: (10 + 2) / 2 = 6, the 2 being the multisets with as many x as y.
    let body = "type Proc;
        type Val;
        struct State { vote: Map<Proc, Option<Val>> }
        impl State {
            action init() -> State { State { vote: { p -> None for p: Proc } } }
            action cast(self, p: Proc, v: Val) -> State {
                require self.vote[p] == None;
                Self { ..self, vote: self.vote.update(p, Some(v)) }
            }
            action next(self) -> State { any p: Proc { any v: Val { self.cast(p, v) } } }
        }";
    let model = "type Proc = {a, b, c}; type Val = {x, y}; init = State::init;
        next = State::next; deadlock = false;";
    assert_eq!(counts(&check_both(&spec(body, model))), (27, 4));
    let one = format!("{model} symmetry = [Proc];");
    // Renaming processes only: a multiset of three of none, x and y: 10.
    assert_eq!(counts(&check_both(&spec(body, &one))), (10, 4));
    let both = format!("{model} symmetry = [Proc, Val];");
    assert_eq!(counts(&check_both(&spec(body, &both))), (6, 4));
}

#[test]
fn keys_that_are_tuples_of_atoms_move_together() {
    // Directed graphs without loops on three nodes: 2^6 = 64. Up to renaming the nodes,
    // there are 16 (OEIS A000273). Each step adds an edge, so the levels are 0 to 6 edges.
    let body = "type Node;
        struct State { edge: Map<(Node, Node), Bool> }
        impl State {
            action init() -> State { State { edge: { e -> false for e: (Node, Node) } } }
            action add(self, from: Node, to: Node) -> State {
                require from != to && !self.edge[(from, to)];
                Self { ..self, edge: self.edge.update((from, to), true) }
            }
            action next(self) -> State { any f: Node { any t: Node { self.add(f, t) } } }
        }";
    let model = "type Node = {a, b, c}; init = State::init; next = State::next;
        deadlock = false;";
    assert_eq!(counts(&check_both(&spec(body, model))), (64, 7));
    let symmetric = format!("{model} symmetry = [Node];");
    assert_eq!(counts(&check_both(&spec(body, &symmetric))), (16, 7));
}

#[test]
fn sequences_keep_their_order_when_renamed() {
    // Logs of up to two processes: 1 + 3 + 9 = 13. Up to renaming: the empty log, one
    // process, and two that are the same or not: 4.
    let body = "type Proc;
        struct State { log: Seq<Proc> }
        impl State {
            action init() -> State { State { log: [] } }
            action append(self, p: Proc) -> State {
                require self.log.len() < 2;
                Self { ..self, log: self.log.push(p) }
            }
            action next(self) -> State { any p: Proc { self.append(p) } }
        }";
    let model = "type Proc = {a, b, c}; init = State::init; next = State::next;
        deadlock = false;";
    assert_eq!(counts(&check_both(&spec(body, model))), (13, 3));
    let symmetric = format!("{model} symmetry = [Proc];");
    assert_eq!(counts(&check_both(&spec(body, &symmetric))), (4, 3));
}

#[test]
fn a_constant_that_a_renaming_changes_is_an_error() {
    // choose takes the first atom, so LEADER is a: renaming a to b changes it.
    let body = format!(
        "const LEADER: Proc = choose p: Proc {{ true }};
        {MUTEX}"
    );
    let model = "type Proc = {a, b, c}; init = State::init; next = State::next;
        symmetry = [Proc];";
    let report = check_both(&spec(&body, model));
    let Outcome::Error { message, span, .. } = &report.outcome else {
        panic!("not an error: {:?}", report.outcome)
    };
    assert_eq!(
        message,
        "symmetry over Proc, but the constant LEADER isn't the same when its atoms are renamed"
    );
    assert!(span.is_some());
    // The set of every process is the same under any renaming.
    let all = format!(
        "const EVERYONE: Set<Proc> = {{ p for p: Proc }};
        {MUTEX}"
    );
    assert_eq!(counts(&check_both(&spec(&all, model))), (7, 5));
}

#[test]
fn liveness_under_symmetry_is_an_error() {
    let body = format!(
        "{}
        fn someone_enters() -> Temporal {{ eventually(fn(s: State) {{ !s.nobody_critical() }}) }}
    }}",
        MUTEX.trim_end().strip_suffix('}').expect("the impl's brace")
    );
    let model = "type Proc = {a, b, c}; init = State::init; next = State::next;
        properties = [State::someone_enters]; symmetry = [Proc];";
    let report = check_both(&spec(&body, model));
    let Outcome::Error { message, .. } = &report.outcome else {
        panic!("not an error: {:?}", report.outcome)
    };
    assert!(message.contains("liveness under symmetry"), "{message}");
}

#[test]
fn a_false_assumption_comes_before_what_the_symmetry_refuses() {
    // LEADER is a, which renaming changes, and not every process is the leader. TLC checks
    // the assumptions and never the constants' symmetry, so it reports the assumption.
    let body = format!(
        "const LEADER: Proc = choose p: Proc {{ true }};
        fn everyone_leads() -> Bool {{ all p: Proc {{ p == LEADER }} }}
        fn someone_leads() -> Bool {{ exists p: Proc {{ p == LEADER }} }}
        {}
        fn someone_enters() -> Temporal {{ eventually(fn(s: State) {{ !s.nobody_critical() }}) }}
    }}",
        MUTEX.trim_end().strip_suffix('}').expect("the impl's brace")
    );
    let model = "type Proc = {a, b, c}; init = State::init; next = State::next;
        symmetry = [Proc];";
    let violated = Outcome::AssumptionViolated { name: "everyone_leads".into() };
    let false_one = format!("{model} assumptions = [someone_leads, everyone_leads];");
    assert_eq!(check_both(&spec(&body, &false_one)).outcome, violated);
    // Under liveness too, which the engine refuses under a symmetry.
    let live = format!("{false_one} properties = [State::someone_enters];");
    assert_eq!(check_both(&spec(&body, &live)).outcome, violated);
    // When the assumptions hold, the constant is still an error.
    let true_one = format!("{model} assumptions = [someone_leads];");
    let report = check_both(&spec(&body, &true_one));
    let Outcome::Error { message, .. } = &report.outcome else {
        panic!("not an error: {:?}", report.outcome)
    };
    assert!(message.contains("the constant LEADER isn't the same"), "{message}");
}

#[test]
fn a_group_too_large_to_try_is_an_error() {
    // 10! renamings.
    let model = "type Proc = {a, b, c, d, e, f, g, h, i, j}; init = State::init;
        next = State::next; symmetry = [Proc];";
    let report = check_both(&spec(MUTEX, model));
    let Outcome::Error { message, .. } = &report.outcome else {
        panic!("not an error: {:?}", report.outcome)
    };
    assert!(message.contains("more than 362880 renamings"), "{message}");
}

/// A model that isn't symmetric, so which state of a class is explored decides what is
/// found. A thousand states lead to one class, whose state from the first of them, `n` 0,
/// is owned by the first process, and whose others are owned by the second. Only the first
/// process's state goes on, to `done`.
const CHOICE: &str = "type Proc;
    struct State { n: Int, owner: Option<Proc>, phase: Int }
    impl State {
        fn first() -> Proc { choose p: Proc { true } }
        fn second() -> Proc { choose p: Proc { p != State::first() } }
        fn owner_of(n: Int) -> Option<Proc> {
            if n == 0 { Some(State::first()) } else { Some(State::second()) }
        }
        action init() -> State { State { n: 0, owner: None, phase: 0 } }
        action spread(self) -> State {
            require self.phase == 0;
            let n = one_of(0..1000);
            State { n: n, owner: None, phase: 1 }
        }
        action meet(self) -> State {
            require self.phase == 1;
            State { n: 0, owner: State::owner_of(self.n), phase: 2 }
        }
        action finish(self) -> State {
            require self.phase == 2 && self.owner == Some(State::first());
            Self { ..self, phase: 3 }
        }
        action next(self) -> State { any { self.spread(), self.meet(), self.finish() } }
        // Each of these holds of one of the class's two states and not the other.
        fn not_second(self) -> Bool { self.owner != Some(State::second()) }
        fn not_first(self) -> Bool { self.owner != Some(State::first()) }
        // The initial states of the second model: the same meeting, from the start.
        action meet_at_once() -> State {
            let n = one_of(0..1000);
            State { n: 0, owner: State::owner_of(n), phase: 2 }
        }
        // The meeting from the start, then a thousand states of their own.
        action meet_then_spread() -> State {
            let n = one_of(0..2000);
            if n < 1000 {
                State { n: 0, owner: State::owner_of(n), phase: 2 }
            } else {
                State { n: n, owner: None, phase: 1 }
            }
        }
        // A property about the first state only, which the meeting fails.
        fn starts_before_the_meeting() -> Temporal { fn(s: State) { s.phase < 2 } }
    }";

/// Checks `program` with 1 to 12 workers, a few times each, so that workers race to find
/// the same class: every report must be the one-worker report.
fn check_racing(program: &Program) -> Report {
    use spock_engine::{Options, check};
    let options = |workers| Options {
        workers,
        progress: false,
        max_distinct: Some(100_000),
        ..Options::default()
    };
    let one = check(program, &options(1));
    let summary = |r: &Report| (r.distinct, r.generated, r.depth, r.outcome.clone());
    for workers in [2, 4, 8, 12] {
        for _ in 0..3 {
            assert_eq!(summary(&one), summary(&check(program, &options(workers))), "{workers}");
        }
    }
    one
}

#[test]
fn the_state_explored_for_a_class_is_the_first_found() {
    // As TLC explores the first state it finds: 1 + 1000 + 1 class at the meeting + done.
    // Exploring a state owned by the second process would miss done: 1002, depth 3.
    let model = "type Proc = {a, b}; init = State::init; next = State::next;
        deadlock = false; symmetry = [Proc];";
    assert_eq!(counts(&check_racing(&spec(CHOICE, model))), (1003, 4));
    // Without symmetry, both states of the meeting count: 1 + 1000 + 2 + 1.
    let plain = "type Proc = {a, b}; init = State::init; next = State::next; deadlock = false;";
    assert_eq!(counts(&check_both(&spec(CHOICE, plain))), (1004, 4));
}

#[test]
fn the_initial_state_kept_for_a_class_is_the_first_found() {
    // init's thousand states are one class, and workers split init among them: the first,
    // owned by the first process, goes on to done.
    let model = "type Proc = {a, b}; init = State::meet_at_once; next = State::next;
        deadlock = false; symmetry = [Proc];";
    assert_eq!(counts(&check_racing(&spec(CHOICE, model))), (2, 2));
}

#[test]
fn a_violation_by_an_initial_state_not_kept_doesnt_stop_the_others() {
    // The meeting's first state holds not_second, so the check goes on: the meeting, done,
    // and the thousand other initial states, each of which meets in the same class.
    let model = "type Proc = {a, b}; init = State::meet_then_spread; next = State::next;
        deadlock = false; symmetry = [Proc]; invariants = [State::not_second];";
    assert_eq!(counts(&check_racing(&spec(CHOICE, model))), (1002, 2));
}

#[test]
fn a_state_kept_after_the_first_level_is_checked_as_a_successor() {
    // A property's part about the first state is checked on initial states only, so the
    // meeting, kept in level 3, doesn't fail it.
    let model = "type Proc = {a, b}; init = State::init; next = State::next;
        deadlock = false; symmetry = [Proc]; properties = [State::starts_before_the_meeting];";
    assert_eq!(counts(&check_racing(&spec(CHOICE, model))), (1003, 4));
}

#[test]
fn an_invariant_is_checked_on_the_state_kept() {
    // The meeting's first state is the first process's, which not_second holds of: no
    // violation, whichever state a worker stored first.
    let holds = "type Proc = {a, b}; init = State::init; next = State::next;
        deadlock = false; symmetry = [Proc]; invariants = [State::not_second];";
    assert_eq!(counts(&check_racing(&spec(CHOICE, holds))), (1003, 4));
    // not_first fails at the meeting's first state: a violation at level 3, after the
    // thousand states of level 2 and the meeting.
    let fails = "type Proc = {a, b}; init = State::init; next = State::next;
        deadlock = false; symmetry = [Proc]; invariants = [State::not_first];";
    let report = check_racing(&spec(CHOICE, fails));
    let Outcome::InvariantViolated { name, trace } = &report.outcome else {
        panic!("not a violation: {:?}", report.outcome)
    };
    assert_eq!(name, "State::not_first");
    assert_eq!(trace.len(), 3);
    assert_eq!(trace[1].fields[0], Value::Int(0), "the first of the thousand, n = 0");
    assert_eq!((report.distinct, report.depth), (1002, 3));
}

#[test]
fn a_renaming_of_a_seen_state_that_the_constraints_exclude_is_checked() {
    // The token goes to either process. Handing it to the second gives a renaming of the
    // initial state, which the constraint excludes and the invariant fails: an excluded
    // successor is checked, as TLC checks it, though a renaming of it was seen.
    let token = "type Proc;
        struct State { holder: Proc }
        impl State {
            fn first() -> Proc { choose p: Proc { true } }
            action init() -> State { State { holder: State::first() } }
            action next(self) -> State {
                let p = one_of({ q for q: Proc });
                State { holder: p }
            }
            fn held_by_first(self) -> Bool { self.holder == State::first() }
        }";
    let model = "type Proc = {a, b}; init = State::init; next = State::next; deadlock = false;
        symmetry = [Proc]; constraints = [State::held_by_first];
        invariants = [State::held_by_first];";
    let report = check_both(&spec(token, model));
    let Outcome::InvariantViolated { name, trace } = &report.outcome else {
        panic!("not a violation: {:?}", report.outcome)
    };
    assert_eq!((name.as_str(), trace.len()), ("State::held_by_first", 2));
}
