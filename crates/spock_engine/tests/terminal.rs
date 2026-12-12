//! `terminal = State::is_done;` (RFD0001): a state without successors where the predicate
//! holds is not a deadlock, and stutters forever under liveness.

mod common;

use common::{check_both, load};
use spock_engine::{Ending, Outcome, Value};

#[test]
fn a_terminal_state_is_not_a_deadlock_and_other_stuck_states_still_are() {
    let source = r#"
        const STUCK: Bool;
        struct State { x: Int, stuck: Bool }
        impl State {
            action init() -> State { State { x: 0, stuck: false } }
            action step(self) -> State {
                require !self.stuck && self.x < 2;
                Self { ..self, x: self.x + 1 }
            }
            action wedge(self) -> State {
                require STUCK && !self.stuck && self.x == 1;
                Self { ..self, stuck: true }
            }
            action next(self) -> State { any { self.step(), self.wedge() } }
            fn is_done(self) -> Bool { self.x == 2 }
        }
        model clean {
            const STUCK = false;
            init = State::init;
            next = State::next;
            terminal = State::is_done;
        }
        model buggy {
            ..clean;
            const STUCK = true;
        }
    "#;
    // x = 0 -> 1 -> 2, and x = 2 satisfies `is_done`, so no deadlock.
    let ok = check_both(&load(source, "clean"));
    assert_eq!(ok.outcome, Outcome::Ok);
    assert_eq!((ok.distinct, ok.depth), (3, 3));

    // With STUCK = true, (x = 1, stuck = true) has no successors and `is_done` is false.
    let dead = check_both(&load(source, "buggy"));
    let Outcome::Deadlock { trace } = dead.outcome else {
        panic!("expected Deadlock, got {:?}", dead.outcome);
    };
    assert_eq!(trace.len(), 3);
    assert_eq!(trace.last().unwrap().fields, vec![Value::Int(1), Value::Bool(true)]);
}

#[test]
fn an_initial_terminal_state_does_not_deadlock() {
    let source = r#"
        struct State { done: Bool }
        impl State {
            action init() -> State { State { done: true } }
            action next(self) -> State {
                require !self.done;
                State { done: true }
            }
            fn is_done(self) -> Bool { self.done }
        }
        model m {
            init = State::init;
            next = State::next;
            terminal = State::is_done;
        }
    "#;
    let r = check_both(&load(source, "m"));
    assert_eq!(r.outcome, Outcome::Ok);
    assert_eq!((r.distinct, r.depth), (1, 1));
}

#[test]
fn a_terminal_state_stutters_under_liveness_without_a_done_action() {
    let source = r#"
const GOAL: Int;

struct State {
    x: Int,
}

impl State {
    action init() -> State {
        State { x: 0 }
    }

    action inc(self) -> State {
        require self.x < 2;
        State { x: self.x + 1 }
    }

    action next(self) -> State {
        self.inc()
    }

    fn is_done(self) -> Bool {
        self.x == 2
    }

    fn reaches_goal() -> Temporal {
        eventually(fn(s: State) { s.x == GOAL })
    }
}

model reaches_two {
    const GOAL = 2;
    init = State::init;
    next = State::next;
    terminal = State::is_done;
    properties = [State::reaches_goal];
    fairness = [weakly_fair(fn(s: State) { s.inc() })];
}

model never_three {
    ..reaches_two;
    const GOAL = 3;
}
"#;
    // Without any manual `action done(self) -> State { require ...; self }`, the terminal
    // state x = 2 stutters forever and `eventually(x == 2)` holds under weak fairness.
    let ok = check_both(&load(source, "reaches_two"));
    assert_eq!(ok.outcome, Outcome::Ok);
    assert_eq!(ok.distinct, 3);

    // Reaching x = 2 and stuttering forever violates `eventually(x == 3)`.
    let bad = check_both(&load(source, "never_three"));
    let Outcome::TemporalViolated { name, trace, ending } = bad.outcome else {
        panic!("expected TemporalViolated, got {:?}", bad.outcome);
    };
    assert_eq!(name, "State::reaches_goal");
    assert_eq!(ending, Ending::Stutters);
    assert_eq!(trace.last().unwrap().fields, vec![Value::Int(2)]);
}

#[test]
fn terminal_works_under_symmetry() {
    let source = r#"
        type Worker;
        const WEDGE: Bool;
        struct State { done: Set<Worker>, wedged: Bool }
        impl State {
            action init() -> State { State { done: {}, wedged: false } }
            action finish(self, w: Worker) -> State {
                require !self.wedged && !(w in self.done);
                Self { ..self, done: self.done | {w} }
            }
            action stall(self) -> State {
                require WEDGE && !self.wedged && self.done.len() == 1;
                Self { ..self, wedged: true }
            }
            action next(self) -> State {
                any {
                    any w: Worker { self.finish(w) },
                    self.stall(),
                }
            }
            fn all_done(self) -> Bool {
                all w: Worker { w in self.done }
            }
        }
        model clean {
            type Worker = {w1, w2, w3};
            const WEDGE = false;
            init = State::init;
            next = State::next;
            symmetry = [Worker];
            terminal = State::all_done;
        }
        model buggy {
            ..clean;
            const WEDGE = true;
        }
    "#;
    // Under symmetry over 3 workers, the 4 orbits are sizes 0, 1, 2, 3.
    let ok = check_both(&load(source, "clean"));
    assert_eq!(ok.outcome, Outcome::Ok);
    assert_eq!((ok.distinct, ok.depth), (4, 4));

    let dead = check_both(&load(source, "buggy"));
    let Outcome::Deadlock { trace } = dead.outcome else {
        panic!("expected Deadlock, got {:?}", dead.outcome);
    };
    assert_eq!(trace.len(), 3);
    assert_eq!(trace.last().unwrap().fields[1], Value::Bool(true));
}

#[test]
fn terminal_does_not_prune_successors_and_errors_report_the_state() {
    // A state where `terminal` is true but `next` still has a successor keeps exploring.
    let explores = r#"
        struct State { x: Int }
        impl State {
            action init() -> State { State { x: 0 } }
            action step(self) -> State {
                require self.x < 2;
                State { x: self.x + 1 }
            }
            action next(self) -> State { self.step() }
            fn ready(self) -> Bool { self.x >= 1 }
        }
        model m {
            init = State::init;
            next = State::next;
            terminal = State::ready;
        }
    "#;
    let r = check_both(&load(explores, "m"));
    assert_eq!(r.outcome, Outcome::Ok);
    assert_eq!((r.distinct, r.depth), (3, 3));

    // A runtime error inside `terminal` is reported at the deadlocked state with its name.
    let err_spec = r#"
        struct State { xs: Seq<Int> }
        impl State {
            action init() -> State { State { xs: [] } }
            action next(self) -> State {
                require self.xs.len() > 0;
                self
            }
            fn bad_terminal(self) -> Bool { self.xs[0] == 1 }
        }
        model m {
            init = State::init;
            next = State::next;
            terminal = State::bad_terminal;
        }
    "#;
    let r = check_both(&load(err_spec, "m"));
    let Outcome::Error { message, trace, .. } = r.outcome else {
        panic!("expected Error, got {:?}", r.outcome);
    };
    assert!(message.contains("State::bad_terminal"), "{message}");
    assert_eq!(trace.len(), 1);
}
