//! A model's assumptions, TLA+'s `ASSUME`: functions of the constants, checked in order
//! before the initial states.

mod common;

use common::{check_both, load};
use spock_engine::Outcome;
use spock_ir::{FnId, Program};

const SPEC: &str = r#"
const N: Int;

struct State {
    x: Int,
}

impl State {
    action init() -> State {
        State { x: 0 }
    }

    action stuck() -> State {
        require false;
        State { x: 0 }
    }

    action next(self) -> State {
        require self.x < N;
        State { x: self.x + 1 }
    }

    fn reaches_n() -> Temporal {
        eventually(fn(s: State) { s.x == N })
    }
}

fn positive() -> Bool {
    N > 0
}

fn even() -> Bool {
    N % 2 == 0
}

fn halves() -> Bool {
    N / (N - 2) >= 0
}

model three {
    const N = 3;
    init = State::init;
    next = State::next;
    fairness = [weakly_fair(State::next)];
    properties = [State::reaches_n];
    deadlock = false;
}

model two {
    const N = 2;
    init = State::init;
    next = State::next;
}

model none {
    const N = 3;
    init = State::stuck;
    next = State::next;
}
"#;

/// The model `model` assuming the functions `names`, in this order.
fn assuming(model: &str, names: &[&str]) -> Program {
    let mut program = load(SPEC, model);
    let id = |name: &&str| {
        let at = program.fns.iter().position(|f| f.name == *name);
        FnId(at.unwrap_or_else(|| panic!("no function {name}")) as u32)
    };
    program.model.assumptions = names.iter().map(id).collect();
    program
}

#[test]
fn true_assumptions_change_nothing() {
    let without = check_both(&assuming("three", &[]));
    let with = check_both(&assuming("three", &["positive", "halves"]));
    assert_eq!(with.outcome, Outcome::Ok);
    assert_eq!((with.distinct, with.generated, with.depth), (4, 4, 4));
    assert_eq!((without.distinct, without.generated, without.depth), (4, 4, 4));
    assert!(with.unchecked.is_empty());
}

#[test]
fn a_false_assumption_stops_the_check_before_the_initial_states() {
    // The first false one in order, though a later one fails too.
    let report = check_both(&assuming("three", &["positive", "even", "halves"]));
    assert_eq!(report.outcome, Outcome::AssumptionViolated { name: "even".into() });
    assert_eq!((report.distinct, report.generated, report.depth), (0, 0, 0));
    assert_eq!(report.outcome.exit_code(), 10);
    assert!(report.outcome.trace().is_empty());
    // It stops before liveness, as any problem does.
    assert_eq!(report.unchecked, ["State::reaches_n"]);
}

#[test]
fn an_assumption_that_fails_is_an_error_where_it_fails() {
    let report = check_both(&assuming("two", &["positive", "even", "halves"]));
    let Outcome::Error { message, span: Some(span), trace } = &report.outcome else {
        panic!("expected an error with a span, got {:?}", report.outcome);
    };
    assert_eq!(message, "evaluating halves: division by zero");
    assert_eq!(&SPEC[span.lo as usize..span.hi as usize], "N / (N - 2)");
    assert!(trace.is_empty());
    assert_eq!((report.distinct, report.generated, report.depth), (0, 0, 0));
}

#[test]
fn a_model_without_initial_states_checks_only_its_assumptions() {
    let holds = check_both(&assuming("none", &["positive"]));
    assert_eq!(holds.outcome, Outcome::Ok);
    assert_eq!((holds.distinct, holds.generated, holds.depth), (0, 0, 0));
    let fails = check_both(&assuming("none", &["even"]));
    assert_eq!(fails.outcome, Outcome::AssumptionViolated { name: "even".into() });
}
