//! Initial states are found on every worker (RFD0004): init's choices are split into units,
//! each run by one worker, and the states keep the order one worker alone finds them in. The
//! answers here, counts included, must not depend on the number of workers (every check runs
//! with 1 and 4), and they are those of a brute-force enumeration: `a` outer, `b` inner,
//! keeping `(a + b) % 7 != 0`.

mod common;

use spock_engine::{Outcome, Report, Value};

use common::{check_capped, load};

/// `init` picks `a` in `0..a_count`, then `b` in `0..b_count`, as nested choices.
fn spec(a_count: u32, b_count: u32, extra: &str, model: &str) -> Report {
    let source = format!(
        "struct State {{ a: Int, b: Int }}
        impl State {{
            action init() -> State {{
                let a = one_of(0..{a_count});
                let b = one_of(0..{b_count});
                require (a + b) % 7 != 0;
                {extra}
                State {{ a, b }}
            }}
            action next(self) -> State {{ self }}
            fn small(self) -> Bool {{ !(self.a == 2 && self.b > 50) }}
            fn early(self) -> Bool {{ !(self.a == 250 && self.b == 1) }}
        }}
        model m {{ init = State::init; next = State::next; {model} }}"
    );
    check_capped(&load(&source, "m"), 1_000_000)
}

fn first_state(report: &Report) -> &[Value] {
    match &report.outcome {
        Outcome::InvariantViolated { trace, .. } => &trace[0].fields,
        outcome => panic!("not a violation: {outcome:?}"),
    }
}

#[test]
fn a_small_outer_choice_is_split_through_its_inner_one() {
    // 3 values of a are too few units, so the units are b's 300 iterations.
    let report = spec(3, 100, "", "");
    assert_eq!((report.distinct, report.depth, &report.outcome), (257, 1, &Outcome::Ok));
    assert_eq!(report.generated, 2 * 257, "each state, then its stuttering step");
}

#[test]
fn the_first_initial_violation_is_the_first_in_order() {
    let report = spec(3, 100, "", "invariants = [State::small];");
    assert_eq!(first_state(&report), [Value::Int(2), Value::Int(51)]);
    assert_eq!((report.distinct, report.generated, report.depth), (216, 216, 1));
}

#[test]
fn a_large_outer_choice_is_split_itself() {
    let report = spec(300, 3, "", "");
    assert_eq!((report.distinct, report.depth, &report.outcome), (772, 1, &Outcome::Ok));
    let report = spec(300, 3, "", "invariants = [State::early];");
    assert_eq!(first_state(&report), [Value::Int(250), Value::Int(1)]);
    // (250, 1) is the second state of its unit, a = 250: the count includes (250, 0).
    assert_eq!((report.distinct, report.generated, report.depth), (646, 646, 1));
}

#[test]
fn an_error_in_init_stops_at_its_place_in_the_order() {
    let report = spec(3, 100, "let q = if a == 1 && b == 60 { 1 / 0 } else { 0 };", "");
    let Outcome::Error { message, span: Some(_), trace } = &report.outcome else {
        panic!("not an error with a location: {:?}", report.outcome)
    };
    assert!(message.contains("division by zero"), "{message}");
    assert!(trace.is_empty());
    // The states before (1, 60), and nothing after it.
    assert_eq!((report.distinct, report.depth), (137, 1));
}

#[test]
fn states_emitted_outside_any_choice_are_found_once_each() {
    let source = "struct State { a: Int }
        impl State {
            action init() -> State {
                any { State { a: 1 }, any { State { a: 2 }, State { a: 1 } }, State { a: 3 } }
            }
            action next(self) -> State { self }
            fn not_three(self) -> Bool { self.a != 3 }
        }
        model every { init = State::init; next = State::next; }
        model three { init = State::init; next = State::next; invariants = [State::not_three]; }";
    let report = check_capped(&load(source, "every"), 1_000);
    assert_eq!((report.distinct, report.generated, report.depth), (3, 4 + 3, 1));
    let report = check_capped(&load(source, "three"), 1_000);
    // 1, 2, 1 again, then 3: three distinct states, four generated.
    assert_eq!((report.distinct, report.generated), (3, 4));
}

#[test]
fn an_interrupted_initial_choice_exhausts_the_generated_state_budget() {
    let source = "struct State { x: Int }
        impl State {
            action init() -> State {
                let x = one_of(0..10);
                State { x }
            }
            action next(self) -> State { require false; self }
            fn small(self) -> Bool { self.x < 9 }
        }
        model m {
            init = State::init;
            next = State::next;
            invariants = [State::small];
            deadlock = false;
        }";
    let program = load(source, "m");
    for backend in [spock_engine::Backend::Vm, spock_engine::Backend::MachineCode] {
        for workers in [1, 4] {
            let mut options = spock_engine::Options { workers, ..spock_engine::Options::exact() };
            let full = spock_engine::check_on(&program, &options, backend);
            assert!(matches!(full.outcome, Outcome::InvariantViolated { .. }));
            options.max_generated = Some(2);
            let report = spock_engine::check_on(&program, &options, backend);
            assert!(
                matches!(&report.outcome, Outcome::Error { message, .. } if message.contains("generated states")),
                "{report:?}"
            );
            assert_eq!(report.distinct, report.generated);
            assert!(report.generated > 2);
            if workers == 1 {
                assert_eq!(report.generated, 3);
            }
        }
    }
}

#[test]
fn excluded_initial_states_also_spend_the_generation_budget() {
    let program = load(
        "struct State { x: Int }
        impl State {
            action init() -> State { let x = one_of(0..10); State { x } }
            action next(self) -> State { self }
            fn never(self) -> Bool { false }
        }
        model m {
            init = State::init;
            next = State::next;
            constraints = [State::never];
        }",
        "m",
    );
    let options = spock_engine::Options {
        workers: 1,
        max_generated: Some(2),
        ..spock_engine::Options::exact()
    };
    let report = spock_engine::check(&program, &options);
    assert!(
        matches!(&report.outcome, Outcome::Error { message, .. } if message.contains("generated states")),
        "{report:?}"
    );
    assert_eq!((report.distinct, report.generated), (0, 3));
}
