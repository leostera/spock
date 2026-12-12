//! The safety parts of temporal properties are checked as TLC checks a `PROPERTY` (RFD0004,
//! Temporal properties): split at `&&` and `all`, a part about the first state is checked on
//! the initial states, `always` of a state formula is an invariant, `always` of a step formula
//! is a step property, and anything else is liveness, checked after (RFD0006). Each part must
//! give the report the invariant or step property it stands for gives, under the property's
//! name. The counts are by hand: `x` counts up from its initial values to 4.

mod common;

use spock_engine::{Ending, Outcome, Report, Value};

use common::{check_both, load};

/// A counter from `init` (a set) up to 4, with `next` extended by `step`, checking `model`.
fn spec(init: &str, step: &str, model: &str) -> Report {
    let source = format!(
        "struct State {{ x: Int }}
        impl State {{
            action init() -> State {{ let x = one_of({init}); State {{ x }} }}
            action inc(self) -> State {{
                require self.x < 4;
                Self {{ ..self, x: self.x + 1 }}
            }}
            action next(self) -> State {{ any {{ self.inc(), {step} }} }}
            fn zero(self) -> Bool {{ self.x == 0 }}
            fn small(self) -> Bool {{ self.x < 3 }}
            fn up(self, next: State) -> Bool {{ next.x == self.x + 1 }}
            fn starts_at_zero() -> Temporal {{ State::zero }}
            fn always_small() -> Temporal {{ always(State::small) }}
            fn always_up() -> Temporal {{ always(State::up) }}
            fn not_two_or_three() -> Temporal {{ all i in 2..=3 {{ always(fn(s: State) {{ s.x != i }}) }} }}
            fn at_most_two() -> Temporal {{ always(exists i in 0..=2 {{ fn(s: State) {{ s.x == i }} }}) }}
            fn small_and_done() -> Temporal {{
                always(State::small) && eventually(fn(s: State) {{ s.x == 4 }})
            }}
            fn bounded_and_done() -> Temporal {{
                always(fn(s: State) {{ s.x < 9 }}) && eventually(fn(s: State) {{ s.x == 4 }})
            }}
            fn zero_then_small() -> Temporal {{ State::zero ==> always(State::small) }}
            fn divides() -> Temporal {{ fn(s: State) {{ 10 / (s.x - 1) != 0 }} }}
        }}
        model m {{ init = State::init; next = State::next; deadlock = false; {model} }}"
    );
    check_both(&load(&source, "m"))
}

/// What a report says, without the violated check's name: the name is the property's.
fn answer(report: &Report) -> (u64, u64, u32, Vec<Vec<Value>>) {
    let trace = report.outcome.trace().iter().map(|s| s.fields.clone()).collect();
    (report.distinct, report.generated, report.depth, trace)
}

fn xs(report: &Report) -> Vec<i64> {
    let x = |fields: &[Value]| match fields {
        [Value::Int(x)] => *x,
        fields => panic!("not a counter: {fields:?}"),
    };
    report.outcome.trace().iter().map(|s| x(&s.fields)).collect()
}

fn name(report: &Report) -> &str {
    match &report.outcome {
        Outcome::InvariantViolated { name, .. }
        | Outcome::PropertyViolated { name, .. }
        | Outcome::TemporalViolated { name, .. } => name,
        outcome => panic!("not a violation: {outcome:?}"),
    }
}

#[test]
fn a_part_about_the_first_state_is_checked_on_the_initial_states() {
    let property = spec("{0, 1}", "self", "properties = [State::starts_at_zero];");
    assert!(matches!(property.outcome, Outcome::TemporalViolated { .. }), "{property:?}");
    assert_eq!(name(&property), "State::starts_at_zero");
    assert_eq!(property.outcome.exit_code(), 13);
    assert_eq!(xs(&property), [1]);
    // As an invariant failing on the same initial state: both initial states found.
    let invariant = spec("{0, 1}", "self", "invariants = [State::zero];");
    assert!(matches!(invariant.outcome, Outcome::InvariantViolated { .. }));
    assert_eq!(answer(&property), answer(&invariant));
    assert_eq!(answer(&property), (2, 2, 1, vec![vec![Value::Int(1)]]));
    assert!(property.unchecked.is_empty());
}

#[test]
fn a_part_about_the_first_state_isnt_checked_on_later_states() {
    let report = spec("{0}", "self", "properties = [State::starts_at_zero];");
    assert_eq!(report.outcome, Outcome::Ok);
    assert_eq!((report.distinct, report.depth), (5, 5));
    assert!(report.unchecked.is_empty());
}

#[test]
fn always_of_a_state_formula_is_an_invariant() {
    let property = spec("{0}", "self", "properties = [State::always_small];");
    assert!(matches!(property.outcome, Outcome::InvariantViolated { .. }), "{property:?}");
    assert_eq!(name(&property), "State::always_small");
    let invariant = spec("{0}", "self", "invariants = [State::small];");
    assert_eq!(answer(&property), answer(&invariant));
    assert_eq!(xs(&property), [0, 1, 2, 3]);
    assert_eq!((property.distinct, property.depth), (4, 4));
    // It holds on initial states too.
    assert_eq!(xs(&spec("{3}", "self", "properties = [State::always_small];")), [3]);
}

#[test]
fn always_of_a_step_formula_is_a_step_property_of_the_steps_that_change_the_state() {
    let jump = "{ require self.x == 2; Self { ..self, x: 4 } }";
    let property = spec("{0}", jump, "properties = [State::always_up];");
    assert!(matches!(property.outcome, Outcome::PropertyViolated { .. }), "{property:?}");
    assert_eq!(name(&property), "State::always_up");
    let step = spec("{0}", jump, "step_properties = [State::up];");
    assert_eq!(answer(&property), answer(&step));
    assert_eq!(xs(&property), [0, 1, 2, 4]);
    // A step that leaves the state as it is satisfies it: `[][up]_state`.
    let stutter = spec("{0}", "self", "properties = [State::always_up];");
    assert_eq!(stutter.outcome, Outcome::Ok);
    assert_eq!((stutter.distinct, stutter.depth), (5, 5));
}

#[test]
fn all_splits_a_property_into_a_part_for_each_element() {
    let report = spec("{0}", "self", "properties = [State::not_two_or_three];");
    assert!(matches!(report.outcome, Outcome::InvariantViolated { .. }), "{report:?}");
    assert_eq!(name(&report), "State::not_two_or_three");
    assert_eq!(xs(&report), [0, 1, 2]);
    let report = spec("{0}", "self", "properties = [State::at_most_two];");
    assert_eq!(xs(&report), [0, 1, 2, 3]);
}

#[test]
fn a_property_violated_in_its_safety_part_leaves_its_liveness_unchecked() {
    let violated = spec("{0}", "self", "properties = [State::small_and_done];");
    assert!(matches!(violated.outcome, Outcome::InvariantViolated { .. }), "{violated:?}");
    assert_eq!(xs(&violated), [0, 1, 2, 3]);
    assert_eq!(violated.unchecked, ["State::small_and_done"]);
    // Its liveness is checked when the safety parts hold: without fairness, the counter may
    // stop at 0, and so never reach 4.
    let stops = spec("{0}", "self", "properties = [State::bounded_and_done];");
    assert!(matches!(stops.outcome, Outcome::TemporalViolated { ending: Ending::Stutters, .. }));
    assert_eq!(xs(&stops), [0]);
    assert!(stops.unchecked.is_empty());
    let fair = "fairness = [weakly_fair(State::inc)]; properties = [State::bounded_and_done];";
    let held = spec("{0}", "self", fair);
    assert_eq!(held.outcome, Outcome::Ok);
    assert!(held.unchecked.is_empty());
}

#[test]
fn an_implication_is_checked_as_liveness() {
    // TLC checks `zero ==> always(small)` with its liveness checker, as a formula of the whole
    // behavior, and so does spock: the counter from 0 reaches 3, which isn't small.
    let report = spec("{0}", "self", "properties = [State::zero_then_small];");
    assert!(matches!(report.outcome, Outcome::TemporalViolated { ending: Ending::Stutters, .. }));
    assert_eq!(xs(&report), [0, 1, 2, 3]);
    assert!(report.unchecked.is_empty());
    let report = spec("{1}", "self", "properties = [State::zero_then_small];");
    assert_eq!(report.outcome, Outcome::Ok);
}

#[test]
fn an_initial_state_the_constraints_exclude_is_still_checked() {
    let model = "constraints = [State::zero];";
    let property =
        spec("{0, 1}", "self", &format!("{model} properties = [State::starts_at_zero];"));
    assert!(matches!(property.outcome, Outcome::TemporalViolated { .. }), "{property:?}");
    let invariant = spec("{0, 1}", "self", &format!("{model} invariants = [State::zero];"));
    assert_eq!(answer(&property), answer(&invariant));
    assert_eq!(answer(&property), (1, 2, 1, vec![vec![Value::Int(1)]]));
}

#[test]
fn a_part_that_fails_to_evaluate_is_an_error_naming_the_property() {
    let report = spec("{0, 1}", "self", "properties = [State::divides];");
    match &report.outcome {
        Outcome::Error { message, .. } => {
            assert!(message.contains("State::divides"), "{message}");
            assert!(message.contains("division by zero"), "{message}");
        }
        outcome => panic!("not an error: {outcome:?}"),
    }
}

#[test]
fn an_initial_state_is_checked_for_invariants_first() {
    // TLC's order: the invariants, then the implied inits.
    let model = "invariants = [State::small]; properties = [State::starts_at_zero];";
    let report = spec("{3}", "self", model);
    assert_eq!(name(&report), "State::small");
    assert!(matches!(report.outcome, Outcome::InvariantViolated { .. }), "{report:?}");
}

/// Where `always(..)` of `formula` first fails as `x` counts 0, 1, 2, 3, 4.
fn first_failure(formula: &str) -> Vec<i64> {
    let source = format!(
        "struct State {{ x: Int }}
        impl State {{
            action init() -> State {{ State {{ x: 0 }} }}
            action next(self) -> State {{
                require self.x < 4;
                Self {{ ..self, x: self.x + 1 }}
            }}
            fn is_one(self) -> Bool {{ self.x == 1 }}
            fn is_two(self) -> Bool {{ self.x == 2 }}
            fn is_three(self) -> Bool {{ self.x == 3 }}
            fn below_two(self) -> Bool {{ self.x < 2 }}
            fn small(self) -> Bool {{ self.x < 3 }}
            fn odd(self) -> Bool {{ self.x % 2 == 1 }}
            fn p() -> Temporal {{ {formula} }}
        }}
        model m {{ init = State::init; next = State::next; deadlock = false; properties = [State::p]; }}"
    );
    xs(&check_both(&load(&source, "m")))
}

#[test]
fn a_formula_means_what_its_operators_mean() {
    let cases = [
        ("always(!State::is_two)", vec![0, 1, 2]),
        ("always(State::below_two || State::is_three)", vec![0, 1, 2]),
        ("always(State::small && !State::is_one)", vec![0, 1]),
        ("always(State::odd ==> State::is_one)", vec![0, 1, 2, 3]),
        ("always(all i in 3..=4 { fn(s: State) { s.x != i } })", vec![0, 1, 2, 3]),
        ("always(exists i in 0..=1 { fn(s: State) { s.x == i } })", vec![0, 1, 2]),
        // A binder's domain may name an earlier binder.
        (
            "all n in 3..=3 { always(exists j in 0..n { fn(s: State) { s.x == j } }) }",
            vec![0, 1, 2, 3],
        ),
    ];
    for (formula, expected) in cases {
        assert_eq!(first_failure(formula), expected, "{formula}");
    }
}
