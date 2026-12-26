//! Inject the probability IR into a deterministic source fixture so these tests
//! exercise the engine even without the source syntax/lowering for `random`.

mod common;

use spock_engine::{Backend, Ending, Options, Outcome, Report, Seed, Value, check_on, seed};
use spock_ir::{FnId, ProbabilityOp, Program, Property, Step, Temporal};

const SOURCE: &str = r#"
    const TRAP: Bool;
    const STOP: Bool;
    const LEAK: Bool;
    const EMPTY: Bool;
    const SECOND: Bool;
    const BROKEN: Bool;
    struct State { x: Int }
    impl State {
        action init() -> State {
            require !EMPTY;
            any { State { x: 0 }, State { x: if SECOND { 2 } else { 0 } } }
        }
        action next(self) -> State {
            any {
                {
                    let hi = if STOP { -1 } else { if LEAK { 2 } else { 1 } };
                    require self.x <= 1;
                    any coin in self.x..=hi {
                        State { x: if BROKEN && coin == 1 { 1 / (coin - 1) } else { coin } }
                    }
                },
                { require TRAP && self.x == 0; self },
                { require self.x == 1; State { x: 2 } }
            }
        }
        fn goal(self) -> Bool { self.x == 1 }
        fn safe(self) -> Bool { self.x != 2 }
        fn broken(self) -> Bool { 1 / self.x == 1 }
    }
    model base {
        const TRAP = false;
        const STOP = false;
        const LEAK = false;
        const EMPTY = false;
        const SECOND = false;
        const BROKEN = false;
        init = State::init;
        next = State::next;
        invariants = [State::goal, State::safe, State::broken];
        deadlock = false;
    }
    model trap { ..base; const TRAP = true; }
    model stopped { ..base; const STOP = true; }
    model leaking { ..base; const LEAK = true; }
    model empty { ..base; const EMPTY = true; const BROKEN = true; }
    model second { ..base; const SECOND = true; }
    model broken { ..base; const BROKEN = true; }
"#;

fn fixture(model: &str, queries: &[(&str, ProbabilityOp, usize)]) -> Program {
    let mut program = common::load(SOURCE, model);
    let body = &mut program.actions[program.model.next.index()].body;
    let Step::Any(arms) = body else { panic!("expected outer any") };
    let mut arm = &mut arms[0];
    while let Step::Let { then, .. } | Step::If { then, .. } = arm {
        arm = then;
    }
    let Step::OneOf { local, domain, then } = std::mem::replace(arm, Step::Stop) else {
        panic!("expected choice binder")
    };
    let Step::Yield(outcome) = *then else { panic!("expected a pure outcome") };
    *arm = Step::Random { local, domain, outcome };
    let predicates: Vec<FnId> = std::mem::take(&mut program.model.invariants);
    for &(name, op, predicate) in queries {
        program.model.properties.push(Property {
            name: name.into(),
            formula: Temporal::Probability(op, predicates[predicate]),
            locals: vec![],
            span: Default::default(),
        });
    }
    assert_eq!(program.validate(), Ok(()));
    assert_eq!(program.probability_model(), Ok(true));
    program
}

fn compare(program: &Program, limit: Option<u64>) -> Report {
    let options =
        |workers| Options { workers, progress: false, max_distinct: limit, ..Options::default() };
    let vm = check_on(program, &options(1), Backend::Vm);
    let native = check_on(program, &options(4), Backend::MachineCode);
    assert_eq!(
        (vm.distinct, vm.generated, vm.depth),
        (native.distinct, native.generated, native.depth)
    );
    assert_eq!(vm.outcome, native.outcome);
    assert_eq!(vm.unchecked, native.unchecked);
    vm
}

use ProbabilityOp::{AlmostSurely, PositivelyAll, PositivelyExists};

fn failed_initial(report: Report, property: &str, x: i64) {
    let Outcome::TemporalViolated { name, trace, ending } = report.outcome else {
        panic!("expected probability violation: {:?}", report.outcome);
    };
    assert_eq!(name, property);
    assert_eq!(ending, Ending::Probability);
    assert_eq!(trace.len(), 1);
    assert_eq!(trace[0].fields, [Value::Int(x)]);
}

#[test]
fn an_explicit_self_outcome_is_not_a_separate_demonic_choice() {
    let report = compare(&fixture("base", &[("retry", AlmostSurely, 0)]), None);
    assert_eq!(report.outcome, Outcome::Ok);
    assert_eq!(report.distinct, 3); // Also explore the trap *after* the target.
    let queries = [("possible", PositivelyExists, 0), ("sure", AlmostSurely, 0)];
    failed_initial(compare(&fixture("trap", &queries), None), "sure", 0);
    let queries = [("positive", PositivelyAll, 0)];
    failed_initial(compare(&fixture("trap", &queries), None), "positive", 0);
}

#[test]
fn absence_of_outcomes_is_disabled_but_a_leaking_support_remains_one_arm() {
    let queries = [("possible", PositivelyExists, 0)];
    failed_initial(compare(&fixture("stopped", &queries), None), "possible", 0);
    let queries = [("positive", PositivelyAll, 0), ("sure", AlmostSurely, 0)];
    failed_initial(compare(&fixture("leaking", &queries), None), "sure", 0);
}

#[test]
fn all_initial_states_must_win_and_empty_init_is_vacuous() {
    let queries = [("sure", AlmostSurely, 0)];
    failed_initial(compare(&fixture("second", &queries), None), "sure", 2);
    let queries = [("broken", AlmostSurely, 2)];
    assert_eq!(compare(&fixture("empty", &queries), None).outcome, Outcome::Ok);
}

#[test]
fn all_outcomes_get_safety_checked_before_probability() {
    let mut program = fixture("leaking", &[("sure", AlmostSurely, 0)]);
    let safe = program.fns.iter().position(|f| f.name == "State::safe").unwrap();
    program.model.invariants.push(FnId(safe as u32));
    let report = compare(&program, None);
    assert!(matches!(report.outcome, Outcome::InvariantViolated { .. }));
    assert_eq!(report.unchecked, ["sure"]);
}

#[test]
fn failed_evaluation_and_partial_search_do_not_get_a_verdict() {
    let queries = [("sure", AlmostSurely, 0)];
    let broken = compare(&fixture("broken", &queries), None);
    assert!(matches!(broken.outcome, Outcome::Error { .. }));
    assert_eq!(broken.unchecked, ["sure"]);
    let limited = compare(&fixture("base", &queries), Some(1));
    assert!(matches!(limited.outcome, Outcome::Error { .. }));
    assert_eq!(limited.unchecked, ["sure"]);
    let queries = [("sure", AlmostSurely, 0), ("broken", AlmostSurely, 2)];
    let report = compare(&fixture("base", &queries), None);
    assert!(matches!(report.outcome, Outcome::Error { .. }));
    assert_eq!(report.unchecked, ["broken"]);
}

#[test]
fn support_only_models_cannot_silently_use_other_entry_points() {
    let program = fixture("base", &[]);
    assert_eq!(compare(&program, None).outcome, Outcome::Ok);
    assert!(matches!(
        seed(&program, &Options::default()),
        Seed::Done(Report { outcome: Outcome::Error { .. }, .. })
    ));
    let trace =
        spock_engine::trace::Session::open(&program, &spock_engine::trace::Options::default());
    assert!(matches!(trace, Err(spock_engine::trace::Outcome::Error { .. })));
}

#[test]
fn shared_probability_target_preserves_property_order_and_failure_kind() {
    // Goal has a positive chance under every choice, but a draw can leak
    // directly into state 2. The later partial predicate must stay unchecked.
    let queries = [
        ("chance", PositivelyAll, 0),
        ("safe_now", AlmostSurely, 1),
        ("possible", PositivelyExists, 0),
        ("certain", AlmostSurely, 0),
        ("broken", PositivelyExists, 2),
    ];
    let report = compare(&fixture("leaking", &queries), None);
    assert_eq!(report.unchecked, ["broken"]);
    failed_initial(report, "certain", 0);
}
