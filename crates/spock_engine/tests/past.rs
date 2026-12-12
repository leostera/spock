//! Source-to-engine checks for `always` of a pure-past formula.

mod common;

use common::load;
use spock_engine::{Backend, Ending, Options, Outcome, Report, Value, check_on};
use spock_ir::{FnId, PastFormula, Temporal};

const SOURCE: &str = r#"
type Token;

struct State {
    x: Int,
}

impl State {
    action init() -> State {
        State { x: 0 }
    }

    action next(self) -> State {
        require self.x < 4;
        if self.x == 0 {
            any { State { x: 1 }, State { x: 2 } }
        } else if self.x < 3 {
            State { x: 3 }
        } else {
            State { x: 4 }
        }
    }

    action stop(self) -> State {
        require false;
        self
    }

    fn zero(self) -> Bool {
        self.x == 0
    }

    fn nonzero(self) -> Bool {
        self.x != 0
    }

    fn left(self) -> Bool {
        self.x == 1
    }

    fn end(self) -> Bool {
        self.x == 4
    }

    fn broken(self) -> Bool {
        1 / self.x == 0
    }

    fn step_ok(self, next: State) -> Bool {
        self.x <= next.x
    }

    fn diamond() -> Temporal {
        always(State::end ==> once(State::left))
    }

    fn tautology() -> Temporal {
        always(once(State::left) || historically(!State::left))
    }

    fn since_ok() -> Temporal {
        always(since(State::nonzero, State::zero))
    }

    fn since_bad() -> Temporal {
        always(since(State::zero, State::nonzero))
    }

    fn strong_initial() -> Temporal {
        always(previously(State::zero))
    }

    fn strong_stutter() -> Temporal {
        always(!previously(State::zero))
    }

    fn weak_stutter() -> Temporal {
        always(weak_previously(State::nonzero))
    }

    fn distinct_ok() -> Temporal {
        always(!prev_distinct(State::zero))
    }

    fn error() -> Temporal {
        always(once(State::broken))
    }

    fn reach() -> Temporal {
        possibly(State::end)
    }

    fn no_reach() -> Temporal {
        possibly(fn(s: State) { s.x == 5 })
    }

    fn ltl_ok() -> Temporal {
        eventually(State::zero)
    }

    fn ltl_bad() -> Temporal {
        eventually(State::end)
    }
}

model base {
    type Token = {t0, t1};
    init = State::init;
    next = State::next;
    deadlock = false;
    properties = [
        State::since_ok,
        State::ltl_ok,
        State::reach,
        State::tautology,
    ];
}

model diamond {
    ..base;
    properties = [
        State::diamond,
        State::tautology,
    ];
}

model terminal {
    ..base;
    next = State::stop;
    properties = [State::distinct_ok];
}

model distinct_change {
    ..base;
    properties = [State::distinct_ok];
}

model since_bad {
    ..terminal;
    properties = [State::since_bad];
}

model strong_initial {
    ..terminal;
    properties = [State::strong_initial];
}

model strong_stutter {
    ..terminal;
    properties = [State::strong_stutter];
}

model weak_stutter {
    ..terminal;
    properties = [State::weak_stutter];
}

model cap {
    ..base;
    properties = [State::tautology];
}

model err {
    ..base;
    properties = [
        State::since_ok,
        State::error,
    ];
}

model ltl_first {
    ..base;
    properties = [
        State::since_ok,
        State::reach,
        State::ltl_bad,
    ];
}

model ctl_first {
    ..base;
    properties = [
        State::since_ok,
        State::no_reach,
        State::ltl_ok,
    ];
}

model state_cut {
    ..base;
    constraints = [State::nonzero];
}

model step_cut {
    ..base;
    step_constraints = [State::step_ok];
}

model fair {
    ..base;
    fairness = [weakly_fair(fn(s: State) { s.next() })];
}

model quotient {
    ..base;
    symmetry = [Token];
}

model projected {
    ..base;
    view = State::end;
}
"#;

fn compare(model: &str, max_distinct: Option<u64>) -> Report {
    let program = load(SOURCE, model);
    assert_eq!(program.validate(), Ok(()));
    let options =
        |workers| Options { workers, progress: false, max_distinct, ..Options::default() };
    let vm = check_on(&program, &options(1), Backend::Vm);
    let native = check_on(&program, &options(4), Backend::MachineCode);
    assert_eq!(vm.outcome, native.outcome);
    assert_eq!(vm.unchecked, native.unchecked);
    assert_eq!((vm.distinct, vm.depth), (native.distinct, native.depth));
    vm
}

fn violation(report: &Report, property: &str, expected: &[i64]) {
    let Outcome::TemporalViolated { name, trace, ending } = &report.outcome else {
        panic!("expected a temporal violation: {:?}", report.outcome);
    };
    assert_eq!(name, &format!("State::{property}"));
    assert_eq!(*ending, Ending::Prefix);
    let states: Vec<_> = trace
        .iter()
        .map(|s| match s.fields.as_slice() {
            [Value::Int(n)] => *n,
            _ => panic!("unexpected state: {s:?}"),
        })
        .collect();
    assert_eq!(states, expected);
    assert!(trace[0].action.is_none());
    for (pair, step) in states.windows(2).zip(&trace[1..]) {
        assert_eq!(step.action.is_none(), pair[0] == pair[1]);
    }
}

#[test]
fn history_is_not_deduplicated_at_the_join() {
    let got = compare("diamond", None);
    violation(&got, "diamond", &[0, 2, 3, 4]);
    assert_eq!(got.distinct, 5); // The engine still reports user-state counts.
    assert_eq!(got.unchecked, ["State::tautology"]);
}

#[test]
fn initialization_and_implicit_stutters() {
    assert_eq!(compare("base", None).outcome, Outcome::Ok);
    assert_eq!(compare("terminal", None).outcome, Outcome::Ok);
    violation(&compare("since_bad", None), "since_bad", &[0]);
    violation(&compare("strong_initial", None), "strong_initial", &[0]);
    violation(&compare("strong_stutter", None), "strong_stutter", &[0, 0]);
    violation(&compare("weak_stutter", None), "weak_stutter", &[0, 0]);
    violation(&compare("distinct_change", None), "distinct_ok", &[0, 1]);
}

#[test]
fn limits_errors_and_other_temporal_failures_leave_past_unchecked() {
    let base_cap = compare("cap", Some(4));
    assert!(
        matches!(base_cap.outcome, Outcome::Error { message, .. } if message.contains("limit"))
    );
    assert_eq!(base_cap.unchecked, ["State::tautology"]);
    let product_cap = compare("cap", Some(5));
    assert!(
        matches!(product_cap.outcome, Outcome::Error { message, .. } if message.contains("pure-past product"))
    );
    assert_eq!(product_cap.unchecked, ["State::tautology"]);
    let eval = compare("err", None);
    assert!(
        matches!(eval.outcome, Outcome::Error { message, .. } if message.contains("State::error"))
    );
    assert_eq!(eval.unchecked, ["State::since_ok", "State::error"]);
    let ltl = compare("ltl_first", None);
    assert!(
        matches!(ltl.outcome, Outcome::TemporalViolated { name, .. } if name == "State::ltl_bad")
    );
    assert_eq!(ltl.unchecked, ["State::since_ok", "State::reach"]);
    let ctl = compare("ctl_first", None);
    assert!(
        matches!(ctl.outcome, Outcome::TemporalViolated { name, .. } if name == "State::no_reach")
    );
    assert_eq!(ctl.unchecked, ["State::since_ok"]);
}

#[test]
fn refuses_model_combinations_and_trace_mode() {
    for (model, why) in [
        ("state_cut", "constraints"),
        ("step_cut", "constraints"),
        ("fair", "fair extensions"),
        ("quotient", "symmetry"),
        ("projected", "views"),
    ] {
        let got = compare(model, None);
        assert!(
            matches!(got.outcome, Outcome::Error { message, .. }
            if message.contains("pure-past safety") && message.contains(why)),
            "{model}"
        );
        assert_eq!(got.unchecked.len(), 4);
    }
    let program = load(SOURCE, "cap");
    let trace = spock_engine::trace::Session::open_on(
        &program,
        &spock_engine::trace::Options::default(),
        Backend::Vm,
    );
    assert!(matches!(trace, Err(spock_engine::trace::Outcome::Error { message, .. })
        if message.contains("trace checking does not check past properties")));
}

#[test]
fn malformed_direct_ir_is_an_error_but_false_is_a_verdict() {
    let verify = |program: spock_ir::Program, want: &str| {
        assert!(program.validate().is_err());
        let got = check_on(&program, &Options::default(), Backend::Vm);
        assert!(matches!(got.outcome, Outcome::Error { message, .. } if message.contains(want)));
        assert_eq!(got.unchecked, ["State::tautology"]);
    };
    let check_formula = |formula, want| {
        let mut program = load(SOURCE, "cap");
        program.model.properties[0].formula = formula;
        verify(program, want);
    };
    let tree = || Box::new(PastFormula::State(FnId(u32::MAX)));
    check_formula(Temporal::Past(tree()), "whole property");
    check_formula(Temporal::Always(Box::new(Temporal::Past(tree()))), "must take one state");
    let mut program = load(SOURCE, "cap");
    let tree = program.model.properties[0].formula.past_safety().unwrap();
    let f = tree
        .nodes()
        .find_map(|(p, _)| match p {
            PastFormula::State(f) => Some(*f),
            _ => None,
        })
        .unwrap();
    let too_deep = (0..1024).fold(PastFormula::State(f), |p, _| PastFormula::Once(Box::new(p)));
    check_formula(Temporal::Always(Box::new(Temporal::Past(Box::new(too_deep)))), "too deeply");
    program.fns[f.index()].params = 0;
    verify(program, "must take one state");
    // A well-typed false predicate is not mistaken for malformed IR.
    violation(&compare("strong_initial", None), "strong_initial", &[0]);
}
