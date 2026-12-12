//! Source, IR and both CPU backends agree on the graph semantics of CTL.

mod common;

use common::load;
use spock_engine::{Backend, Ending, Options, Outcome, Report, Value, check_on};

const SOURCE: &str = r#"
const INITIAL_TRAP: Bool;
const EMPTY_INIT: Bool;

type Token;

struct State {
    x: Int,
}

impl State {
    action init() -> State {
        require !EMPTY_INIT;
        any { State { x: 0 }, if INITIAL_TRAP { State { x: 4 } } else { State { x: 0 } } }
    }

    action next(self) -> State {
        any { self, if self.x < 2 { State { x: self.x + 1 } } else { self } }
    }

    fn goal(self) -> Bool {
        self.x == 2
    }

    fn safe(self) -> Bool {
        self.x >= 0 || 1 / self.x == 10
    }

    fn broken(self) -> Bool {
        1 / self.x == 10
    }

    fn recovery() -> Temporal {
        always(possibly(State::goal))
    }

    fn two() -> Temporal {
        within(2) {
            inevitably(State::goal)
        }
    }

    fn one() -> Temporal {
        within(1) {
            inevitably(State::goal)
        }
    }

    fn reach_two() -> Temporal {
        within(2) {
            possibly(State::goal)
        }
    }

    fn safe_at_zero() -> Temporal {
        within(0) {
            always(fn(s: State) { s.x == 0 })
        }
    }

    fn lead() -> Temporal {
        within(2) {
            leads_to(State::safe, State::goal)
        }
    }

    fn zero() -> Temporal {
        within(0) {
            possibly(State::goal)
        }
    }

    fn ex() -> Temporal {
        always_branch(possibly_next(State::safe))
    }

    fn eg() -> Temporal {
        potentially_always(fn(s: State) { s.x != 2 })
    }

    fn af() -> Temporal {
        inevitably(State::goal)
    }

    fn fair_goal() -> Temporal {
        possibly_fair(State::goal)
    }

    action bad_action(self) -> State {
        Self { x: 1 / self.x }
    }

    fn evaluation_error() -> Temporal {
        possibly(State::broken)
    }

    fn linear() -> Temporal {
        eventually(State::safe)
    }

    fn linear_false() -> Temporal {
        eventually(State::goal)
    }

    fn admitted(self) -> Bool {
        self.x != 2
    }

    fn admitted_step(self, next: State) -> Bool {
        self.x != 1 || next.x != 2
    }
}

model base {
    type Token = {t1, t2};
    const INITIAL_TRAP = false;
    const EMPTY_INIT = false;
    init = State::init;
    next = State::next;
    deadlock = false;
    properties = [
        State::recovery,
        State::two,
        State::linear,
    ];
}

model more_bounds {
    ..base;
    properties = [
        State::reach_two,
        State::safe_at_zero,
        State::lead,
    ];
}

model empty {
    ..base;
    const EMPTY_INIT = true;
    properties = [State::evaluation_error];
}

model stuck {
    ..base;
    const INITIAL_TRAP = true;
    properties = [State::recovery];
}

model one {
    ..base;
    properties = [State::one];
}

model zero {
    ..base;
    properties = [State::zero];
}

model ex {
    ..base;
    properties = [State::ex];
}

model eg {
    ..base;
    properties = [State::eg];
}

model err {
    ..base;
    properties = [State::evaluation_error];
}

model constrained {
    ..base;
    constraints = [State::admitted];
    properties = [State::af];
}

model step_constrained {
    ..base;
    step_constraints = [State::admitted_step];
    properties = [State::af];
}

model fair {
    ..base;
    fairness = [weakly_fair(fn(s: State) { s.next() })];
    properties = [State::af];
}

model projected {
    ..base;
    view = State::goal;
    properties = [State::af];
}

model quotient {
    ..base;
    symmetry = [Token];
    properties = [State::af];
}

model mixed_false {
    ..base;
    properties = [
        State::recovery,
        State::linear_false,
    ];
}

model witnesses_then_failure {
    ..base;
    properties = [
        State::reach_two,
        State::zero,
        State::af,
    ];
}

model bad_fairness {
    ..base;
    fairness = [weakly_fair(State::bad_action)];
    properties = [State::fair_goal];
}

model mixed_paths {
    ..base;
    fairness = [weakly_fair(State::next)];
    properties = [
        State::fair_goal,
        State::af,
    ];
}

model fair_quantified {
    ..base;
    fairness = [
        all i in 0..=1 {
            weakly_fair(fn(s: State) { s.next() })
        },
    ];
    properties = [State::fair_goal];
}

model dead {
    ..base;
    const INITIAL_TRAP = true;
    properties = [State::af];
}
"#;

fn compare(source: &str, model: &str, max_distinct: Option<u64>) -> Report {
    let program = load(source, model);
    assert_eq!(program.validate(), Ok(()));
    let options =
        |workers| Options { workers, progress: false, max_distinct, ..Options::default() };
    let vm = check_on(&program, &options(1), Backend::Vm);
    let machine = check_on(&program, &options(4), Backend::MachineCode);
    assert_eq!(
        (vm.distinct, vm.generated, vm.depth),
        (machine.distinct, machine.generated, machine.depth)
    );
    assert_eq!(vm.outcome, machine.outcome);
    assert_eq!(vm.unchecked, machine.unchecked);
    assert_eq!(vm.witnesses, machine.witnesses);
    vm
}

fn violated(report: Report, property: &str) -> (Vec<i64>, Ending) {
    let Outcome::TemporalViolated { name, trace, ending } = report.outcome else {
        panic!("expected a temporal violation: {:?}", report.outcome);
    };
    assert_eq!(name, format!("State::{property}"));
    let states = trace
        .into_iter()
        .map(|s| match s.fields.as_slice() {
            [Value::Int(x)] => *x,
            _ => panic!("expected an integer state: {s:?}"),
        })
        .collect();
    (states, ending)
}

#[test]
fn change_budgets_existential_failures_and_all_initial_states() {
    assert_eq!(compare(SOURCE, "base", None).outcome, Outcome::Ok);
    assert_eq!(compare(SOURCE, "more_bounds", None).outcome, Outcome::Ok);
    let empty = compare(SOURCE, "empty", None);
    assert!(empty.witnesses.is_empty());
    assert_eq!((empty.distinct, empty.outcome), (0, Outcome::Ok));
    assert_eq!(violated(compare(SOURCE, "one", None), "one"), (vec![0, 1], Ending::Branch));
    assert_eq!(violated(compare(SOURCE, "zero", None), "zero"), (vec![0], Ending::Branch));
    assert_eq!(violated(compare(SOURCE, "stuck", None), "recovery"), (vec![4], Ending::Branch));
    assert_eq!(violated(compare(SOURCE, "eg", None), "eg"), (vec![0], Ending::Branch));
}

#[test]
fn self_loops_do_not_witness_next_and_do_not_prevent_deadlocks() {
    assert_eq!(violated(compare(SOURCE, "ex", None), "ex"), (vec![0, 1, 2], Ending::Branch));
    assert_eq!(violated(compare(SOURCE, "dead", None), "af"), (vec![4], Ending::Stutters));
}

#[test]
fn errors_and_partial_searches_are_not_verdicts() {
    for (model, reason) in [
        ("constrained", "constraints"),
        ("step_constrained", "constraints"),
        ("fair", "model fairness"),
        ("projected", "views"),
        ("quotient", "symmetry"),
    ] {
        let refused = compare(SOURCE, model, None);
        assert!(
            matches!(&refused.outcome, Outcome::Error { message, .. } if message.contains(reason)),
            "{model}: {:?}",
            refused.outcome
        );
        assert_eq!(refused.unchecked, ["State::af"]);
    }
    for (model, reason, unchecked) in [
        ("bad_fairness", "fairness", vec!["State::fair_goal"]),
        ("mixed_paths", "model fairness", vec!["State::fair_goal", "State::af"]),
    ] {
        let r = compare(SOURCE, model, None);
        assert!(
            matches!(&r.outcome, Outcome::Error { message, .. } if message.contains(reason)),
            "{r:?}"
        );
        assert_eq!(r.unchecked, unchecked);
        assert!(r.witnesses.is_empty());
    }
    let err = compare(SOURCE, "err", None);
    assert!(
        matches!(err.outcome, Outcome::Error { message, .. } if message.contains("State::evaluation_error"))
    );
    let capped = compare(SOURCE, "base", Some(1));
    assert!(matches!(capped.outcome, Outcome::Error { message, .. } if message.contains("limit")));
    assert!(capped.witnesses.is_empty());
    assert_eq!(capped.unchecked, ["State::recovery", "State::two", "State::linear"]);
}

#[test]
fn witnesses_are_not_counterexamples_or_verdicts_for_later_properties() {
    let r = compare(SOURCE, "witnesses_then_failure", None);
    assert_eq!(r.unchecked, ["State::af"]);
    assert_eq!(r.witnesses.len(), 1);
    assert_eq!(r.witnesses[0].name, "State::reach_two");
    assert_eq!(r.witnesses[0].trace.len(), 3);
    assert_eq!(violated(r, "zero"), (vec![0], Ending::Branch));

    let r = compare(SOURCE, "fair_quantified", None);
    assert_eq!(r.outcome, Outcome::Ok);
    assert_eq!(r.witnesses[0].trace.len(), 3);
}

#[test]
fn linear_liveness_retains_arbitrary_stuttering() {
    let report = compare(SOURCE, "mixed_false", None);
    assert_eq!(report.unchecked, ["State::recovery"]);
    assert_eq!(violated(report, "linear_false"), (vec![0], Ending::Stutters));
}

#[test]
fn trace_matching_refuses_to_claim_branching_properties() {
    let p = load(SOURCE, "base");
    let result = spock_engine::trace::Session::open_on(
        &p,
        &spock_engine::trace::Options::default(),
        Backend::Vm,
    );
    assert!(matches!(result, Err(spock_engine::trace::Outcome::Error { message, .. })
        if message.contains("branching properties")));
}

#[test]
fn malformed_branch_ir_fails_before_graph_search() {
    use spock_ir::{BranchFormula, FnId, Temporal};

    let mut p = load(SOURCE, "ex");
    let report = |p: &spock_ir::Program| check_on(p, &Options::default(), Backend::Vm);
    let mut tree = BranchFormula::State(FnId(u32::MAX));
    for _ in 0..128 {
        tree = BranchFormula::Not(Box::new(tree));
    }
    p.model.properties[0].formula = Temporal::Branch(Box::new(tree));
    assert!(matches!(report(&p).outcome, Outcome::Error { message, .. }
        if message.contains("nested too deeply")));

    let branch = Temporal::Branch(Box::new(BranchFormula::State(FnId(u32::MAX))));
    p.model.properties[0].formula = branch.clone();
    assert!(matches!(report(&p).outcome, Outcome::Error { message, .. }
        if message.contains("must take one state and return Bool")));
    p.model.properties[0].formula = Temporal::Not(Box::new(branch));
    assert!(matches!(report(&p).outcome, Outcome::Error { message, .. }
        if message.contains("root of a property")));
}

#[test]
fn unbounded_af_counterexample_has_a_real_closing_step() {
    let source = r#"
struct State {
    x: Int,
}

impl State {
    action init() -> State {
        State { x: 0 }
    }

    action next(self) -> State {
        any { self, if self.x == 1 { State { x: 0 } } else { State { x: 1 } } }
    }

    fn af() -> Temporal {
        inevitably(fn(s: State) { s.x == 2 })
    }
}

model m {
    init = State::init;
    next = State::next;
    properties = [State::af];
}
"#;
    let (trace, ending) = violated(compare(source, "m", None), "af");
    assert_eq!(trace, vec![0, 1]);
    assert!(
        matches!(ending, Ending::Back { to: 0, step } if step.action.is_some() && step.fields == [Value::Int(0)])
    );
}
