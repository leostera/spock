//! End-to-end tests for exact `Rational` numbers across VM, Cranelift JIT, multi-worker BFS,
//! traces, canonical hashing/ordering, and user shadowing.

use spock_engine::{Backend, Options, Outcome, check_on};
use spock_ir::Program;

fn load(source: &str) -> Program {
    spock_types::load("rational.spock", source, Some("m"))
        .unwrap_or_else(|e| panic!("{}", e.render("rational.spock", source)))
}

#[test]
fn rational_exact_arithmetic_methods_and_canonical_hashing_vm_and_jit() {
    let src = r#"
struct State {
    acc: Rational,
    steps: Int,
}

impl State {
    action init() -> State {
        State { acc: 0.0, steps: 0 }
    }

    action next(self) -> State {
        require self.steps < 3;
        State {
            acc: self.acc + Rational::new(1, 3),
            steps: self.steps + 1,
        }
    }

    fn exact_laws(self) -> Bool {
        let third = Rational::new(1, 3);
        let q: Rational = 0.25;
        let half: Rational = 0.5;
        let neg: Rational = -1.5;
        let s: Set<Rational> = {Rational::new(2, 4), Rational::new(1, 2), half, Rational::new(-2, -4)};
        let exact_one = third + third + third == Rational::from_int(1);
        let step_sum = self.acc == Rational::new(self.steps, 3);
        let parts = q.num() == 1 && q.den() == 4 && !q.is_int() && Rational::from_int(2).is_int();
        let rounding = neg.floor() == -2
            && neg.ceil() == -1
            && neg.trunc() == -1
            && neg.round() == -2
            && neg.abs() == Rational::new(3, 2)
            && Rational::new(5, 2).round() == 3
            && (3).to_rational() / Rational::from_int(2) == Rational::new(3, 2);
        let ord = neg < q && q < third && third < half && half <= Rational::new(2, 4);
        let canonical = s.len() == 1;
        let reached_exact = self.steps != 3 || (self.acc == 1.0 && self.acc.is_int());
        exact_one && step_sum && parts && rounding && ord && canonical && reached_exact
    }
}

model m {
    init = State::init;
    next = State::next;
    deadlock = false;
    invariants = [State::exact_laws];
}
"#;
    let p = load(src);
    let vm = check_on(&p, &Options { workers: 1, ..Options::default() }, Backend::Vm);
    let vm4 = check_on(&p, &Options { workers: 4, ..Options::default() }, Backend::Vm);
    let jit = check_on(&p, &Options { workers: 1, ..Options::default() }, Backend::MachineCode);
    assert_eq!(vm.outcome, Outcome::Ok);
    assert_eq!(vm4.outcome, Outcome::Ok);
    assert_eq!(jit.outcome, Outcome::Ok);
    assert_eq!(vm.distinct, 4);
    assert_eq!(vm4.distinct, 4);
    assert_eq!(jit.distinct, 4);
}

#[test]
fn rational_division_by_zero_is_a_runtime_error_on_vm_and_jit() {
    let src = r#"
struct State { x: Rational }
impl State {
    action init() -> State { State { x: Rational::from_int(1) } }
    action next(self) -> State {
        let zero: Rational = 0.0;
        State { x: self.x / zero }
    }
}
model m { init = State::init; next = State::next; }
"#;
    let p = load(src);
    for backend in [Backend::Vm, Backend::MachineCode] {
        let r = check_on(&p, &Options::default(), backend);
        assert!(
            matches!(r.outcome, Outcome::Error { ref message, .. } if message.contains("division by zero")),
            "expected division-by-zero error on {backend:?}, got {:?}",
            r.outcome
        );
    }
}

#[test]
fn rational_trace_validation_accepts_fraction_decimal_and_int_json() {
    let src = r#"
struct State { ratio: Rational }
impl State {
    action init() -> State { State { ratio: 0.0 } }
    action add_third(self) -> State {
        require self.ratio < 1.0;
        State { ratio: self.ratio + Rational::new(1, 3) }
    }
    action next(self) -> State { any { self.add_third() } }
}
model m { init = State::init; next = State::next; }
"#;
    let p = load(src);
    let jsonl = "\
{\"state\": {\"ratio\": 0}}\n\
{\"action\": \"add_third\", \"state\": {\"ratio\": \"1/3\"}}\n\
{\"action\": \"add_third\", \"state\": {\"ratio\": \"2/3\"}}\n\
{\"action\": \"add_third\", \"state\": {\"ratio\": \"1\"}}\n";
    let trace = spock_types::trace(&p, "rat.jsonl", jsonl).expect("trace parses");
    let report = spock_engine::validate(&p, &trace, &spock_engine::trace::Options::default());
    assert!(
        matches!(report.outcome, spock_engine::trace::Outcome::Matches { .. }),
        "unexpected trace outcome: {:?}",
        report.outcome
    );
}

#[test]
fn user_defined_rational_shadows_builtin() {
    let src = r#"
struct Rational { tag: Int }
struct State { r: Rational }
impl State {
    action init() -> State { State { r: Rational { tag: 7 } } }
    action next(self) -> State { self }
    fn ok(self) -> Bool { self.r.tag == 7 }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; }
"#;
    let p = load(src);
    assert_eq!(check_on(&p, &Options::default(), Backend::Vm).outcome, Outcome::Ok);
}

#[test]
fn rational_text_trace_roundtrip_int_patterns_and_decimal_edges() {
    let src = r#"
struct S { q: Rational, z: Rational }
impl S {
    action init() -> S {
        S { q: Rational::new(1, 3), z: 0.0e1000 }
    }
    action step(self) -> S {
        match self.q {
            -2 => S { q: 1.0000000000000000000000000000000000000000, z: self.z },
            _ => S { q: self.q - Rational::new(2, 3), z: -0.5 },
        }
    }
    fn ok(self) -> Bool { self.q > 0.0 }
}
model m { init = S::init; next = S::step; invariants = [S::ok]; }
"#;
    let p = load(src);
    let text_trace = "S::init\n  q = 1/3\n  z = 0\nS::step\n  q = -1/3\n  z = -1/2\n";
    let trace = spock_types::trace(&p, "rat.trace", text_trace).expect("text trace parses");
    let report = spock_engine::validate(&p, &trace, &spock_engine::trace::Options::default());
    assert!(
        matches!(report.outcome, spock_engine::trace::Outcome::InvariantViolated { .. }),
        "expected invariant violation on q = -1/3, got: {:?}",
        report.outcome
    );
}
