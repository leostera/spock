//! SMT-LIB binders must remain local even after expanding definitions.

use std::time::Duration;

use spock_smt::{
    ProveOptions, ProveOutcome, Solver, SymbolicOptions, SymbolicOutcome,
    check_symbolic_with_cache, prove, run_smt2_check_sat,
};

fn expect(script: &str, expected: &str) {
    let results = run_smt2_check_sat(Solver::Native, script, Duration::from_secs(5)).unwrap();
    assert_eq!(results, [expected], "{script}");
}

#[test]
fn nested_quantifiers_keep_caller_arguments_free() {
    expect(
        "(define-fun p ((a Int)) Bool (exists ((e Int)) (distinct e a)))
(assert (forall ((e Int)) (p e)))
(check-sat)",
        "sat",
    );
    expect(
        "(define-fun p ((a Int)) Bool (forall ((e Int)) (= e a)))
         (assert (forall ((e Int)) (p e)))
         (check-sat)",
        "unsat",
    );
}

#[test]
fn beta_reduction_keeps_caller_arguments_free() {
    expect(
        "(define-fun f ((a Int)) Int (select (lambda ((x Int)) a) 0))
         (declare-const x Int)
         (assert (= x 1))
         (assert (= (f x) 0))
         (check-sat)",
        "unsat",
    );
}

#[test]
fn free_constants_are_distinct_from_shadowing_binders() {
    expect(
        "(declare-const e Int)
         (define-fun f () Int e)
         (assert (forall ((e Int)) (= f e)))
         (check-sat)",
        "unsat",
    );
    expect(
        "(define-fun f ((a Int)) Bool (forall ((e Int)) (= e a)))
         (declare-const |e!1| Int)
         (assert (f e!1))
         (check-sat)",
        "unsat",
    );
}

#[test]
fn off_diagonal_clock_overflow_refutes_induction_and_bounded_check() {
    // The encoder unrolls small map domains. Seventeen keys require real quantifiers.
    let source = r#"
type Node = N0 | N1 | N2 | N3 | N4 | N5 | N6 | N7 | N8 | N9 | N10 | N11 | N12 | N13 | N14 | N15 | N16;

struct State {
    clock: Map<Node, Map<Node, 0..=3>>,
}

impl State {
    action init() -> State {
        State { clock: { a -> { b -> 0 for b: Node } for a: Node } }
    }

    action next(self) -> State {
        Self { clock: self.clock.update(N0, self.clock[N0].update(N1, 4)) }
    }
}

model clocks {
    init = State::init;
    next = State::next;
    deadlock = false;
}
"#;
    let program = spock_types::load_all("Clocks.spock", source, Some("clocks")).unwrap();
    let result = prove(
        &program,
        &ProveOptions {
            no_cache: true,
            timeout: Duration::from_secs(90),
            solver: Solver::Native,
            ..Default::default()
        },
    );
    assert!(matches!(result.outcome, ProveOutcome::Failed { .. }), "{:?}", result.outcome);
    let bounded = check_symbolic_with_cache(
        &program,
        &SymbolicOptions {
            depth: 1,
            timeout: Duration::from_secs(90),
            solver: Solver::Native,
            ..Default::default()
        },
        true,
        None,
    );
    assert!(
        matches!(&bounded.outcome, SymbolicOutcome::InvariantViolated { trace, .. } if trace.len() == 2),
        "{:?}",
        bounded.outcome,
    );
}

#[test]
fn nested_set_type_checks_outer_and_inner_elements_separately() {
    let source = r#"
struct State {
    groups: Set<Set<0..=100>>,
}

impl State {
    action init() -> State {
        State { groups: { {1} } }
    }

    action next(self) -> State {
        self
    }
}

model tiny {
    init = State::init;
    next = State::next;
    deadlock = false;
}
"#;
    let program = spock_types::load_all("Groups.spock", source, Some("tiny")).unwrap();
    let result = prove(
        &program,
        &ProveOptions { no_cache: true, solver: Solver::Native, ..Default::default() },
    );
    assert_eq!(result.outcome, ProveOutcome::Proved);
}

#[test]
fn binder_namespace_is_private_even_for_quoted_symbols() {
    for name in ["\0b2", "|\0b2|"] {
        let script = format!("(declare-const {name} Int) (check-sat)");
        let result = run_smt2_check_sat(Solver::Native, &script, Duration::from_secs(5));
        assert!(result.unwrap_err().contains("NUL"));
    }
}
