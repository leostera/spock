//! A set fold must preserve the intermediate results and error order of the recursion.

mod common;

use spock_engine::{Backend, Options, Outcome, Report, check_on};

use common::load;

#[test]
fn a_recursive_sum_overflows_only_where_the_recursion_does() {
    let run = |extra: &str, holds: &str, backend: Backend| -> Report {
        let source = format!(
            "struct State {{ done: Bool, s: Set<Int> }}
            {extra}
            impl State {{
                action init() -> State {{ State {{ done: false, s: {{}} }} }}
                action next(self) -> State {{
                    require !self.done;
                    State {{ done: true, s: {{1, 2, 3}} }}
                }}
                fn holds(self) -> Bool {{ !self.done || {holds} }}
            }}
            model m {{
                init = State::init; next = State::next; invariants = [State::holds];
                deadlock = false;
            }}"
        );
        let options =
            Options { workers: 1, progress: false, max_distinct: Some(10), ..Options::default() };
        check_on(&load(&source, "m"), &options, backend)
    };

    let assert_ok = |label: &str, extra: &str, holds: &str| {
        for backend in [Backend::MachineCode, Backend::Vm] {
            let report = run(extra, holds, backend);
            assert_eq!(report.outcome, Outcome::Ok, "{label} on {backend:?}");
            assert_eq!(report.distinct, 2);
        }
    };
    let assert_err = |label: &str, extra: &str, holds: &str, msg: &str| {
        for backend in [Backend::MachineCode, Backend::Vm] {
            match run(extra, holds, backend).outcome {
                Outcome::Error { message, .. } => {
                    assert_eq!(
                        message,
                        format!("evaluating State::holds: {msg}"),
                        "{label} on {backend:?}"
                    );
                }
                outcome => panic!("{label} on {backend:?}: expected error {msg}, got {outcome:?}"),
            }
        }
    };

    // Row 1: f(1) = MAX, f(2) = 1, f(3) = -1.
    // Recursive: MAX + (1 + (-1 + 0)) = MAX (no overflow).
    assert_ok(
        "sum MAX, 1, -1",
        "fn f(i: Int) -> Int { if i == 1 { 9223372036854775807 } else if i == 2 { 1 } else { -1 } }
         fn sum(s: Set<Int>) -> Int {
             if s.is_empty() { 0 } else { let x = choose x in s { true }; f(x) + sum(s - {x}) }
         }",
        "sum(self.s) == 9223372036854775807",
    );

    // Row 2: f(1) = -1, f(2) = 1, f(3) = MAX.
    // Recursive: -1 + (1 + (MAX + 0)) -> 1 + MAX overflows.
    assert_err(
        "sum -1, 1, MAX",
        "fn f(i: Int) -> Int { if i == 1 { -1 } else if i == 2 { 1 } else { 9223372036854775807 } }
         fn sum(s: Set<Int>) -> Int {
             if s.is_empty() { 0 } else { let x = choose x in s { true }; f(x) + sum(s - {x}) }
         }",
        "sum(self.s) == 9223372036854775807",
        "integer overflow",
    );

    // Multiplication false overflow: 2 * (MAX * (0 * 1)) = 0 (no overflow).
    assert_ok(
        "mul 2, MAX, 0",
        "fn f(i: Int) -> Int { if i == 1 { 2 } else if i == 2 { 9223372036854775807 } else { 0 } }
         fn prod(s: Set<Int>) -> Int {
             if s.is_empty() { 1 } else { let x = choose x in s { true }; f(x) * prod(s - {x}) }
         }",
        "prod(self.s) == 0",
    );

    // Multiplication missed overflow: 0 * (MAX * (2 * 1)) -> MAX * 2 overflows.
    assert_err(
        "mul 0, MAX, 2",
        "fn f(i: Int) -> Int { if i == 1 { 0 } else if i == 2 { 9223372036854775807 } else { 2 } }
         fn prod(s: Set<Int>) -> Int {
             if s.is_empty() { 1 } else { let x = choose x in s { true }; f(x) * prod(s - {x}) }
         }",
        "prod(self.s) == 0",
        "integer overflow",
    );

    // Recursive term evaluated before base: term's error must fire before base's error.
    assert_err(
        "term error before base error",
        "fn f(i: Int) -> Int { let e: Set<Int> = {}; if i == 1 { e.min() } else { i } }
         fn sum(s: Set<Int>) -> Int {
             if s.is_empty() { 1 / 0 } else { let x = choose x in s { true }; f(x) + sum(s - {x}) }
         }",
        "sum(self.s) == 0",
        "min of an empty set",
    );

    // Left-recursive sum(s - {x}) + f(x) evaluates base then terms in descending order (3, 2, 1).
    assert_err(
        "left-rec descending term error order",
        "fn f(i: Int) -> Int {
             let e: Set<Int> = {};
             if i == 1 { 1 / 0 } else if i == 3 { e.min() } else { i }
         }
         fn sum(s: Set<Int>) -> Int {
             if s.is_empty() { 0 } else { let x = choose x in s { true }; sum(s - {x}) + f(x) }
         }",
        "sum(self.s) == 0",
        "min of an empty set",
    );

    // Small magnitudes stay on the fast loop and still match the exact recursive value.
    assert_ok(
        "small sum fast path",
        "fn f(i: Int) -> Int { i * 10 }
         fn sum(s: Set<Int>) -> Int {
             if s.is_empty() { 5 } else { let x = choose x in s { true }; f(x) + sum(s - {x}) }
         }",
        "sum(self.s) == 65",
    );
    assert_ok(
        "small mul fast path",
        "fn f(i: Int) -> Int { i + 1 }
         fn prod(s: Set<Int>) -> Int {
             if s.is_empty() { 1 } else { let x = choose x in s { true }; f(x) * prod(s - {x}) }
         }",
        "prod(self.s) == 24",
    );
}

#[test]
fn a_fold_over_max_depth_reports_the_recursion_error() {
    let run = |term: &str, backend: Backend| -> Report {
        let source = format!(
            "struct State {{ s: Set<Int> }}
            fn f(i: Int) -> Int {{ if i == 0 {{ 1 / 0 }} else {{ i }} }}
            fn total(s: Set<Int>) -> Int {{
                if s.is_empty() {{ 0 }} else {{
                    let x = choose x in s {{ true }};
                    {term}
                }}
            }}
            impl State {{
                action init() -> State {{ State {{ s: 0..100006 }} }}
                action next(self) -> State {{ self }}
                fn holds(self) -> Bool {{ total(self.s) == 0 }}
            }}
            model m {{ init = State::init; next = State::next; invariants = [State::holds]; deadlock = false; }}"
        );
        let options =
            Options { workers: 1, progress: false, max_distinct: Some(10), ..Options::default() };
        check_on(&load(&source, "m"), &options, backend)
    };
    for backend in [Backend::MachineCode, Backend::Vm] {
        // The right-recursive fold used to run as a loop and skip MAX_DEPTH.
        let r = run("x + total(s - {x})", backend);
        match r.outcome {
            Outcome::Error { message, .. } => assert!(
                message.contains("a recursion deeper than 100000 calls"),
                "{backend:?}: {message}"
            ),
            other => panic!("{backend:?}: expected depth error, got {other:?}"),
        }
        // A fallible right-rec term still errors before the depth limit, as recursion does.
        let r = run("f(x) + total(s - {x})", backend);
        match r.outcome {
            Outcome::Error { message, .. } => {
                assert!(message.contains("division by zero"), "{backend:?}: {message}")
            }
            other => panic!("{backend:?}: expected division by zero, got {other:?}"),
        }
    }
}
