//! TLC evaluates the printed value even if the result is constant.
use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

#[test]
fn invalid_primitive_membership_in_print_reports_the_type_mismatch() {
    // The TLC suite's etest10, etest11 and etest9 fail during Init. An
    // unsupported Print argument is not evidence of the intended error.
    for (modules, value, set) in [
        ("TLC, Integers", r#""a""#, "Int"),
        ("TLC", "1", "STRING"),
        ("TLC, Naturals", r#""a""#, "Nat"),
    ] {
        let tla = format!(
            r#"---- MODULE Logging ----
EXTENDS {modules}
VARIABLE x
Init == /\ x = {value}
        /\ Print("before", TRUE)
        /\ Print(x \in {set}, TRUE)
Next == x' = x /\ Print("after", TRUE)
===="#
        );
        let result =
            migrate_str(&tla, Some("INIT Init\nNEXT Next\n"), &MigrateOptions::default()).unwrap();
        assert_eq!(
            result.typecheck_errors,
            ["expected `String`, found `Int`"],
            "{tla}\n{}",
            result.code
        );
        assert!(spock_types::load("logging.spock", &result.code, None).is_err());
    }
}

#[test]
fn indexing_a_model_value_between_prints_is_not_a_function_application() {
    // etest4: the record field is a configured model value, not a function.
    let tla = r#"---- MODULE Logging ----
EXTENDS TLC, Naturals
VARIABLE x
CONSTANT A
Req == [mask |-> A]
Init == /\ x = 1
        /\ Print("before", TRUE)
        /\ Req.mask[1] = 1
        /\ Print("after", TRUE)
Next == UNCHANGED x
===="#;
    let cfg = "INIT Init\nNEXT Next\nCONSTANT A = ModelValue\n";
    let result = migrate_str(tla, Some(cfg), &MigrateOptions::default()).unwrap();
    assert!(
        matches!(result.typecheck_errors.as_slice(), [error] if error.contains("ModelVal") && error.contains("can't be indexed")),
        "{:?}\n{}",
        result.typecheck_errors,
        result.code
    );
    assert!(spock_types::load("logging.spock", &result.code, None).is_err());
}

#[test]
fn string_membership_demands_its_operand_before_the_print_result() {
    assert_eq!(run(r#"Safe == "" \in STRING"#), Outcome::Ok);
    assert!(matches!(run(r#"Safe == "a" \notin STRING"#), Outcome::InvariantViolated { .. }));
    let bad = r#"Print(ToString(1 \div x) \in STRING, Assert(FALSE, "later"))"#;
    let outcome = run(&format!("Safe == {bad}"));
    assert!(
        matches!(&outcome, Outcome::Error { message, .. } if message.contains("zero")),
        "{outcome:?}"
    );
    assert_eq!(run(&format!(r"Safe == x = 0 \/ {bad}")), Outcome::Ok);
}

fn run(definitions: &str) -> Outcome {
    let tla = format!(
        "---- MODULE Logging ----\nEXTENDS TLC, Integers\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\n{definitions}\n===="
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Safe\nCHECK_DEADLOCK FALSE\n";
    let result = migrate_str(&tla, Some(cfg), &MigrateOptions::default()).unwrap();
    let program = spock_types::load("logging.spock", &result.code, None)
        .unwrap_or_else(|d| panic!("{d:?}\n{}", result.code));
    check(&program, &Options { workers: 1, ..Options::exact() }).outcome
}

#[test]
fn demanded_print_arguments_are_evaluated() {
    for defs in [
        r"Safe == Print(1 \div x, TRUE)",
        r"Safe == PrintT(1 \div x)",
        r"Safe == Print((1 \div x) \in Int, TRUE)",
        "Log(y) == Print(<<y>>, TRUE)\nSafe == Log(1 \\div x)",
    ] {
        let outcome = run(defs);
        assert!(
            matches!(&outcome, Outcome::Error { message, .. } if message.contains("zero")),
            "{defs}: {outcome:?}"
        );
    }
}

#[test]
fn print_preserves_short_circuiting_and_returns_the_second_argument() {
    assert_eq!(run(r"Safe == x = 0 \/ Print(1 \div x, FALSE)"), Outcome::Ok);
    assert_eq!(run(r"Safe == Print(IF x = 0 THEN 1 ELSE 1 \div x, TRUE)"), Outcome::Ok);
    assert!(matches!(run("Safe == Print(x, x # 0)"), Outcome::InvariantViolated { .. }));
}

#[test]
fn print_rejects_an_unbounded_argument_and_demands_assert_only_on_the_taken_path() {
    let tla = "---- MODULE Logging ----\nEXTENDS TLC, Integers\nVARIABLE x\nInit == x = 0 /\\ Print(Nat, TRUE)\nNext == UNCHANGED x\n====";
    let result =
        migrate_str(tla, Some("INIT Init\nNEXT Next\n"), &MigrateOptions::default()).unwrap();
    assert!(
        result.typecheck_errors.iter().any(|e| e.contains("Print") && e.contains("Nat")),
        "{result:?}"
    );
    assert!(spock_types::load("logging.spock", &result.code, None).is_err());
    // Spock has a demanded translation for Assert. The failed assertion
    // must remain observable, and a short-circuited assertion must stay lazy.
    assert!(matches!(run(r#"Safe == Print(Assert(FALSE, "error"), TRUE)"#), Outcome::Error { .. }));
    assert_eq!(run(r#"Safe == x = 0 \/ Print(Assert(FALSE, "error"), TRUE)"#), Outcome::Ok);
}

#[test]
fn helpers_preserve_demand_at_the_call_site() {
    for defs in [
        "Log(v) == PrintT(v)\nSafe == Log((1 \\div x) \\in Int)",
        "Log(v) == Print(v, TRUE)\nOuter(v) == Log(v)\nSafe == Outer((1 \\div x) \\in Int)",
        "Bad == (1 \\div x) \\in Int\nSafe == Print(Bad, TRUE)",
        "Bad(v) == (1 \\div v) \\in Int\nSafe == Print(Bad(x), TRUE)",
    ] {
        let outcome = run(defs);
        assert!(
            matches!(&outcome, Outcome::Error { message, .. } if message.contains("zero")),
            "{defs}: {outcome:?}"
        );
    }
    assert_eq!(
        run("Log(c, v) == IF c THEN Print(v, TRUE) ELSE TRUE\nSafe == Log(x > 0, 1 \\div x)"),
        Outcome::Ok
    );
}

#[test]
fn a_printed_helper_uses_the_configured_definition() {
    let tla = r#"---- MODULE Logging ----
EXTENDS TLC, Integers
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Value == 1
Replacement == 1 \div x
Safe == Print(Value, TRUE)
===="#;
    let cfg = "INIT Init\nNEXT Next\nCONSTANT Value <- Replacement\nINVARIANT Safe\n";
    let result = migrate_str(tla, Some(cfg), &MigrateOptions::default()).unwrap();
    let program = spock_types::load("logging.spock", &result.code, None)
        .unwrap_or_else(|d| panic!("{d:?}\n{}", result.code));
    let report = check(&program, &Options { workers: 1, ..Options::exact() });
    assert!(
        matches!(&report.outcome, Outcome::Error { message, .. } if message.contains("zero")),
        "{report:?}\n{}",
        result.code
    );
}

#[test]
fn initial_disjunctions_stop_generating_states_after_all_bindings() {
    let source = r#"---- MODULE Logging ----
EXTENDS TLC, Integers
VARIABLE x
Init == BODY
Next == UNCHANGED x
===="#;
    for (body, counts) in [
        (r#"x = 0 /\ (x = 0 \/ Print(Assert(FALSE, "error"), TRUE))"#, Some((1, 2))),
        (r"x = 0 /\ (x = 1 \/ Print(1 \div x, TRUE))", None),
        (r"x \in {0,1} /\ (x \in {0,1} \/ Print(1 \div x, FALSE))", Some((2, 4))),
        (r"(x = 0 \/ x = 1) /\ (x \in {0,1} \/ Print(1 \div x, FALSE))", Some((2, 4))),
        (r"x = 0 /\ (x = 0 \/ x = 0)", Some((1, 2))),
        (r"x = 0 \/ x = 0", Some((1, 3))),
    ] {
        for optimize in [true, false] {
            let opts = MigrateOptions { optimize, ..Default::default() };
            let r =
                migrate_str(&source.replace("BODY", body), Some("INIT Init\nNEXT Next\n"), &opts)
                    .unwrap();
            assert!(r.typecheck_errors.is_empty(), "{:?}\n{}", r.typecheck_errors, r.code);
            let p = spock_types::load("logging.spock", &r.code, None).unwrap();
            let report = check(&p, &Options { workers: 1, ..Options::exact() });
            assert!(report.unchecked.is_empty());
            if let Some(counts) = counts {
                assert_eq!(report.outcome, Outcome::Ok, "{body}\n{}", r.code);
                assert_eq!((report.distinct, report.generated), counts, "{body}\n{}", r.code);
            } else {
                assert!(
                    matches!(report.outcome, Outcome::Error { ref message, .. } if message.contains("zero")),
                    "{body}: {report:?}"
                );
            }
        }
    }
}
