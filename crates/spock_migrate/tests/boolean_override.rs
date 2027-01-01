use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

const SOURCE: &str = r"---- MODULE Toggle ----
CONSTANT Flag
VARIABLE b
Init == b = Flag
Next == UNCHANGED b
Enabled == b
====";

#[test]
fn nullary_boolean_overrides_keep_both_truth_values() {
    for optimize in [true, false] {
        for flag in ["TRUE", "FALSE"] {
            let cfg = format!("CONSTANT Flag <- {flag}\nINIT Init NEXT Next INVARIANT Enabled");
            let m =
                migrate_str(SOURCE, Some(&cfg), &MigrateOptions { optimize, ..Default::default() })
                    .unwrap();
            assert!(m.typecheck_errors.is_empty(), "{:?}\n{}", m.typecheck_errors, m.code);
            assert!(m.diagnostics.is_empty());
            let program = spock_types::load("toggle.spock", &m.code, None).unwrap();
            let r = check(&program, &Options { workers: 1, ..Options::exact() });
            assert!(r.unchecked.is_empty());
            match r.outcome {
                Outcome::Ok if flag == "TRUE" => assert_eq!(r.distinct, 1),
                Outcome::InvariantViolated { trace, .. } if flag == "FALSE" => {
                    assert_eq!(trace.len(), 1)
                }
                other => panic!("{other:?}"),
            }
        }
    }
}

fn outcome(code: &str) -> Outcome {
    let program = spock_types::load("toggle.spock", code, None).unwrap();
    let r = check(&program, &Options { workers: 1, ..Options::exact() });
    assert!(r.unchecked.is_empty(), "{:?}", r.unchecked);
    r.outcome
}

#[test]
fn boolean_override_replaces_parameterized_calls_without_evaluating_arguments() {
    let src = r"---- MODULE Pick ----
EXTENDS Integers
CONSTANT Flag(_)
VARIABLE x
Init == x = 0
Next == x' = IF Flag(1 \div 0) THEN 1 ELSE 2
Inv == x \in {0, 1}
====";
    for flag in ["TRUE", "FALSE"] {
        let cfg = format!("CONSTANT Flag <- {flag}\nINIT Init NEXT Next INVARIANT Inv");
        let m = migrate_str(src, Some(&cfg), &MigrateOptions::default()).unwrap();
        assert!(m.typecheck_errors.is_empty(), "{:?}\n{}", m.typecheck_errors, m.code);
        let outcome = outcome(&m.code);
        if flag == "TRUE" {
            assert!(matches!(outcome, Outcome::Ok), "{outcome:?}");
        } else {
            assert!(matches!(outcome, Outcome::InvariantViolated { .. }), "{outcome:?}");
        }
    }
}

#[test]
fn boolean_override_disables_defined_actions() {
    let src = r"---- MODULE Store ----
EXTENDS Integers
VARIABLE x
Step(n) == /\ n > 0 /\ x' = n
Init == x = 0
Next == \/ x' = x \/ \E n \in {1, 2} : Step(n)
Inv == x \in {0, 1}
====";
    let enabled = migrate_str(
        src,
        Some("INIT Init NEXT Next INVARIANT Inv"),
        &MigrateOptions::default(),
    )
    .unwrap();
    assert!(matches!(outcome(&enabled.code), Outcome::InvariantViolated { .. }));
    let disabled = migrate_str(
        src,
        Some("CONSTANT Step <- FALSE\nINIT Init NEXT Next INVARIANT Inv"),
        &MigrateOptions::default(),
    )
    .unwrap();
    assert!(disabled.typecheck_errors.is_empty(), "{:?}", disabled.typecheck_errors);
    assert!(matches!(outcome(&disabled.code), Outcome::Ok));
}

#[test]
fn boolean_override_requires_a_declared_identifier() {
    let cfg = "CONSTANT Flag <- FALSE\nINIT Init NEXT Next";
    let src = SOURCE.replace("CONSTANT Flag\n", "");
    let err = migrate_str(&src, Some(cfg), &MigrateOptions::default()).err().unwrap();
    assert!(err.contains("unknown identifier Flag"), "{err}");
}

#[test]
fn boolean_override_does_not_hide_a_chain() {
    let src = SOURCE.replace("CONSTANT Flag", "CONSTANTS Flag, Other");
    for assignments in ["Flag <- FALSE Other <- Flag", "Other <- Flag Flag <- FALSE"] {
        let cfg = format!("CONSTANTS {assignments}\nINIT Init NEXT Next");
        let err = migrate_str(&src, Some(&cfg), &MigrateOptions::default()).err().unwrap();
        assert!(err.contains("chained overrides"), "{err}");
    }
}
