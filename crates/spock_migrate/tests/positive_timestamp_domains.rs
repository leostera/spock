//! Timestamp domains are tested by membership without enumerating Nat.
use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

const SOURCE: &str = r#"---- MODULE Timestamps ----
EXTENDS Integers
Positive == Nat \ {0}
None == 0
Value == Positive \cup {None}
VARIABLE stamp
Init == stamp = 0
Next == /\ stamp = 0 /\ stamp' = 1
Good == /\ stamp \in Value /\ (stamp \in Positive) = (stamp = 1)
        /\ -1 \notin Value /\ -1 \notin Positive
        /\ [tag |-> "set", ts |-> stamp] \in [tag : {"set"}, ts : Value]
Broken == stamp \in Positive
===="#;
const CFG: &str = r#"INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
INVARIANT Good"#;

#[test]
fn zero_must_be_explicitly_restored() {
    for optimize in [true, false] {
        for (source, cfg, valid) in [
            (SOURCE.to_owned(), CFG.to_owned(), true),
            (SOURCE.to_owned(), CFG.replace("Good", "Broken"), false),
            (SOURCE.replace("None == 0", "None == 1"), CFG.to_owned(), false),
        ] {
            let opts = MigrateOptions { optimize, ..Default::default() };
            let out = migrate_str(&source, Some(&cfg), &opts).unwrap();
            assert!(out.typecheck_errors.is_empty(), "{:?}\n{}", out.typecheck_errors, out.code);
            assert!(out.diagnostics.is_empty(), "{:?}", out.diagnostics);
            let p = spock_types::load("example.spock", &out.code, None).unwrap();
            let report = check(&p, &Options { workers: 1, ..Options::exact() });
            assert!(report.unchecked.is_empty());
            if valid {
                assert_eq!(report.outcome, Outcome::Ok);
                assert_eq!((report.distinct, report.generated), (2, 2));
            } else {
                assert!(matches!(report.outcome, Outcome::InvariantViolated { .. }), "{report:?}");
            }
        }
    }
}

#[test]
fn enumerating_a_named_interval_still_needs_a_bound() {
    let source = SOURCE.replace("stamp = 0", "stamp \\in Positive");
    let out = migrate_str(&source, Some(CFG), &MigrateOptions::default()).unwrap();
    assert!(
        out.typecheck_errors
            .iter()
            .any(|m| m.contains("enumerating Nat requires a finite override")),
        "{out:?}"
    );
}
