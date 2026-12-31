//! An absent vote and an absent payload are distinct configured values.
use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

const SOURCE: &str = r"---- MODULE Choices ----
EXTENDS Integers
CONSTANT Values
NoValue == CHOOSE x:x \notin Values
None == CHOOSE x:x \notin Nat
VARIABLE r
Conf == [flag: BOOLEAN]
Entry == [data: Values \cup {NoValue} \cup Conf, vote: Nat \cup {None}]
Init == r = [data |-> NoValue, vote |-> None]
Next == UNCHANGED r
Valid == r \in Entry
Kept == r.data = NoValue /\ r.vote = None
Broken == r.data # NoValue
====";

const CFG: &str = "CONSTANTS Values = {1,2}
NoValue = NoValue
None = None
INIT Init
NEXT Next
INVARIANTS Valid Kept";

#[test]
fn a_sum_payload_does_not_alias_an_optional_field() {
    for optimize in [true, false] {
        for (source, cfg, failed) in [
            (SOURCE.to_owned(), CFG.to_owned(), None),
            (SOURCE.to_owned(), CFG.replace("Kept", "Broken"), Some("broken")),
            (SOURCE.replace("vote |-> None", "vote |-> 1"), CFG.to_owned(), Some("kept")),
            (SOURCE.replace("data |-> NoValue", "data |-> 1"), CFG.replace(" Kept", ""), None),
        ] {
            let opts = MigrateOptions { optimize, ..Default::default() };
            let out = migrate_str(&source, Some(&cfg), &opts).unwrap();
            assert!(out.typecheck_errors.is_empty(), "{:?}\n{}", out.typecheck_errors, out.code);
            assert!(out.diagnostics.is_empty(), "{:?}", out.diagnostics);
            let p = spock_types::load("choice.spock", &out.code, None).unwrap();
            let report = check(&p, &Options { workers: 1, ..Options::exact() });
            assert!(report.unchecked.is_empty());
            assert_eq!(report.distinct, 1);
            if let Some(target) = failed {
                assert!(
                    matches!(&report.outcome, Outcome::InvariantViolated{name,trace} if name.ends_with(target) && trace.len()==1),
                    "{report:?}"
                );
            } else {
                assert_eq!(report.outcome, Outcome::Ok);
                assert_eq!(report.generated, 2);
            }
        }
    }
}

#[test]
fn only_an_unmatched_integer_reaches_the_record_check() {
    for optimize in [true, false] {
        for value in ["3", "[flag |-> TRUE]"] {
            let source = SOURCE.replace("data |-> NoValue", &format!("data |-> {value}"));
            let opts = MigrateOptions { optimize, ..Default::default() };
            let out = migrate_str(&source, Some(&CFG.replace(" Kept", "")), &opts).unwrap();
            assert!(out.typecheck_errors.is_empty(), "{:?}\n{}", out.typecheck_errors, out.code);
            let p = spock_types::load("choice.spock", &out.code, None).unwrap();
            let report = check(&p, &Options { workers: 1, ..Options::exact() });
            assert!(matches!(report.outcome, Outcome::Error { .. }), "{report:?}");
            assert!(!report.outcome.is_engine_failure());
        }
    }
}
