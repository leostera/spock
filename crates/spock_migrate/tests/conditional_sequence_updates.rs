//! A conditional sequence update keeps the original TLA+ indexing.
use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

const SOURCE: &str = r#"---- MODULE Rewrite ----
EXTENDS Integers, Sequences
VARIABLE log, changed
Flip(q, enabled) ==
    LET result == IF enabled
                  THEN [i \in 1..Len(q) |-> [q[i] EXCEPT !.synced = TRUE]]
                  ELSE q
    IN result[1].synced
Init == /\ log = <<[synced |-> FALSE]>> /\ changed = FALSE
Next == /\ ~changed /\ changed' = TRUE /\ UNCHANGED log
Works == Flip(log, changed) = changed
Broken == ~Flip(log, changed)
===="#;

#[test]
fn conditional_sequence_updates_use_one_based_domains_only() {
    for optimize in [true, false] {
        let options = MigrateOptions { optimize, ..Default::default() };
        for property in ["Works", "Broken"] {
            let cfg = format!("INIT Init\nNEXT Next\nINVARIANT {property}\nCHECK_DEADLOCK FALSE");
            let out = migrate_str(SOURCE, Some(&cfg), &options).unwrap();
            assert!(out.diagnostics.is_empty(), "{:?}", out.diagnostics);
            assert!(out.typecheck_errors.is_empty(), "{:?}\n{}", out.typecheck_errors, out.code);
            let p = spock_types::load("rewrite.spock", &out.code, None).unwrap();
            let report = check(&p, &Options { workers: 1, ..Options::exact() });
            assert!(report.unchecked.is_empty(), "{report:?}");
            if property == "Works" {
                assert_eq!(report.outcome, Outcome::Ok, "{}", out.code);
                assert_eq!((report.distinct, report.generated, report.depth), (2, 2, 2));
            } else {
                assert!(
                    matches!(report.outcome, Outcome::InvariantViolated { ref trace, .. } if trace.len() == 2),
                    "{report:?}"
                );
            }
        }
        // Log[1] is absent after this change. Do not shift an arbitrary
        // integer map into a sequence and accept a false invariant.
        let shifted = SOURCE.replace("1..Len(q)", "2..Len(q)");
        let cfg = "INIT Init\nNEXT Next\nINVARIANT Works\nCHECK_DEADLOCK FALSE";
        let out = migrate_str(&shifted, Some(cfg), &options).unwrap();
        if out.typecheck_errors.is_empty() {
            let p = spock_types::load("shifted.spock", &out.code, None).unwrap();
            let report = check(&p, &Options { workers: 1, ..Options::exact() });
            assert!(matches!(report.outcome, Outcome::Error { .. }), "{report:?}");
        }
    }
}
