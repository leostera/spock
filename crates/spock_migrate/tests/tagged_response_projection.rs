//! Inlining a tagged response must preserve the demand for its fields.
use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

const SOURCE: &str = r#"---- MODULE Inline ----
EXTENDS Integers, TLC
VARIABLE v
Replies == [type : {"ok"}, n : Nat] \cup [type : {"busy"}, key : Nat]
Read(r) == /\ Assert(r.type = "busy", "wrong response")
           /\ IF v = 0 THEN v' = 1 ELSE v' = IF r.extra = "x" THEN 2 ELSE 3
Init == v = 0
Next == TRUE /\ Read([type |-> "busy", key |-> 3])
Keep == v \in 0..1
===="#;
const CFG: &str = r#"INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
INVARIANT Keep"#;

#[test]
fn only_a_demanded_missing_field_fails() {
    for optimize in [true, false] {
        for (source, exit_code, distinct) in [
            (SOURCE.replace("v = 0 THEN", "v <= 1 THEN"), 0, 2),
            (SOURCE.to_owned(), 150, 2),
            (SOURCE.replace("r.extra = \"x\"", "r.key = 3"), 12, 3),
        ] {
            let opts = MigrateOptions { optimize, ..Default::default() };
            let out = migrate_str(&source, Some(CFG), &opts).unwrap();
            assert!(out.typecheck_errors.is_empty(), "{:?}\n{}", out.typecheck_errors, out.code);
            assert!(out.diagnostics.is_empty(), "{:?}", out.diagnostics);
            let p = spock_types::load("example.spock", &out.code, None).unwrap();
            let report = check(&p, &Options { workers: 1, ..Options::exact() });
            assert!(report.unchecked.is_empty());
            assert_eq!(report.distinct, distinct);
            assert_eq!(report.outcome.exit_code(), exit_code, "{report:?}");
            if let Outcome::Error { trace, .. } = &report.outcome {
                assert!(!report.outcome.is_engine_failure());
                assert_eq!(trace.len(), 2);
            }
        }
    }
}
