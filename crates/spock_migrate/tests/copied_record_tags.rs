//! Copying a record tag does not copy its other fields.
use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

// Reduced from CollapseRollbacks. The first row keeps the "write" label
// when rebuilt, but the assignment deliberately omits start_ts.
const MODEL: &str = r#"---- MODULE Layers ----
EXTENDS Naturals, Sequences
VARIABLE history, changed
TypeInvariant == history \in Seq([ts : Nat, type : {"write"}, start_ts : Nat, deleted : BOOLEAN] \cup
                                  [ts : Nat, type : {"rollback"}, deleted : BOOLEAN])
Copy(h) == [i \in 1..Len(h) |-> [ts |-> h[i].ts, type |-> h[i].type, deleted |-> TRUE]]
Init == /\ history = <<[ts |-> 4, type |-> "write", start_ts |-> 3, deleted |-> FALSE],
                       [ts |-> 1, type |-> "rollback", deleted |-> FALSE]>>
        /\ changed = FALSE
Next == ~changed /\ history' = Copy(history) /\ changed' = TRUE
Keep == /\ history[1].type = "write" /\ history[2].type = "rollback"
        /\ history[1].ts = 4 /\ history[1].deleted = changed
        /\ (~changed => history[1].start_ts = 3)
        /\ (changed => DOMAIN history[1] = {"ts", "type", "deleted"})
Demand == history[1].start_ts = 3
===="#;

#[test]
fn copied_tag_preserves_values_and_exact_record_domain() {
    for optimize in [true, false] {
        for property in ["Keep", "TypeInvariant", "Demand"] {
            let cfg = format!("INIT Init\nNEXT Next\nINVARIANT {property}\nCHECK_DEADLOCK FALSE\n");
            let options = MigrateOptions { optimize, ..Default::default() };
            let out = migrate_str(MODEL, Some(&cfg), &options).unwrap();
            assert!(out.diagnostics.is_empty(), "{:?}", out.diagnostics);
            assert!(out.typecheck_errors.is_empty(), "{:?}\n{}", out.typecheck_errors, out.code);
            let p = spock_types::load("layers.spock", &out.code, None).unwrap();
            let report = check(&p, &Options { workers: 1, ..Options::exact() });
            assert!(report.unchecked.is_empty(), "{report:?}");
            match property {
                "Keep" => {
                    assert_eq!(report.outcome, Outcome::Ok, "{}", out.code);
                    assert_eq!((report.distinct, report.generated, report.depth), (2, 2, 2));
                }
                "TypeInvariant" => assert!(
                    matches!(report.outcome, Outcome::InvariantViolated { ref trace, .. } if trace.len() == 2),
                    "{report:?}"
                ),
                _ => assert!(matches!(report.outcome, Outcome::Error { .. }), "{report:?}"),
            }
        }
    }
}
