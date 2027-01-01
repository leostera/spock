//! `r["field"]` reads the same field as `r.field`. A string index seen
//! before the record literal must not force the record into a string map.
use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

const SOURCE: &str = r#"---- MODULE StringIndex ----
EXTENDS Integers, Sequences
CONSTANTS Node, TxId
VARIABLES snapshots
Init == snapshots = [n \in Node |-> [t \in TxId |-> [active |-> FALSE]]]
Active(n) == {t \in TxId : snapshots[n][t]["active"]}
Start(n, t) ==
  /\ t \notin Active(n)
  /\ snapshots' = [snapshots EXCEPT ![n][t] = [active |-> TRUE]]
Next == \E n \in Node : \E t \in TxId : Start(n, t)
Good == \A n \in Node : TRUE
===="#;

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Good\nCHECK_DEADLOCK FALSE\nCONSTANT Node = {n1, n2}\nTxId = {t1, t2}\n";

#[test]
fn string_indexed_record_fields_keep_their_record_layout() {
    for optimize in [true, false] {
        let out =
            migrate_str(SOURCE, Some(CFG), &MigrateOptions { optimize, ..Default::default() })
                .unwrap();
        assert!(out.typecheck_errors.is_empty(), "{:?}\n{}", out.typecheck_errors, out.code);
        assert!(
            out.code.contains("snapshots: Map<Node, Map<TxId, Rec1>>"),
            "expected nested record layout:\n{}",
            out.code
        );
        let program = spock_types::load("string_index.spock", &out.code, None).unwrap();
        let report = check(&program, &Options { workers: 1, ..Options::exact() });
        // Once every transaction is active no Start is enabled.
        assert!(
            matches!(report.outcome, Outcome::Ok | Outcome::Deadlock { .. }),
            "{report:?}\n{}",
            out.code
        );
        // Any subset of the 4 transactions may be active.
        assert_eq!(report.distinct, 16, "{}", out.code);
    }
}
