//! Two record literals that fill the same field with different bare model
//! values must share one carrier: the field has a single type.
use spock_migrate::{MigrateOptions, migrate_str};

const SOURCE: &str = r#"---- MODULE FieldCarrier ----
EXTENDS Naturals, Sequences
CONSTANTS REQ, RES
VARIABLES msgs
MessageType ==
    [type: {REQ}, n: Nat]
        \union
    [type: {RES}, n: Nat, ok: Bool]
Send(m) == msgs' = Append(msgs, m)
Init == msgs = <<>>
Next == \/ Send([type |-> REQ, n |-> 1])
        \/ Send([type |-> RES, n |-> 2, ok |-> TRUE])
Spec == Init /\ [][Next]_msgs
TypeOK == \A i \in 1..Len(msgs) : msgs[i] \in MessageType
===="#;
const CFG: &str = "SPECIFICATION Spec\nCONSTANTS\n  REQ = REQ\n  RES = RES\nINVARIANT TypeOK\n";

#[test]
fn model_values_in_one_record_field_share_a_carrier() {
    for optimize in [true, false] {
        let out =
            migrate_str(SOURCE, Some(CFG), &MigrateOptions { optimize, ..Default::default() })
                .unwrap();
        let carriers: Vec<&str> =
            out.code.lines().filter(|l| l.starts_with("type ModelVal")).collect();
        assert_eq!(carriers.len(), 1, "{:?}\n{}", carriers, out.code);
        assert!(out.code.contains("req_atom"), "{}", out.code);
        assert!(out.code.contains("res_atom"), "{}", out.code);
    }
}
