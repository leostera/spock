//! A message set may receive several tagged record shapes plus a helper
//! record with no tag at all. The carrier must be chosen once: every tagged
//! producer has to agree on it, and the untagged helper must stay a plain
//! struct instead of blocking the enum or competing for the same records.
use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

const CARRIER: &str = r#"---- MODULE Carrier ----
EXTENDS Naturals, Sequences
CONSTANTS Nodes
VARIABLES msgs, seen, log
Init == /\ msgs = {}
        /\ seen = [n \in Nodes |-> 0]
        /\ log = [n \in Nodes |-> <<1>>]
VoteFact(src) == [type |-> "vote", src |-> src, term |-> 1]
AppendFact(src, dst) == [type |-> "append", src |-> src, dst |-> dst, term |-> 2, entries |-> <<1>>]
GrantFact(src, dst) == [type |-> "grant", src |-> src, dst |-> dst]
AckFact(src, dst) == [type |-> "ack", src |-> src, dst |-> dst, index |-> seen[dst]]

\* A helper record with no tag field. It never lands in `msgs`, but the
\* same operator accepts it and a message, so their shapes clash while the
\* carrier for `msgs` is still undecided.
PrevOk(m) == m.type = "append" => m.prevLogIndex >= 0
PrevOkAny == \A m \in msgs : PrevOk(m) /\ PrevOk([prevLogIndex |-> 0, prevLogTerm |-> 0])

Bounded == Cardinality(msgs) < 2
Vote(src) == /\ Bounded
             /\ msgs' = msgs \cup {VoteFact(src)}
             /\ UNCHANGED <<seen, log>>
DoAppend(src, dst) == /\ Bounded
                     /\ seen[dst] < 1
                     /\ msgs' = msgs \cup {AppendFact(src, dst)}
                     /\ seen' = [seen EXCEPT ![dst] = seen[dst] + 1]
                     /\ log' = [log EXCEPT ![dst] = @ \o <<1>>]
Grant(src, dst) == /\ Bounded
                   /\ msgs' = msgs \cup {GrantFact(src, dst)}
                   /\ UNCHANGED <<seen, log>>
Ack(src, dst) == /\ Bounded
                 /\ msgs' = msgs \cup {AckFact(src, dst)}
                /\ UNCHANGED <<seen, log>>
Next == \E src \in Nodes : \/ Vote(src)
                           \/ \E dst \in Nodes : DoAppend(src, dst) \/ Grant(src, dst) \/ Ack(src, dst)
Good == /\ \A m \in msgs : m.type \in {"vote", "append", "grant", "ack"}
        /\ PrevOkAny
        /\ Cardinality(msgs) <= 2
===="#;

fn migrate_check(source: &str, cfg: &str, optimize: bool) -> spock_migrate::MigrateResult {
    let options = MigrateOptions { optimize, ..Default::default() };
    let out = migrate_str(source, Some(cfg), &options).unwrap();
    assert!(out.diagnostics.is_empty(), "{:?}\n{}", out.diagnostics, out.code);
    out
}

fn check_states(code: &str, expected: Option<u64>) {
    let program = spock_types::load("carrier.spock", code, None).unwrap();
    let report = check(&program, &Options { workers: 1, ..Options::exact() });
    assert!(report.unchecked.is_empty(), "{report:?}");
    assert!(matches!(report.outcome, Outcome::Ok), "{report:?}");
    if let Some(states) = expected {
        assert_eq!(report.distinct, states, "{report:?}");
    }
}

#[test]
fn tagged_producers_share_one_carrier_with_an_untagged_helper() {
    let cfg = "INIT Init\nNEXT Next\nCONSTANTS Nodes = {n1, n2}\nINVARIANT Good\nCHECK_DEADLOCK FALSE\n";
    for optimize in [true, false] {
        let out = migrate_check(CARRIER, cfg, optimize);
        let code = &out.code;
        // The shared helper still sees both shapes. That is the separate
        // heterogeneous-parameter axis, not the carrier choice: the only
        // residual error is the helper called with the untagged record.
        assert!(
            out.typecheck_errors.iter().all(|e| e == "expected `Msg`, found `Rec5`"),
            "{:?}",
            out.typecheck_errors
        );
        assert!(code.contains("prev_ok(Rec5 { prev_log_index: 0, prev_log_term: 0 })"), "{code}");
        // Exactly one message carrier: the structural fallback must not also
        // synthesize a competing sum for the same records.
        assert_eq!(code.matches("type Msg").count(), 1, "{code}");
        assert!(!code.contains("type DataMsgVal"), "{code}");
        // Every producer of a `msgs` element returns the carrier.
        for producer in ["vote_fact", "append_fact", "grant_fact", "ack_fact"] {
            let signature = code
                .lines()
                .find(|l| l.contains(&format!("fn {producer}(")))
                .unwrap_or_else(|| panic!("missing {producer} in\n{code}"));
            assert!(signature.trim_end().ends_with("-> Msg {"), "{signature}");
        }
        // The untagged helper stays a plain struct.
        assert!(code.contains("struct Rec5 {"), "{code}");
        assert_eq!(code.matches("struct Rec").count(), 1, "{code}");
    }
}

#[test]
fn a_configured_override_picks_the_tagged_carrier_once() {
    let cfg = "INIT Init\nNEXT Next\nCONSTANTS Nodes = {n1, n2}\nINVARIANT Good\nCHECK_DEADLOCK FALSE\n";
    let out = migrate_check(CARRIER, cfg, true);
    assert!(out.code.contains("Grant {"), "{}", out.code);
    assert!(out.code.contains("Ack {"), "{}", out.code);
    assert!(!out.code.contains("type DataMsgVal"), "{}", out.code);
}

#[test]
fn only_a_untagged_helper_does_not_block_the_enum() {
    // A single tagged shape plus an untagged helper record in the same clash
    // component cannot make an enum on its own (one variant), and must not
    // leave the helper as the carrier either.
    let source = r#"---- MODULE OneTag ----
EXTENDS Naturals
CONSTANTS Nodes
VARIABLES msgs
Init == msgs = {}
Fact(src) == [type |-> "fact", src |-> src]
Helper == [prevLogIndex |-> 0, prevLogTerm |-> 0]
Step == \E n \in Nodes : msgs' = msgs \cup {Fact(n)}
Next == Step
Good == \E h \in {Helper} : h.prevLogIndex = 0
===="#;
    let cfg = "INIT Init\nNEXT Next\nCONSTANTS Nodes = {n1, n2}\nINVARIANT Good\nCHECK_DEADLOCK FALSE\n";
    for optimize in [true, false] {
        let out = migrate_check(source, cfg, optimize);
        assert!(out.code.contains("struct"), "{}", out.code);
        check_states(&out.code, Some(4));
    }
}
