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
    let cfg =
        "INIT Init\nNEXT Next\nCONSTANTS Nodes = {n1, n2}\nINVARIANT Good\nCHECK_DEADLOCK FALSE\n";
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
    let cfg =
        "INIT Init\nNEXT Next\nCONSTANTS Nodes = {n1, n2}\nINVARIANT Good\nCHECK_DEADLOCK FALSE\n";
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
    let cfg =
        "INIT Init\nNEXT Next\nCONSTANTS Nodes = {n1, n2}\nINVARIANT Good\nCHECK_DEADLOCK FALSE\n";
    for optimize in [true, false] {
        let out = migrate_check(source, cfg, optimize);
        assert!(out.code.contains("struct"), "{}", out.code);
        check_states(&out.code, Some(4));
    }
}

#[test]
fn an_untagged_record_that_really_lands_in_the_set_stays_a_sum() {
    // T1 / UntaggedProducer / UntaggedMember: a message set receives two
    // tagged shapes and an untagged record. Dropping the untagged shape from
    // the enum would leave it a plain struct while the state variable is
    // typed by the enum, so the whole component has to stay a structural sum.
    let source = r#"---- MODULE UntaggedProducer ----
EXTENDS Naturals
CONSTANTS Nodes
VARIABLES msgs
Vote(src) == [type |-> "vote", src |-> src]
App(src, dst) == [type |-> "append", src |-> src, dst |-> dst]
Probe == [prevLogIndex |-> 0, prevLogTerm |-> 0]
Init == msgs = {}
Next == \E n \in Nodes :
          \/ msgs' = msgs \cup {Vote(n)}
          \/ msgs' = msgs \cup {App(n, n)}
          \/ msgs' = msgs \cup {Probe}
Good == Cardinality(msgs) <= 5
===="#;
    let cfg =
        "INIT Init\nNEXT Next\nCONSTANTS Nodes = {n1, n2}\nINVARIANT Good\nCHECK_DEADLOCK FALSE\n";
    for optimize in [true, false] {
        let out = migrate_check(source, cfg, optimize);
        assert!(out.typecheck_errors.is_empty(), "{:?}\n{}", out.typecheck_errors, out.code);
        assert!(!out.code.contains("type Msg"), "{}", out.code);
        check_states(&out.code, Some(32));
    }
}

#[test]
fn a_reused_tag_keeps_the_whole_component_in_a_sum() {
    // Two shapes share `type = "delta"` with different payloads and a third
    // has `type = "other"`. Only the two `delta` shapes can join an enum, so
    // dropping the third would split the carrier; the component stays a sum.
    let source = r#"---- MODULE TagReuse ----
EXTENDS Naturals, Sequences
CONSTANTS Nodes
VARIABLES msgs
A(src) == [type |-> "delta", src |-> src, added |-> 1]
B(src) == [type |-> "delta", src |-> src, removed |-> 2]
C(src) == [type |-> "other", src |-> src, n |-> 3]
Init == msgs = {}
Next == \E n \in Nodes :
          \/ msgs' = msgs \cup {A(n)}
          \/ msgs' = msgs \cup {B(n)}
          \/ msgs' = msgs \cup {C(n)}
Good == \A m \in msgs : m.type \in {"delta", "other"}
===="#;
    let cfg =
        "INIT Init\nNEXT Next\nCONSTANTS Nodes = {n1, n2}\nINVARIANT Good\nCHECK_DEADLOCK FALSE\n";
    for optimize in [true, false] {
        let out = migrate_check(source, cfg, optimize);
        assert!(!out.code.contains("type Msg"), "{}", out.code);
        assert!(out.typecheck_errors.is_empty(), "{:?}\n{}", out.typecheck_errors, out.code);
        check_states(&out.code, Some(64));
    }
}

#[test]
fn an_untagged_member_reaches_the_structural_sum_too() {
    // The same carrier with an untagged member that does land in the set, and
    // an invariant that is actually violated at depth 4. The baseline reaches
    // 17 distinct states with the structural sum, so the tagged enum must not
    // replace it.
    let source = r#"---- MODULE UntaggedMember ----
EXTENDS Naturals, Sequences, FiniteSets
CONSTANTS Nodes
VARIABLES msgs
Vote(src) == [type |-> "vote", src |-> src]
App(src, dst) == [type |-> "append", src |-> src, dst |-> dst]
Probe == [prevLogIndex |-> 0, prevLogTerm |-> 0]
Init == msgs = {}
Next == \E n \in Nodes :
          \/ msgs' = msgs \cup {Vote(n)}
          \/ msgs' = msgs \cup {App(n, n)}
          \/ msgs' = msgs \cup {Probe}
Good == Cardinality(msgs) <= 2
===="#;
    let cfg =
        "INIT Init\nNEXT Next\nCONSTANTS Nodes = {n1, n2}\nINVARIANT Good\nCHECK_DEADLOCK FALSE\n";
    for optimize in [true, false] {
        let out = migrate_check(source, cfg, optimize);
        assert!(out.typecheck_errors.is_empty(), "{:?}\n{}", out.typecheck_errors, out.code);
        assert!(out.code.contains("type DataMsgVal"), "{}", out.code);
        let program = spock_types::load("carrier.spock", &out.code, None).unwrap();
        let report = check(&program, &Options { workers: 1, ..Options::exact() });
        assert!(matches!(report.outcome, Outcome::InvariantViolated { .. }), "{report:?}");
        assert_eq!(report.distinct, 17, "{report:?}");
    }
}
