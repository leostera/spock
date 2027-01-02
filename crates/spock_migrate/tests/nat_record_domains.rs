//! A record domain containing Nat may be tested, but not enumerated.
use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

const CFG: &str =
    "CONSTANT None = None\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
const OPTIONAL: &str = r"A == [n: Nat, id: {1}] \cup {None}";
const MESSAGES: &str = r"Request == [k: BOOLEAN]
Response == [n: Nat \cup {-1}, id: {1}]
A == Request \cup Response";

fn model(domains: &str, init: &str, inv: &str) -> String {
    format!(
        r"---- MODULE RecordDomains ----
EXTENDS Integers, Sequences, FiniteSets
CONSTANT None
VARIABLE x
{domains}
Init == {init}
Next == UNCHANGED x
Inv == {inv}
===="
    )
}

fn verify(domains: &str, value: &str, inv: &str, valid: bool) {
    let src = model(domains, &format!("x = {value}"), inv);
    for optimize in [true, false] {
        let opts = MigrateOptions { optimize, ..Default::default() };
        let out = migrate_str(&src, Some(CFG), &opts).unwrap();
        assert!(out.typecheck_errors.is_empty(), "{src}\n{out:?}");
        assert!(out.diagnostics.is_empty(), "{src}\n{out:?}");
        let p = spock_types::load("domain.spock", &out.code, None).unwrap();
        let report = check(&p, &Options { workers: 1, ..Options::exact() });
        assert!(report.unchecked.is_empty(), "{report:?}");
        if valid {
            assert_eq!(report.outcome, Outcome::Ok, "{src}\n{}", out.code);
            assert_eq!(report.distinct, 1);
        } else {
            assert!(
                matches!(report.outcome, Outcome::InvariantViolated { .. }),
                "{src}\n{}\n{report:?}",
                out.code
            );
        }
    }
}

#[test]
fn sentinel_and_finite_field_are_both_checked() {
    for (value, valid) in
        [("None", true), ("[n |-> 100000, id |-> 1]", true), ("[n |-> 100000, id |-> 2]", false)]
    {
        verify(OPTIONAL, value, r"x \in A", valid);
        verify(OPTIONAL, value, r"x \notin A", !valid);
    }
}

#[test]
fn quantifier_checks_complete_arms_and_shifted_boundary() {
    for (value, valid) in [
        ("{[k |-> TRUE]}", true),
        ("{[n |-> -1, id |-> 1]}", true),
        ("{[n |-> -2, id |-> 1]}", false),
        ("{[n |-> 100000, id |-> 2]}", false),
        ("{[other |-> 1]}", false),
    ] {
        verify(MESSAGES, value, r"\A v \in x: v \in A", valid);
    }
}

#[test]
fn nested_record_map_and_sequence_keep_their_domains() {
    let nested = r"B == [n: Nat]
A == [slot: B \cup {None}]";
    verify(nested, "[slot |-> None]", r"x \in A", true);
    verify(nested, "[slot |-> [n |-> 23]]", r"x \notin A", false);
    let map = r"[i \in 1..2 |-> [n |-> 100000, id |-> 1]]";
    verify(OPTIONAL, map, r"x \in [1..2 -> A]", true);
    verify(OPTIONAL, map, r"x \in [1..3 -> A]", false);
    let seq = r"A == [n: Nat] \cup [k: BOOLEAN]";
    verify(seq, "<<[n |-> 20]>>", r"x \in Seq(A)", true);
    verify(seq, "<<[n |-> 20]>>", r"x \notin Seq(A)", false);
}

#[test]
fn actual_choices_and_cardinality_still_demand_enumeration() {
    for src in [
        model(OPTIONAL, r"x \in A", r"x \in A"),
        model(OPTIONAL, "x = None", r"x \in A /\ Cardinality(A) > 0"),
        model(OPTIONAL, "x = None", r"\A n \in Nat: n >= 0"),
    ] {
        for optimize in [true, false] {
            let opts = MigrateOptions { optimize, ..Default::default() };
            let out = migrate_str(&src, Some(CFG), &opts).unwrap();
            assert!(
                out.typecheck_errors
                    .iter()
                    .any(|e| e.contains("enumerating Nat requires a finite override")),
                "{src}\n{out:?}"
            );
        }
    }
}

#[test]
fn shared_named_union_in_sequence_invariant_keeps_its_type() {
    let src = r#"---- MODULE SharedSeq ----
EXTENDS Integers, Sequences
VARIABLE msgs, chan
Messages ==
    [type: {"a"}, ts: Nat]
    \cup
    [type: {"b"}, ts: Nat]
Init == /\ msgs = << >>
        /\ chan = << >>
Next == UNCHANGED <<msgs, chan>>
TypeOK ==
    /\ msgs \in Seq(Messages)
    /\ chan \in Seq(Messages)
===="#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n";
    for optimize in [true, false] {
        let opts = MigrateOptions { optimize, ..Default::default() };
        let out = migrate_str(src, Some(cfg), &opts).unwrap();
        assert!(out.typecheck_errors.is_empty(), "{}\n{out:?}", out.code);
        assert!(out.code.contains("chan: Seq<Messages>"), "{}", out.code);
        assert!(!out.code.contains("type Chan"), "{}", out.code);
        let p = spock_types::load("shared_seq.spock", &out.code, None).unwrap();
        let report = check(&p, &Options { workers: 1, ..Options::exact() });
        assert!(report.unchecked.is_empty(), "{report:?}");
        assert_eq!(report.outcome, Outcome::Ok, "{}", out.code);
    }
}

#[test]
fn shared_union_with_sentinel_in_container_keeps_its_alternatives() {
    // `A` is referenced twice, so it is shared. Its `None` arm is not a record,
    // so staying named would need a helper that enumerates `Nat`.
    let map = r"x \in [1..2 -> A] /\ x \notin [1..3 -> A]";
    verify(OPTIONAL, r"[i \in 1..2 |-> [n |-> 100000, id |-> 1]]", map, true);
    verify(OPTIONAL, r"[i \in 1..2 |-> None]", map, true);
    verify(OPTIONAL, r"[i \in 1..2 |-> [n |-> 100000, id |-> 2]]", map, false);
    let seq = r"x \in Seq(A) /\ Len(x) <= 2 /\ x \in Seq(A)";
    verify(OPTIONAL, r"<<[n |-> 100000, id |-> 1]>>", seq, true);
    verify(OPTIONAL, r"<<[n |-> 100000, id |-> 2]>>", seq, false);
}
