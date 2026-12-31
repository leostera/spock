//! Numeric bounds in a record shape are obligations only when checked.

use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

fn migrate_and_check(tla: &str, cfg: &str) -> (String, spock_engine::Report) {
    let run = |optimize| {
        let opts = MigrateOptions { optimize, ..Default::default() };
        let result = migrate_str(tla, Some(cfg), &opts).unwrap();
        assert!(
            result.typecheck_errors.is_empty(),
            "{:?}\n{}",
            result.typecheck_errors,
            result.code
        );
        let p = spock_types::load("records.spock", &result.code, None).unwrap();
        let report = check(&p, &Options { workers: 1, ..Options::exact() });
        assert!(report.unchecked.is_empty(), "{report:?}");
        (result.code, report)
    };
    let plain = run(false);
    let optimized = run(true);
    assert_eq!(
        plain.1.outcome.exit_code(),
        optimized.1.outcome.exit_code(),
        "{}\n{}",
        plain.0,
        optimized.0
    );
    assert_eq!(plain.1.distinct, optimized.1.distinct);
    assert_eq!(plain.1.depth, optimized.1.depth);
    optimized
}

#[test]
fn migrate_unchecked_union_of_record_sets_does_not_narrow_its_payload() {
    let tla = r#"
---- MODULE UncheckedInlineUnion ----
EXTENDS Naturals
VARIABLES msgs, n
vars == <<msgs, n>>
TypeOK == msgs \in SUBSET ([type : {"a"}, v : 1..2] \cup [type : {"b"}, w : {0}])
Init == msgs = {} /\ n = 1
Next == \/ n < 5 /\ n' = n + 1 /\ msgs' = msgs \cup {[type |-> "a", v |-> n]}
        \/ n = 5 /\ n' = 6 /\ msgs' = msgs \cup {[type |-> "b", w |-> n]}
Spec == Init /\ [][Next]_vars
====
"#;
    let (code, report) = migrate_and_check(tla, "SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\n");
    assert_eq!(report.outcome, Outcome::Ok, "{code}");
    assert_eq!((report.distinct, report.depth), (6, 6), "{code}");

    // Negative control: checked, the same `TypeOK` fails on `v = 3`.
    let cfg = "SPECIFICATION Spec\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n";
    let (checked_code, checked_report) = migrate_and_check(tla, cfg);
    assert!(
        matches!(checked_report.outcome, Outcome::InvariantViolated { .. }),
        "{:?}\n{checked_code}",
        checked_report.outcome
    );
}

#[test]
fn migrate_unchecked_type_ok_does_not_narrow_a_checked_ones_record() {
    let tla = r#"
---- MODULE SharedRecordShape ----
EXTENDS Integers, Sequences
VARIABLES x, y, n
vars == <<x, y, n>>
TypeOK == x \in [q : Seq(Int)]
TypeInvariant == y \in [q : Seq(1..2)]
Init == x = [q |-> <<>>] /\ y = [q |-> <<>>] /\ n = 0
Next == n < 3 /\ n' = n + 1 /\ x' = [q |-> Append(x.q, n + 5)] /\ y' = y
Spec == Init /\ [][Next]_vars
====
"#;
    let cfg = "SPECIFICATION Spec\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n";
    let (code, report) = migrate_and_check(tla, cfg);
    assert_eq!(report.outcome, Outcome::Ok, "{code}");
    assert_eq!((report.distinct, report.depth), (4, 4), "{code}");
}

#[test]
fn migrate_unchecked_record_sets_of_one_shape_are_one_struct() {
    let tla = r#"
---- MODULE SameRecordShape ----
EXTENDS Naturals
VARIABLES x, y, n
vars == <<x, y, n>>
TypeOK == /\ x \in [s : SUBSET (1..2)]
          /\ y \in [s : SUBSET (1..2)]
Init == x = [s |-> {}] /\ y = [s |-> {}] /\ n = 0
Next == n < 3 /\ n' = n + 1 /\ x' = y /\ y' = [s |-> {n}]
Spec == Init /\ [][Next]_vars
====
"#;
    let (code, report) = migrate_and_check(tla, "SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\n");
    assert_eq!(report.outcome, Outcome::Ok, "{code}");
    assert_eq!((report.distinct, report.depth), (4, 4), "{code}");
}

const COMPETING_RECORDS: &str = r#"
---- MODULE CompetingRecords ----
EXTENDS Integers, Sequences
VARIABLE x
vars == <<x>>
A == [q : Int]
B == [q : 1..2]
TypeOK == x \in DOMAIN_SET
Init == x = INITIAL
Next == x' = LATER
Spec == Init /\ [][Next]_vars
====
"#;

/// Asserts that `x \in set`, for a `set` that has `initial` and not `later`, is violated when the
/// `.cfg` checks it and constrains nothing when it doesn't.
fn assert_only_a_checked_membership_constrains(set: &str, initial: &str, later: &str) {
    let tla = COMPETING_RECORDS
        .replace("DOMAIN_SET", set)
        .replace("INITIAL", initial)
        .replace("LATER", later);
    let cfg = "SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\n";
    let (code, report) = migrate_and_check(&tla, cfg);
    assert_eq!(report.outcome, Outcome::Ok, "unchecked {set}:\n{code}");
    assert_eq!((report.distinct, report.depth), (2, 2), "unchecked {set}:\n{code}");

    let (code, report) = migrate_and_check(&tla, &format!("{cfg}INVARIANT TypeOK\n"));
    assert!(
        matches!(report.outcome, Outcome::InvariantViolated { .. }),
        "checked {set}: {:?}\n{code}",
        report.outcome
    );
}

#[test]
fn migrate_only_a_checked_inline_record_set_constrains_its_fields() {
    assert_only_a_checked_membership_constrains("[q : 1..2]", "[q |-> 1]", "[q |-> 5]");
}

#[test]
fn migrate_only_a_checked_named_record_set_constrains_its_fields() {
    assert_only_a_checked_membership_constrains("B", "[q |-> 1]", "[q |-> 5]");
}

#[test]
fn migrate_only_a_checked_record_set_in_a_container_constrains_its_fields() {
    assert_only_a_checked_membership_constrains("Seq(B)", "<<[q |-> 1]>>", "<<[q |-> 5]>>");
    assert_only_a_checked_membership_constrains(
        "[1..2 -> B]",
        "[i \\in 1..2 |-> [q |-> 1]]",
        "[i \\in 1..2 |-> [q |-> 5]]",
    );
}

#[test]
fn a_named_record_generator_keeps_its_exact_domain() {
    for source in [COMPETING_RECORDS.to_owned(), COMPETING_RECORDS.replace("A == [q : Int]", "")] {
        let tla = source
            .replace("DOMAIN_SET", "B")
            .replace("x = INITIAL", r"x \in B")
            .replace("LATER", "x");
        let (code, report) = migrate_and_check(&tla, "SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\n");
        assert_eq!(report.outcome, Outcome::Ok, "{code}");
        assert_eq!(report.distinct, 2, "{code}");
    }
}

#[test]
fn named_record_is_finite_map_domain() {
    let tla = COMPETING_RECORDS
        .replace("DOMAIN_SET", "[B -> Int]")
        .replace("INITIAL", r"[k \in B |-> k.q]")
        .replace("LATER", "x")
        .replace("Spec ==", "DomainExact == DOMAIN x = B\nSpec ==");
    let (code, report) = migrate_and_check(
        &tla,
        "SPECIFICATION Spec\nINVARIANT DomainExact\nCHECK_DEADLOCK FALSE\n",
    );
    assert_eq!(report.outcome, Outcome::Ok, "{code}");
    assert_eq!(report.distinct, 1, "{code}");
}

#[test]
fn a_record_used_only_as_an_unchecked_hint_needs_no_wider_declaration() {
    let tla = COMPETING_RECORDS
        .replace("A == [q : Int]", "")
        .replace("DOMAIN_SET", "B")
        .replace("INITIAL", "[q |-> 1]")
        .replace("LATER", "[q |-> 5]");
    let (code, report) = migrate_and_check(&tla, "SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\n");
    assert_eq!(report.outcome, Outcome::Ok, "{code}");
    assert_eq!(report.distinct, 2, "{code}");
}

#[test]
fn migrate_widens_nested_struct_payload_when_tagged_enum_leaks() {
    let tla = r#"
---- MODULE NestedRecordPayloadLeak ----
EXTENDS Naturals
Ack == [type |-> "ack"]
Req(c) == [type |-> "req", data |-> [clock |-> c]]
Message == {Ack} \cup [type : {"req"}, data : [clock : 1..3]]
VARIABLES x, y
vars == <<x, y>>
TypeOK == x \in Message
Init == x = Req(1) /\ y = Req(5)
Next == UNCHANGED vars
Spec == Init /\ [][Next]_vars
====
"#;
    let cfg = "SPECIFICATION Spec\nINVARIANT TypeOK\n";
    let (code, report) = migrate_and_check(tla, cfg);
    assert_eq!(
        report.outcome,
        Outcome::Ok,
        "unconstrained y = Req(5) with nested record payload must pass:\n{code}"
    );
    assert_eq!(report.distinct, 1, "{code}");
    assert!(
        code.contains("State::type_ok"),
        "TypeOK must still be checked for x when nested struct payload is widened:\n{code}"
    );

    // Negative control: constrained x = Req(5) must still fail TypeOK.
    let (bad_code, bad_report) = migrate_and_check(&tla.replace("x = Req(1)", "x = Req(5)"), cfg);
    assert!(
        matches!(&bad_report.outcome, Outcome::InvariantViolated { name, .. } if name == "State::type_ok"),
        "constrained x = Req(5) must still fail TypeOK: {:?}\n{bad_code}",
        bad_report.outcome
    );
    assert!(code.contains("fn req(c: Int)"), "{code}");

    // The generator still offers exactly Ack and the three allowed requests.
    let init = tla.replace("x = Req(1)", r"x \in Message");
    let (code, report) = migrate_and_check(&init, cfg);
    assert_eq!(report.outcome, Outcome::Ok, "{code}");
    assert_eq!(report.distinct, 4, "{code}");
}

#[test]
fn filtered_message_generators_and_updates_share_their_record_type() {
    // Supabase Presence5 both enumerates a finite message set in Drop
    // and sends fresh records to the same queue in Tick.
    let tla = r#"---- MODULE Delayed ----
EXTENDS Integers
CONSTANTS Nodes, Refs, MaxDelay
VARIABLE msgs
Messages == {m \in [src : Nodes, dest: Nodes, state: SUBSET Refs, age : 0..MaxDelay] : m.src /= m.dest}
TypeOK == msgs \subseteq Messages
Init == msgs = {}
Peers(n) == Nodes \ {n}
Tick == /\ \A msg \in msgs : msg.age < 1
        /\ msgs' = {[m EXCEPT !.age = m.age + 1] : m \in msgs}
             \cup UNION {{[src |-> n, dest |-> d, state |-> Refs, age |-> 0]
                            : d \in Peers(n)} : n \in Nodes}
Drop(m) == m \in msgs /\ msgs' = msgs \ {m}
Next == Tick \/ \E m \in Messages : Drop(m)
Spec == Init /\ [][Next]_msgs
===="#;
    let cfg = "SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\nCONSTANT Nodes = {n1,n2}\nCONSTANT Refs = {r1,r2}\nCONSTANT MaxDelay = 1\n";
    let (code, report) = migrate_and_check(tla, cfg);
    assert_eq!(report.outcome, Outcome::Ok, "{code}");
    // Drop can leave any subset of two directions at ages zero and one.
    assert_eq!(report.distinct, 16, "{code}");

    let limited = cfg.replace("MaxDelay = 1", "MaxDelay = 0");
    let (code, report) = migrate_and_check(tla, &limited);
    assert_eq!(report.outcome, Outcome::Ok, "{code}");
    assert_eq!(report.distinct, 16, "{code}");
    let (code, report) = migrate_and_check(tla, &format!("{limited}INVARIANT TypeOK\n"));
    assert!(matches!(report.outcome, Outcome::InvariantViolated { .. }), "{code}");
}

#[test]
fn partial_record_hint_keeps_the_element_type_of_an_empty_sibling() {
    // Reduced from StateManager. The unchecked snapshots shape disagrees
    // with Init. Only the same declaration can type the empty manifests.
    let tla = r#"
---- MODULE PartialHint ----
EXTENDS Naturals
VARIABLE states
TypeInvariant == states \in [snapshots : [Nat -> {0, 1}], manifests : SUBSET BOOLEAN]
Init == states = [snapshots |-> 0, manifests |-> {}]
Next == UNCHANGED states
Wrong == states.snapshots = 1
====
"#;
    let cfg = "INIT Init\nNEXT Next\n";
    let (code, report) = migrate_and_check(tla, cfg);
    assert_eq!(report.outcome, Outcome::Ok, "{code}");
    assert_eq!((report.distinct, report.generated), (1, 2), "{code}");
    assert!(code.contains("manifests: Set<Bool>"), "{code}");

    let (code, report) = migrate_and_check(tla, &format!("{cfg}INVARIANT Wrong\n"));
    assert!(matches!(report.outcome, Outcome::InvariantViolated { .. }), "{code}");

    // A checked membership cannot silently become an inference hint.
    let checked = format!("{cfg}INVARIANT TypeInvariant\n");
    let out = migrate_str(tla, Some(&checked), &MigrateOptions::default()).unwrap();
    assert!(!out.typecheck_errors.is_empty(), "{}", out.code);
}
