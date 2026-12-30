use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

fn assert_migrates_and_checks(tla: &str, cfg: &str) {
    let m = migrate_str(tla, Some(cfg), &MigrateOptions::default())
        .expect("migration should succeed");
    assert!(
        m.typecheck_errors.is_empty(),
        "expected clean typecheck, got {:?}\n--- spock ---\n{}",
        m.typecheck_errors,
        m.code
    );
    let p = spock_types::load("test.spock", &m.code, None).expect("program should load");
    let r = check(&p, &Options { workers: 1, ..Options::exact() });
    assert_eq!(r.outcome, Outcome::Ok, "expected Ok, got {:?}", r.outcome);
}

#[test]
fn state_tuple_helper_aligns_nested_map_nat_key_with_widened_state_map() {
    let tla = r#"
---- MODULE StoreTuple ----
EXTENDS Naturals
CONSTANTS Nil
VARIABLES chunk, snapshot

Init ==
    /\ chunk = [k \in {} |-> Nil]
    /\ snapshot = [k \in {} |-> <<>>]

Add(n) ==
    /\ n \in 1..2
    /\ chunk' = [k \in (DOMAIN chunk) \cup {n} |-> IF k = n THEN 1 ELSE chunk[k]]
    /\ snapshot' = [k \in (DOMAIN snapshot) \cup {n} |-> IF k = n THEN <<1>> ELSE snapshot[k]]

StoreVars == <<chunk, snapshot>>

Next ==
    \/ (\E n \in 1..2 : DOMAIN chunk = {} /\ Add(n))
    \/ UNCHANGED StoreVars
====
"#;
    let cfg = r#"
CONSTANTS Nil = Nil
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
"#;
    assert_migrates_and_checks(tla, cfg);
}

#[test]
fn homogeneous_tuple_unified_with_one_based_range_map_upgrades_to_seq() {
    let tla = r#"
---- MODULE NodesSeq ----
EXTENDS Naturals
Nodes == 1..3
VARIABLES st

Empty == <<0, 0>>
Init == st = [nodes |-> <<Empty, Empty, Empty>>]
Next == st' = [nodes |-> [n \in Nodes |-> <<n, n>>]]
====
"#;
    let cfg = r#"
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
"#;
    assert_migrates_and_checks(tla, cfg);
}

#[test]
fn empty_override_set_with_field_accesses_synthesizes_record_struct() {
    let tla = r#"
---- MODULE EmptyFixtures ----
CONSTANTS Expectations
VARIABLES obs

NoExpectations == {}

Classify(o) == [status |-> IF o.ok THEN "yes" ELSE "no"]

Init == obs = [ok |-> TRUE]
Next == obs' = [ok |-> ~obs.ok]

FixtureAgreement ==
    \A pair \in Expectations : Classify(pair.observation) = pair.result
====
"#;
    let cfg = r#"
CONSTANTS Expectations <- NoExpectations
INIT Init
NEXT Next
INVARIANT FixtureAgreement
CHECK_DEADLOCK FALSE
"#;
    assert_migrates_and_checks(tla, cfg);
}
