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
fn domain_record_typeok_does_not_override_struct_type() {
    let tla = r#"
---- MODULE RecordDomain ----
EXTENDS Naturals
CONSTANTS Nodes, Nil
VARIABLES conf

IsConfig(c) ==
    /\ DOMAIN c = {"gen", "members", "next"}
    /\ c.gen \in Nat
    /\ c.members \in SUBSET Nodes
    /\ c.next = Nil \/ c.next = Nodes

Init == conf = [gen |-> 1, members |-> Nodes, next |-> Nil]
Next == conf.gen < 2 /\ conf' = [conf EXCEPT !.gen = @ + 1]
TypeOK == IsConfig(conf)
====
"#;
    let cfg = r#"
CONSTANTS
    Nodes = {n1, n2}
    Nil = Nil
INIT Init
NEXT Next
INVARIANT TypeOK
CHECK_DEADLOCK FALSE
"#;
    assert_migrates_and_checks(tla, cfg);
}

#[test]
fn if_branch_returning_sentinel_does_not_wrap_non_optional_map_value() {
    let tla = r#"
---- MODULE IfSentinel ----
EXTENDS Naturals, Sequences
CONSTANTS Nil
VARIABLES seg

Init == seg = [k \in {1} |-> <<1>>]
Next == UNCHANGED seg

Check ==
    LET s == IF 1 \in DOMAIN seg THEN seg[1] ELSE Nil
    IN (1 \in DOMAIN seg) /\ Len(seg[1]) = 1 /\ s # Nil
====
"#;
    let cfg = r#"
CONSTANTS Nil = Nil
INIT Init
NEXT Next
INVARIANT Check
CHECK_DEADLOCK FALSE
"#;
    assert_migrates_and_checks(tla, cfg);
}
