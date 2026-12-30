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
fn func_override_with_mixed_scalar_values_widens_map_codomain_to_sum() {
    let tla = r#"
---- MODULE MixedOverride ----
EXTENDS Naturals, TLC
VARIABLES m

Init == m = [x \in 1..2 |-> 42] @@ [x \in {3, 4} |-> "forty-two"]
Next == UNCHANGED m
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
fn pure_pair_operator_called_on_int_and_tuple_is_inlined_polymorphically() {
    let tla = r#"
---- MODULE PolyPair ----
EXTENDS Naturals
VARIABLES ok

Pair(a, b) == <<a, b>>

Init == ok = (Pair(Pair(1, 2), 3) = <<<<1, 2>>, 3>>)
Next == UNCHANGED ok
Inv == ok
====
"#;
    let cfg = r#"
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
"#;
    assert_migrates_and_checks(tla, cfg);
}
