use spock_migrate::{MigrateOptions, migrate_str};

fn assert_clean(tla: &str, cfg: Option<&str>) {
    let res = migrate_str(tla, cfg, &MigrateOptions::default()).unwrap();
    assert!(
        res.typecheck_errors.is_empty(),
        "unexpected typecheck errors: {:?}\n--- spock ---\n{}",
        res.typecheck_errors,
        res.code
    );
}

#[test]
fn escapes_as_keyword_binder_in_quantifiers_and_ops() {
    let tla = r#"
---- MODULE AsKeyword ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == \E as \in {1, 2} : x' = as
Inv == \A as \in {0, 1, 2} : as >= 0
====
"#;
    assert_clean(tla, None);
}

#[test]
fn parenthesizes_record_mismatch_block_in_sum_match_arm() {
    let tla = r#"
---- MODULE SumRecordMatch ----
EXTENDS Naturals
VARIABLE v
A == [a : {1, 2}]
B == [a : {1, 2}, b : {3, 4}]
Init == v \in A \cup B
Next == v' = v
Inv == v \in [a : {1}, b : {3}] \cup [a : {1, 2}]
====
"#;
    assert_clean(tla, None);
}

#[test]
fn parenthesizes_struct_literal_match_scrutinee() {
    let tla = r#"
---- MODULE MatchScrutinee ----
EXTENDS Naturals
VARIABLE m
Msgs == [type : {"A"}, k : {1, 2}] \cup [type : {"B"}, v : {3, 4}]
Init == m = [type |-> "A", k |-> 1]
Next ==
    /\ ([type |-> "A", k |-> 1].type = "A")
    /\ ([type |-> "A", k |-> 2].k = 2)
    /\ m' = [type |-> "B", v |-> 3]
====
"#;
    assert_clean(tla, None);
}

#[test]
fn init_splits_conditional_and_existential_helper_branches() {
    let tla = r#"
---- MODULE ConditionalInit ----
EXTENDS Naturals
CONSTANT Boot
VARIABLE x, y
BootInit == /\ x = 1 /\ y = 2
ColdInit == /\ x = 0 /\ y = 0
Init ==
    /\ IF Boot THEN BootInit ELSE ColdInit
    /\ x >= 0
Next == UNCHANGED <<x, y>>
====
"#;
    assert_clean(tla, Some("CONSTANT Boot = TRUE\nINIT Init\nNEXT Next\n"));

    let tla_disj = r#"
---- MODULE ExistentialDisjInit ----
EXTENDS Naturals
VARIABLE x
InitA == \E a \in {1, 2} : x = a
InitB == \E b \in {3, 4} : x = b
Init == InitA \/ InitB
Next == UNCHANGED x
====
"#;
    assert_clean(tla_disj, None);
}

#[test]
fn disambiguates_colliding_string_enum_constructors() {
    let tla = r#"
---- MODULE CollidingEnum ----
EXTENDS Naturals
Phases == {"P", "P_", "PE", "PE_"}
VARIABLE p
Init == p = "P"
Next == p' \in Phases
Inv == p \in Phases
====
"#;
    assert_clean(tla, None);
}

#[test]
fn except_field_syntax_updates_string_or_enum_keyed_map() {
    let tla = r#"
---- MODULE MapFieldExcept ----
EXTENDS Naturals
Replicas == {"coloA", "coloB"}
VARIABLE stores
Init == stores = [r \in Replicas |-> 0]
Next == stores' = [stores EXCEPT !.coloA = 1]
====
"#;
    assert_clean(tla, None);
}
