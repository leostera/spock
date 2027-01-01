//! A configured table whose rows carry different record shapes (drive trees
//! in AtomicLog) must keep every row shape in a sum, and an empty `<<>>`
//! literal in a set-valued row slot must reconcile with its siblings.

use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

fn check_exact(code: &str) -> spock_engine::Report {
    let program = spock_types::load("model.spock", code, None).unwrap();
    check(&program, &Options { workers: 1, ..Options::exact() })
}

const BASE: &str = r#"---- MODULE Rows ----
EXTENDS Integers, TLC, FiniteSets
CONSTANT Table
VARIABLE x
Kids(d) == Table[d].kids
WQ(d) == Table[d].wq
Init == x = 0
Next == \/ /\ Table[x].tag = 0
           /\ \E k \in Table[x].kids : x' = k
        \/ /\ Table[x].tag = 1
           /\ x' = 0
Good == /\ x \in DOMAIN Table
        /\ (Table[x].tag = 0 => Cardinality(Kids(x)) >= WQ(x))
===="#;

const CFG: &str = "CONSTANT Table <- Layout\nINIT Init\nNEXT Next\nINVARIANT Good\nCHECK_DEADLOCK FALSE\n";

#[test]
fn conditional_rows_keep_every_shape_and_check_exactly() {
    // TLC ground truth: 3 distinct states, depth 2.
    let layout = "Layout == [j \\in 0..2 |-> IF j = 0 THEN [tag |-> 0, kids |-> {1,2}, wq |-> 1] ELSE [tag |-> 1, kids |-> {}]]";
    let src = BASE.replace("Kids(d) ==", &format!("{layout}\nKids(d) =="));
    let out =
        migrate_str(&src, Some(CFG), &MigrateOptions::default()).expect("migrates");
    assert!(out.typecheck_errors.is_empty(), "{:?}\n{}", out.typecheck_errors, out.code);
    assert!(out.code.contains("type ConditionalVal"), "{}", out.code);
    assert!(out.code.contains("kids: Set<Int>"), "{}", out.code);
    let report = check_exact(&out.code);
    assert_eq!(report.outcome, Outcome::Ok, "{}", out.code);
    assert_eq!((report.distinct, report.depth), (3, 2));
}

#[test]
fn override_rows_union_their_key_ranges_and_check_exactly() {
    // `@@` keeps every key of both operands: key 0 from `:>` plus 1..2.
    let layout = "Layout == (0 :> [tag |-> 0, kids |-> {1,2}, wq |-> 1]) @@ [j \\in 1..2 |-> [tag |-> 1, kids |-> {}]]";
    let src = BASE.replace("Kids(d) ==", &format!("{layout}\nKids(d) =="));
    let out =
        migrate_str(&src, Some(CFG), &MigrateOptions::default()).expect("migrates");
    assert!(out.typecheck_errors.is_empty(), "{:?}\n{}", out.typecheck_errors, out.code);
    assert!(out.code.contains("const TABLE: Map<Int, OverrideValueVal>"), "{}", out.code);
    let report = check_exact(&out.code);
    assert_eq!(report.outcome, Outcome::Ok, "{}", out.code);
    assert_eq!((report.distinct, report.depth), (3, 2));
}

#[test]
fn override_rows_of_one_shape_keep_the_single_row_field_set() {
    // Both operands share one shape, so the key range is still the union.
    let layout = "Layout == (0 :> [tag |-> 0, kids |-> {1,2}]) @@ [j \\in 1..2 |-> [tag |-> 1, kids |-> {}]]";
    let src = BASE.replace("WQ(d) == Table[d].wq\n", "")
        .replace("Cardinality(Kids(x)) >= WQ(x)", "Cardinality(Kids(x)) >= 1")
        .replace("Kids(d) ==", &format!("{layout}\nKids(d) =="));
    let out =
        migrate_str(&src, Some(CFG), &MigrateOptions::default()).expect("migrates");
    assert!(out.typecheck_errors.is_empty(), "{:?}\n{}", out.typecheck_errors, out.code);
    assert!(out.code.contains("const TABLE: Map<Int, Rec1>"), "{}", out.code);
    let report = check_exact(&out.code);
    assert_eq!(report.outcome, Outcome::Ok, "{}", out.code);
    assert_eq!((report.distinct, report.depth), (3, 2));
}

#[test]
fn an_empty_sequence_in_a_set_valued_row_slot_is_the_empty_set() {
    // SingletonDrive writes `childDrives |-> <<>>` in a slot whose siblings
    // and field type are sets. TLC never enumerates it, so `{}` is the value.
    let layout = "Other == [j \\in 0..2 |-> IF j = 0 THEN [tag |-> 0, kids |-> {1,2}, wq |-> 1] ELSE [tag |-> 1, kids |-> {}]]\nLayout == [j \\in 0..0 |-> [tag |-> 1, kids |-> <<>>]]";
    let src = BASE.replace("Kids(d) ==", &format!("{layout}\nKids(d) =="));
    let out =
        migrate_str(&src, Some(CFG), &MigrateOptions::default()).expect("migrates");
    assert!(out.typecheck_errors.is_empty(), "{:?}\n{}", out.typecheck_errors, out.code);
    assert!(out.code.contains("kids: Set<Int>"), "{}", out.code);
    assert!(out.code.contains("kids: {}"), "{}", out.code);
    let report = check_exact(&out.code);
    assert_eq!(report.outcome, Outcome::Ok, "{}", out.code);
    assert_eq!((report.distinct, report.depth), (1, 1));
}

#[test]
fn a_row_field_missing_from_a_shared_shape_is_a_lazy_evaluation_error() {
    // Two same-shape rows collapse to one struct; `Table[d].wq` is then a
    // field the struct lacks. TLC reports "Attempted to select nonexistent
    // field" only when that read is evaluated, so migration must typecheck
    // and the failure must stay a runtime error, not a static one.
    let layout = "Layout == (0 :> [tag |-> 0, kids |-> {1,2}]) @@ [j \\in 1..2 |-> [tag |-> 1, kids |-> {}]]";
    let src = BASE.replace("Kids(d) ==", &format!("{layout}\nKids(d) =="));
    let out =
        migrate_str(&src, Some(CFG), &MigrateOptions::default()).expect("migrates");
    assert!(out.typecheck_errors.is_empty(), "{:?}\n{}", out.typecheck_errors, out.code);
    let report = check_exact(&out.code);
    assert!(matches!(report.outcome, Outcome::Error { .. }), "{}", out.code);
}
