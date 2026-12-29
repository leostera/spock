use spock_migrate::{MigrateOptions, migrate_str};

fn migrates(source: &str, cfg: &str) -> spock_migrate::MigrateResult {
    // Sequence functions are inlined at the use that demands Seq.
    let out = migrate_str(source, Some(cfg), &MigrateOptions::default()).unwrap();
    assert!(out.typecheck_errors.is_empty(), "{:?}\n{}", out.typecheck_errors, out.code);
    out
}

#[test]
fn one_based_function_passed_to_select_seq_is_a_sequence() {
    let source = r#"---- MODULE SeqFun ----
EXTENDS Sequences, Integers
VARIABLE history
Init == history = <<1, 2>>
Filter(h) ==
    LET positions == [i \in 1..Len(h) |-> i]
        kept == SelectSeq(positions, LAMBDA i: TRUE)
    IN [i \in 1..Len(kept) |-> h[kept[i]]]
Next == history' = Filter(history)
Inv == history = <<1, 2>>
===="#;
    let out = migrates(source, "INIT Init NEXT Next INVARIANT Inv");
    assert!(
        out.code.contains("_seq_from_") || out.code.contains("[1, 2]"),
        "expected a sequence constructor, got:\n{}",
        out.code
    );
    assert!(
        !out.code.contains("select_seq") || !out.code.contains("{i -> i for i in"),
        "SelectSeq still receives a map:\n{}",
        out.code
    );
}

#[test]
fn string_domain_function_matches_a_record_assignment() {
    let source = r#"---- MODULE RecFun ----
EXTENDS Integers
VARIABLE x
Init == x = [a |-> 1, b |-> 2]
Next == x' = [i \in {"a", "b"} |-> IF i = "a" THEN 1 ELSE 2]
Inv == x.a = 1
===="#;
    let out = migrates(source, "INIT Init NEXT Next INVARIANT Inv");
    assert!(
        out.code.contains("Rec") && out.code.contains("a:"),
        "expected a record update, got:\n{}",
        out.code
    );
}

#[test]
fn filtered_sequence_matches_a_tuple_literal() {
    let source = r#"---- MODULE SeqCmp ----
EXTENDS Sequences, Integers
VARIABLE step
Filter(h) ==
    LET positions == [i \in 1..Len(h) |-> i]
        kept == SelectSeq(positions, LAMBDA i: TRUE)
    IN [i \in 1..Len(kept) |-> h[kept[i]]]
Expected == <<1, 2>>
Init == step = 0
Next == step' = 1
Inv == Filter(<<1, 2>>) = Expected
===="#;
    migrates(source, "INIT Init NEXT Next INVARIANT Inv");
}

#[test]
fn closed_integer_set_function_matches_a_sequence() {
    let source = r#"---- MODULE SeqSet ----
EXTENDS Sequences, Integers
VARIABLE y
Init == y = <<3>> \o <<4>>
Next == y' = [i \in {1, 2} |-> IF i = 1 THEN 3 ELSE 4]
Inv == y = <<3, 4>>
===="#;
    let out = migrates(source, "INIT Init NEXT Next INVARIANT Inv");
    assert!(
        out.code.contains("[3, 4]") || out.code.contains("_seq_from_"),
        "{{1, 2}} function was not lowered as a sequence:\n{}",
        out.code
    );
}
