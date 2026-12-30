//! Regression tests for `docs/notes/parity-types-handoff.md` emit fixes:
//! - FuncLit single-bound domain propagating Map key Sum/Option expected type
//! - guess_expr_ty for builtin Len / Cardinality -> Int (sum injection)
//! - LET x == [i \in 1..N |-> ...] lowered to Seq in expression & action LETs
//! - empty-domain FuncLit `[x \in {} |-> dummy]` emitting typed empty map
//! - tag-set splitting skipped on untagged `m \in msgs` and Cardinality(split_var)
//! - Option<Set<T>> in SubsetEq, Atom == Set, and Map<Int, T> == Tuple

use spock_migrate::{MigrateOptions, migrate_str};

fn check_migrates(tla: &str, cfg: &str) -> String {
    let res = migrate_str(tla, Some(cfg), &MigrateOptions::default()).expect("migrate failed");
    assert!(
        res.typecheck_errors.is_empty(),
        "expected no Spock type errors, got:\n{}\n\n--- emitted ---\n{}",
        res.typecheck_errors.join("\n"),
        res.code,
    );
    res.code
}

#[test]
fn funclit_single_bound_domain_propagates_sum_map_key_type() {
    let tla = r#"
---- MODULE SumMapKey ----
EXTENDS Naturals
VARIABLE msgs

Init == msgs = [m \in {[kind |-> "a", x |-> 1]} |-> 1]
Next ==
    \/ msgs' = msgs @@ [m \in {[kind |-> "b", y |-> 2]} |-> 1]
    \/ msgs' = msgs @@ [m \in {[kind |-> "a", x |-> i] : i \in {1, 2}} |-> 1]
====
"#;
    let cfg = "INIT Init\nNEXT Next\n";
    let spock = check_migrates(tla, cfg);
    assert!(spock.contains("for "), "expected map comprehension:\n{spock}");
}

#[test]
fn len_and_cardinality_infer_int_for_sum_injection() {
    let tla = r#"
---- MODULE LenSum ----
EXTENDS Naturals, Sequences, FiniteSets
VARIABLE pc

ORDER == <<1, 2, 3>>
Val(b) == IF b THEN [done |-> TRUE] ELSE 0
Init == pc = Val(TRUE)
Next ==
    \/ pc = Val(TRUE) /\ pc' = Len(ORDER)
    \/ pc = Len(ORDER) /\ pc' = Cardinality({1, 2})
====
"#;
    let cfg = "INIT Init\nNEXT Next\n";
    let spock = check_migrates(tla, cfg);
    assert!(spock.contains("VInt { val: order().len() }"), "expected VInt sum wrap:\n{spock}");
    assert!(
        spock.contains("VInt { val: {1, 2}.len() }"),
        "expected VInt sum wrap for Cardinality:\n{spock}"
    );
}

#[test]
fn action_let_range_funclit_lowers_to_seq_for_concat_and_record_field() {
    let tla = r#"
---- MODULE LetSeq ----
EXTENDS Naturals, Sequences
VARIABLE log, batches

Init == log = <<>> /\ batches = {[ops |-> <<>>, sz |-> 0]}
Next ==
    \E n \in 1..2 :
        LET xs == [i \in 1..n |-> i + 10]
        IN /\ log' = log \o xs
           /\ batches' = batches \cup {[ops |-> xs, sz |-> n]}
====
"#;
    let cfg = "INIT Init\nNEXT Next\n";
    let spock = check_migrates(tla, cfg);
    assert!(!spock.contains("{i ->"), "expected Seq lowering instead of Map:\n{spock}");
}

#[test]
fn empty_domain_funclit_emits_typed_empty_map_ignoring_dead_body() {
    let tla = r#"
---- MODULE EmptyFuncMap ----
EXTENDS Naturals
VARIABLE m

Rec == [a : {1, 2}, b : {1, 2}]
Init == m = [k \in {} |-> {}]
Next == m' = [k \in {1} |-> [a |-> 1, b |-> 2]]
TypeOK == m \in [{1} -> Rec]
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK\n";
    let spock = check_migrates(tla, cfg);
    assert!(spock.contains("_ek: Set<"), "expected typed empty map:\n{spock}");
}

#[test]
fn tag_set_splitting_bails_out_on_untagged_membership_and_handles_cardinality() {
    let tla = r#"
---- MODULE UntaggedMsgMem ----
EXTENDS Naturals, FiniteSets
VARIABLE msgs

Ack(m) == m \in msgs /\ m.type = "append" /\ msgs' = msgs \cup {[type |-> "ack", dst |-> m.src]}
Init == msgs = {}
Next ==
    \/ msgs' = msgs \cup {[type |-> "append", src |-> 1, entries |-> <<1>>]}
    \/ \E m \in msgs : Ack(m)
Inv == Cardinality(msgs) <= 4
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let spock = check_migrates(tla, cfg);
    assert!(spock.contains(".len()"), "expected Cardinality lowering:\n{spock}");
}

#[test]
fn option_set_subseteq_atom_vs_set_eq_and_map_vs_tuple_eq() {
    let tla = r#"
---- MODULE HandoffEqAndSubset ----
EXTENDS Naturals
CONSTANTS a, Nil, Nodes
VARIABLE cfg_next

Init == cfg_next = Nil
Next == cfg_next' = Nodes
Inv ==
    /\ (cfg_next # Nil => cfg_next \subseteq Nodes)
    /\ ~(a = {1, 2})
    /\ [i \in {3, 2, 1} |-> i + 2] = <<3, 4, 5>>
====
"#;
    let cfg = r#"
INIT Init
NEXT Next
INVARIANT Inv
CONSTANT a = a
CONSTANT Nil = Nil
CONSTANT Nodes = {n1, n2}
"#;
    let spock = check_migrates(tla, cfg);
    assert!(spock.contains("1..=3"), "expected 1..=3 tuple-map key check:\n{spock}");
}
