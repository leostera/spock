//! Regression tests for `docs/notes/parity-types-handoff.md` emit fixes:
//! - FuncLit single-bound domain propagating Map key Sum/Option expected type
//! - guess_expr_ty for builtin Len / Cardinality -> Int (sum injection)
//! - LET x == [i \in 1..N |-> ...] lowered to Seq in expression & action LETs
//! - empty-domain FuncLit `[x \in {} |-> dummy]` emitting typed empty map
//! - tag-set splitting skipped on untagged `m \in msgs` and Cardinality(split_var)
//! - Option<Set<T>> in SubsetEq, Atom == Set, and Map<Int, T> == Tuple

use spock_engine::{Options, Outcome, check};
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

fn check_exact_ok(tla: &str, cfg: &str, expected_distinct: u64) -> String {
    let code = check_migrates(tla, cfg);
    let prog = spock_types::load("replay.spock", &code, None).expect("load emitted spock");
    let res = check(&prog, &Options { workers: 1, max_distinct: Some(200), ..Options::exact() });
    assert!(res.unchecked.is_empty(), "unchecked models: {:?}\n{code}", res.unchecked);
    assert!(
        matches!(res.outcome, Outcome::Ok),
        "expected Outcome::Ok, got {:?}\n{code}",
        res.outcome
    );
    assert_eq!(res.distinct, expected_distinct, "distinct state mismatch\n{code}");
    code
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

#[test]
fn to_string_int_bool_string_exact_and_distinct_ids() {
    let tla = r#"
---- MODULE ToStringExact ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLES ids, n

Id(k) == "agent-" \o ToString(k)
Init == ids = {} /\ n = -12
Next ==
    \/ n = -12 /\ ids' = ids \cup {Id(n)} /\ n' = 0
    \/ n = 0 /\ ids' = ids \cup {Id(n)} /\ n' = 1
    \/ n = 1 /\ ids' = ids \cup {Id(n)} /\ n' = 10
    \/ n = 10 /\ ids' = ids \cup {Id(n)} /\ n' = 11
    \/ n = 11 /\ UNCHANGED <<ids, n>>
Inv ==
    /\ ("agent-1" \in ids => "agent--12" \in ids)
    /\ (n = 11 => ids = {"agent--12", "agent-0", "agent-1", "agent-10"})
    /\ ToString(TRUE) = "TRUE"
    /\ ToString(FALSE) = "FALSE"
    /\ ToString("hi") = "\"hi\""
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let spock = check_exact_ok(tla, cfg, 5);
    assert!(spock.contains("_tla_int_to_string"), "expected _tla_int_to_string:\n{spock}");

    // Non-scalar ToString outside Print must not silently collapse to "".
    let non_scalar = r#"
---- MODULE ToStringNonScalar ----
EXTENDS TLC
VARIABLE s
Init == s = ToString({1, 2})
Next == UNCHANGED s
====
"#;
    let out = migrate_str(non_scalar, Some("INIT Init\nNEXT Next\n"), &MigrateOptions::default())
        .expect("migrate_str");
    assert!(
        !out.typecheck_errors.is_empty() || !out.diagnostics.is_empty(),
        "non-scalar ToString outside Print must not silently succeed:\n{}",
        out.code
    );
}

#[test]
fn wrapper_action_calling_full_action_not_inlined_as_guard() {
    let tla = r#"
---- MODULE WrapperAction ----
EXTENDS Naturals
VARIABLES pc, data

Rd1(p) == /\ pc[p] = 0 /\ data' = [data EXCEPT ![p] = 1] /\ pc' = [pc EXCEPT ![p] = 1]
ReleaseData(p) == Rd1(p)
Init == pc = [p \in {1, 2} |-> 0] /\ data = [p \in {1, 2} |-> 0]
Next == (\E p \in {1, 2} : ReleaseData(p)) \/ ((\A p \in {1, 2} : pc[p] = 1) /\ UNCHANGED <<pc, data>>)
Spec == Init /\ [][Next]_<<pc, data>> /\ WF_<<pc, data>>(ReleaseData(1))
====
"#;
    let cfg = "SPECIFICATION Spec\n";
    check_exact_ok(tla, cfg, 4);
}

#[test]
fn existential_with_primed_domain_runs_after_primed_assign() {
    let tla = r#"
---- MODULE PrimedExistsDomain ----
EXTENDS Naturals
VARIABLE x

Init == x = 2
Next == /\ x' = 2
        /\ \E i \in 1..x' : i < x'
====
"#;
    let cfg = "INIT Init\nNEXT Next\n";
    check_exact_ok(tla, cfg, 1);
}

#[test]
fn func_override_on_seq_appends_and_preserves_existing() {
    let tla = r#"
---- MODULE SeqFuncOverride ----
EXTENDS Naturals, Sequences
VARIABLES s, m, nextId

Init == s = <<>> /\ m = [k \in {} |-> 0] /\ nextId = 1
Next ==
    \/ /\ nextId <= 3
       /\ s' = (s @@ (nextId :> nextId * 10)) @@ (1 :> 999)
       /\ m' = (m @@ (nextId :> nextId * 10)) @@ (1 :> 999)
       /\ nextId' = nextId + 1
    \/ /\ nextId > 3 /\ UNCHANGED <<s, m, nextId>>
TypeOK == s \in Seq(Nat)
Inv ==
    /\ Len(s) = nextId - 1
    /\ (Len(s) >= 1 => s[1] = 10 /\ m[1] = 10)
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT Inv\n";
    let spock = check_exact_ok(tla, cfg, 4);
    assert!(spock.contains(".push("), "expected Seq push lowering for @@:\n{spock}");
    assert!(spock.contains(".contains_key("), "expected Map left-wins @@:\n{spock}");
}

#[test]
fn action_let_drops_unused_binding_and_defers_partial_lookup() {
    let tla = r#"
---- MODULE LazyActionLet ----
EXTENDS Naturals, Sequences
VARIABLES snap, seqNo, out, msgs

Init ==
    /\ snap = [k \in {1} |-> <<42>>]
    /\ seqNo = 0
    /\ out = <<>>
    /\ msgs = {}
Next ==
    \/ /\ seqNo = 0
       /\ LET s == seqNo
              v == snap[s]
          IN IF s = 0
             THEN out' = <<>> /\ seqNo' = 1
             ELSE out' = v /\ seqNo' = 1
       /\ msgs' = msgs \cup {[type |-> "notify", dst |-> 1], [type |-> "pull", dst |-> 1, idx |-> 7]}
       /\ UNCHANGED snap
    \/ /\ seqNo = 1
       /\ \E m \in msgs :
            /\ m.type = "notify"
            /\ LET d == m.dst
                   unused_idx == m.idx
               IN out' = <<d>> /\ seqNo' = 2
       /\ UNCHANGED <<snap, msgs>>
    \/ /\ seqNo = 2 /\ UNCHANGED <<snap, seqNo, out, msgs>>
Inv == seqNo = 2 => out = <<1>>
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    check_exact_ok(tla, cfg, 3);
}

#[test]
fn sum_union_membership_rewraps_variant_for_same_sum_set_arm() {
    let tla = r#"
---- MODULE SumSetUnionMem ----
EXTENDS Naturals
VARIABLE x

Pos == {1, 2} \cup {[e |-> 1, n |-> 1]}
High == [e : 1..2, n : 1..2]
Init == x = 1
Next ==
    \/ x' = [e |-> 2, n |-> 1]
    \/ x' = 2
Inv == x \in Pos \cup High
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    check_exact_ok(tla, cfg, 3);
}

#[test]
fn chained_multi_use_let_does_not_exponentially_inline() {
    // Regression for HandleReplay.tla: chained LET bindings referencing a FuncApply
    // or IF and used twice each must stay eager `let` bindings rather than inlining
    // exponentially past the engine's instruction cap.
    let tla = r#"
---- MODULE ChainedLet ----
EXTENDS Naturals
VARIABLE arr, out

Step(a) ==
    LET b0 == IF a[1] > 0 THEN a[1] ELSE 1
        b1 == IF b0 > 10 THEN b0 ELSE b0 + 1
        b2 == IF b1 > 10 THEN b1 ELSE b1 + 1
        b3 == IF b2 > 10 THEN b2 ELSE b2 + 1
        b4 == IF b3 > 10 THEN b3 ELSE b3 + 1
        b5 == IF b4 > 10 THEN b4 ELSE b4 + 1
        b6 == IF b5 > 10 THEN b5 ELSE b5 + 1
        b7 == IF b6 > 10 THEN b6 ELSE b6 + 1
        b8 == IF b7 > 10 THEN b7 ELSE b7 + 1
        b9 == IF b8 > 10 THEN b8 ELSE b8 + 1
        b10 == IF b9 > 10 THEN b9 ELSE b9 + 1
        b11 == IF b10 > 10 THEN b10 ELSE b10 + 1
        b12 == IF b11 > 10 THEN b11 ELSE b11 + 1
        b13 == IF b12 > 10 THEN b12 ELSE b12 + 1
        b14 == IF b13 > 10 THEN b13 ELSE b13 + 1
        b15 == IF b14 > 10 THEN b14 ELSE b14 + 1
        b16 == IF b15 > 10 THEN b15 ELSE b15 + 1
        b17 == IF b16 > 10 THEN b16 ELSE b16 + 1
        b18 == IF b17 > 10 THEN b17 ELSE b17 + 1
        b19 == IF b18 > 10 THEN b18 ELSE b18 + 1
        b20 == IF b19 > 10 THEN b19 ELSE b19 + 1
    IN IF b20 > 0 THEN b20 ELSE 0

Init == arr = [i \in {1} |-> 1] /\ out = 0
Next ==
    \/ /\ out = 0
       /\ out' = Step(arr)
       /\ UNCHANGED arr
    \/ /\ out > 0
       /\ UNCHANGED <<arr, out>>
Inv == out \in {0, 11}
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let spock = check_exact_ok(tla, cfg, 2);
    assert!(
        spock.len() < 16_000,
        "chained multi-use LET unexpectedly expanded to {} bytes",
        spock.len()
    );
}

#[test]
fn union_seq_set_literal_lengths_emits_filtered_seqs_upto() {
    let tla = r#"
---- MODULE UnionSeqSetLit ----
EXTENDS Naturals, Sequences
VARIABLE s

Init == s \in UNION { [1..n -> {1, 2}] : n \in {0, 2} }
Next == UNCHANGED s
Inv == Len(s) \in {0, 2}
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    // 1 empty sequence + 2^2 = 4 length-2 sequences = 5 distinct states.
    check_exact_ok(tla, cfg, 5);
}

#[test]
fn zero_arg_polymorphic_empty_map_op_inlines_per_call_site() {
    let tla = r#"
---- MODULE ZeroArgEmptyF ----
EXTENDS Naturals, TLC
VARIABLE m1, m2

EmptyF == [x \in {} |-> 42]
TypeOK ==
    /\ m1 \in [{"a"} -> 0..1] \cup {EmptyF}
    /\ m2 \in [{1} -> BOOLEAN] \cup {EmptyF}
Init == m1 = EmptyF /\ m2 = EmptyF
Next ==
    \/ /\ m1 = EmptyF
       /\ m1' = [k \in {"a"} |-> 1]
       /\ m2' = [k \in {1} |-> TRUE]
    \/ /\ m1 /= EmptyF
       /\ UNCHANGED <<m1, m2>>
Inv == DOMAIN m1 \subseteq {"a"} /\ DOMAIN m2 \subseteq {1}
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT Inv\n";
    check_exact_ok(tla, cfg, 2);
}

#[test]
fn inlined_state_op_in_option_sum_field_does_not_double_wrap() {
    let tla = r#"
---- MODULE InlinedOptSum ----
EXTENDS Naturals
CONSTANT Nil
VARIABLE base, msg

Helper(v) == base + v
TypeOK ==
    /\ base \in 1..2
    /\ msg \in [dest : (1..3) \cup {"all", Nil}]
Init ==
    /\ base = 1
    /\ msg = [dest |-> Helper(1)]
Next ==
    \/ /\ msg' = [dest |-> Nil] /\ UNCHANGED base
    \/ /\ msg' = [dest |-> "all"] /\ UNCHANGED base
    \/ UNCHANGED <<base, msg>>
Inv == base = 1
====
"#;
    let cfg = "CONSTANT Nil = Nil\nINIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT Inv\n";
    check_exact_ok(tla, cfg, 3);
}

#[test]
fn tuple_compared_against_disjoint_record_sum_is_false() {
    let tla = r#"
---- MODULE TupleVsDisjointSum ----
EXTENDS Naturals
VARIABLE x

TypeOK == x \in ([a : 1..2] \cup [b : BOOLEAN])
Init == x = [a |-> 1]
Next ==
    \/ x' = [b |-> TRUE]
    \/ UNCHANGED x
Inv == <<1, 2>> /= x /\ ~(x = <<1, 2>>)
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT Inv\n";
    check_exact_ok(tla, cfg, 2);
}
