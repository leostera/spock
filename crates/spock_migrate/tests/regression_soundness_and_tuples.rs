use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

fn run_check(tla: &str, cfg: &str) -> Outcome {
    let m =
        migrate_str(tla, Some(cfg), &MigrateOptions::default()).expect("migration should succeed");
    assert!(
        m.typecheck_errors.is_empty(),
        "expected clean typecheck, got {:?}\n--- spock ---\n{}",
        m.typecheck_errors,
        m.code
    );
    let p = spock_types::load("test.spock", &m.code, None).expect("program should load");
    let r = check(&p, &Options { workers: 1, ..Options::exact() });
    assert!(r.unchecked.is_empty(), "unchecked: {:?}", r.unchecked);
    r.outcome
}

#[test]
fn out_of_range_sentinel_record_literal_widens_struct_without_weakening_typeok() {
    // Regression for mongodb/mongo MCPipelinedOplog: `NoPendingBatch` uses 0
    // for fields declared as `1..NumOps` in `InflightElt`. Storage must widen
    // to `Int` so `pendingBatch = NoPendingBatch` is valid, while `TypeOK`
    // must still reject an out-of-range element inside `inflight`.
    let tla = r#"
---- MODULE OutOfRangeRecord ----
EXTENDS Naturals, Sequences
CONSTANT NumOps
VARIABLES pending, inflight

NoPending == [batch |-> 0, maxOp |-> 0]
InflightElt == [batch: 1..NumOps, maxOp: 1..NumOps]

Init == pending = NoPending /\ inflight = <<>>
Next ==
    \/ /\ pending = NoPending
       /\ pending' = [batch |-> 1, maxOp |-> 1]
       /\ UNCHANGED inflight
    \/ /\ pending # NoPending
       /\ Len(inflight) < 2
       /\ inflight' = Append(inflight, pending)
       /\ pending' = NoPending

TypeOK ==
    /\ pending \in InflightElt \cup {NoPending}
    /\ inflight \in Seq(InflightElt)
====
"#;
    let cfg = r#"
CONSTANT NumOps = 2
INIT Init
NEXT Next
INVARIANT TypeOK
CHECK_DEADLOCK FALSE
"#;
    assert_eq!(run_check(tla, cfg), Outcome::Ok);

    // Pushing NoPending into inflight must still violate TypeOK!
    let bad_tla = tla.replace(
        "inflight' = Append(inflight, pending)",
        "inflight' = Append(inflight, NoPending)",
    );
    assert!(matches!(run_check(&bad_tla, cfg), Outcome::InvariantViolated { .. }));
}

#[test]
fn mixed_arity_int_tuples_unify_to_seq_without_polymorphic_split() {
    // Regression for pingcap/tla-plus FastAddIndex*: 2-tuples from `Clients`
    // and 3-tuple sentinel `NoClient` must unify cleanly to `Seq<Int>` even
    // when passed through a helper operator.
    let tla = r#"
---- MODULE MixedArityClient ----
EXTENDS Integers
VARIABLES lock

Nodes == {1, 2}
Sessions == {1}
Clients == Nodes \X Sessions
NoClient == <<-1, -1, -1>>

Keep(c) == c

Init == lock = [r \in {1} |-> Keep(NoClient)]
Next == \E c \in Clients :
    /\ (lock[1] = Keep(NoClient) \/ lock[1] = Keep(c))
    /\ lock' = [lock EXCEPT ![1] = Keep(c)]
TypeOK == lock \in [{1} -> Clients \cup {NoClient}]
====
"#;
    let cfg = r#"
INIT Init
NEXT Next
INVARIANT TypeOK
CHECK_DEADLOCK FALSE
"#;
    assert_eq!(run_check(tla, cfg), Outcome::Ok);
}

#[test]
fn func_override_with_option_map_does_not_pollute_plain_struct_field() {
    // Regression for neondatabase/neon ProposerAcceptorStatic:
    // `(a :> hcp.lsn) @@ nextSendLsn` must keep `hcp.lsn: Int` unwrapped.
    let tla = r#"
---- MODULE OverrideOption ----
EXTENDS Naturals
CONSTANTS A, NIL
VARIABLES nextLsn, hcp

Init ==
    /\ nextLsn = [a \in A |-> NIL]
    /\ hcp = [term |-> 0, lsn |-> 1]

Next ==
    \E a \in A :
        /\ nextLsn' = (a :> hcp.lsn) @@ nextLsn
        /\ UNCHANGED hcp

Inv == hcp.lsn >= 0
====
"#;
    let cfg = r#"
CONSTANTS
    A = {a1, a2}
    NIL = NIL
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
"#;
    assert_eq!(run_check(tla, cfg), Outcome::Ok);
}

#[test]
fn funcset_comprehension_domain_infers_set_parameter_type() {
    // Regression for antithesishq/etcd-raft-formalized MCEtcd `Seqs(N)`:
    // `[1..n -> N]` inside a comprehension domain must unify `N` with `Set<Elem>`.
    let tla = r#"
---- MODULE FuncSetParam ----
EXTENDS Naturals, FiniteSets
CONSTANT S
VARIABLE cur

FuncDomain(N) == { f \in [1..1 -> N] : TRUE }

Init == \E f \in FuncDomain(S) : cur = f[1]
Next == UNCHANGED cur
Inv == cur \in S
====
"#;
    let cfg = r#"
CONSTANT S = {s1, s2}
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
"#;
    assert_eq!(run_check(tla, cfg), Outcome::Ok);
}

#[test]
fn record_set_with_nested_tuple_and_anonymous_record_literal_migrates_cleanly() {
    // Regression for informalsystems/modelator-py TlcMultipleTraceParse:
    // `[a : 1..2, c : {<<1, "cat", [dog |-> 3]>>}]` must register the nested
    // anonymous record `[dog |-> 3]` as a struct in `env.structs`.
    let tla = r#"
---- MODULE NestedAnonRec ----
EXTENDS Naturals, Sequences
VARIABLE z

Init == z = [a : 1..2, b : {"foo", "bar"}, c : {<<1, "cat", [dog |-> 3]>>}]
Next == UNCHANGED z
====
"#;
    let cfg = r#"
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
"#;
    assert_eq!(run_check(tla, cfg), Outcome::Ok);
}

#[test]
fn domain_of_sequence_infers_set_of_int() {
    let tla = r#"
---- MODULE SeqDomain ----
EXTENDS Naturals, Sequences
VARIABLE xs

Init == xs = <<10, 20>>
Next == UNCHANGED xs
Inv == \A i \in DOMAIN xs : xs[i] >= 10
====
"#;
    let cfg = r#"
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
"#;
    assert_eq!(run_check(tla, cfg), Outcome::Ok);
}

#[test]
fn tagged_set_and_nested_seq_records_upgrade_to_sums() {
    // Regression for pingcap/tla-plus RaftMerge:
    // Model-value-tagged heterogeneous records in `Set<Struct>` (`msgs`) and in a
    // struct field `Seq<Struct>` (`node.logs`) must upgrade to sums and persist
    // across pass resets.
    let tla = r#"
---- MODULE TaggedSetAndNestedSeq ----
EXTENDS Naturals, Sequences
CONSTANTS MSG_REQ, MSG_REP, LOG_NORMAL, LOG_ROLLBACK
VARIABLES msgs, node

Init ==
    /\ msgs = {}
    /\ node = [logs |-> <<>>]

Step ==
    \/ /\ msgs' = msgs \cup {[kind |-> MSG_REQ, val |-> 1]}
       /\ node' = [node EXCEPT !.logs = Append(@, [kind |-> LOG_NORMAL, idx |-> 1])]
    \/ /\ msgs' = msgs \cup {[kind |-> MSG_REP, ok |-> TRUE]}
       /\ node' = [node EXCEPT !.logs = Append(@, [kind |-> LOG_ROLLBACK])]
    \/ /\ \E m \in msgs : m.kind = MSG_REQ /\ m.val = 1
       /\ UNCHANGED <<msgs, node>>

Inv == Len(node.logs) <= 3
Bound == Len(node.logs) <= 2
====
"#;
    let cfg = r#"
CONSTANTS
    MSG_REQ = MSG_REQ
    MSG_REP = MSG_REP
    LOG_NORMAL = LOG_NORMAL
    LOG_ROLLBACK = LOG_ROLLBACK
INIT Init
NEXT Step
INVARIANT Inv
CONSTRAINT Bound
CHECK_DEADLOCK FALSE
"#;
    assert_eq!(run_check(tla, cfg), Outcome::Ok);
}

#[test]
fn sum_field_access_resolves_unresolved_variant_field_type() {
    // Regression for vanlightly/bookkeeper-tlaplus BookKeeperProtocol:
    // Accessing `.peer` on a sum of tagged structs must propagate the concrete field
    // type (`Peers`) to a variant whose `.peer` field was still an unresolved type var.
    let tla = r#"
---- MODULE SumFieldUnify ----
EXTENDS Naturals
CONSTANTS Peers, REQ, REP
VARIABLE msgs

MakeEmpty(s) == { [type |-> REP, peer |-> p, ok |-> TRUE] : p \in s }

Init == msgs = [m \in {} |-> 0]

Step ==
    \/ \E p \in Peers :
        msgs' = [m \in DOMAIN msgs \cup {[type |-> REQ, peer |-> p]} |-> 1]
    \/ /\ msgs' = [m \in DOMAIN msgs \cup MakeEmpty({}) |-> 1]

Inv == \A m \in DOMAIN msgs : m.peer \in Peers
====
"#;
    let cfg = r#"
CONSTANTS
    Peers = {p1, p2}
    REQ = REQ
    REP = REP
INIT Init
NEXT Step
INVARIANT Inv
CHECK_DEADLOCK FALSE
"#;
    assert_eq!(run_check(tla, cfg), Outcome::Ok);
}

#[test]
fn concrete_record_set_field_widens_for_sentinel_and_seq() {
    // Regression for vanlightly/vsr-tlaplus VR_STATE_TRANSFER & bookkeeper BookKeeperProtocol:
    // Declared RecordSet fields (`dest: Nat`, `log: [Nat -> Entry]`) widen to `Option<Nat>`,
    // `Sum(Nat | Atom)`, or `Seq<Entry>` when record literals/EXCEPTs supply a sentinel,
    // model value, or sequence, and sibling struct variants in a sum align their shared fields.
    let tla = r#"
---- MODULE ConcreteRecordWidening ----
EXTENDS Naturals, Sequences
CONSTANTS Nil, AnyDest, M1, M2
VARIABLE msgs

Entry == [v: 1..2]
Msg1 == [type: {M1}, dest: Nat, log: [Nat -> Entry]]
Msg2 == [type: {M2}, dest: Nat, extra: 1..2]

Init == msgs = {}

Step ==
    \/ msgs' = msgs \cup {[type |-> M1, dest |-> Nil, log |-> <<[v |-> 1]>>]}
    \/ msgs' = msgs \cup {[type |-> M2, dest |-> AnyDest, extra |-> 1]}
    \/ /\ \E m \in msgs : m.dest = AnyDest \/ m.dest = 1
       /\ UNCHANGED msgs

Inv == \A m \in msgs : m.type \in {M1, M2}
====
"#;
    let cfg = r#"
CONSTANTS
    Nil = Nil
    AnyDest = AnyDest
    M1 = M1
    M2 = M2
INIT Init
NEXT Step
INVARIANT Inv
CHECK_DEADLOCK FALSE
"#;
    assert_eq!(run_check(tla, cfg), Outcome::Ok);
}

#[test]
fn domain_of_concrete_seq_resolves_helper_return_without_diagnostic() {
    // Regression for microsoft/ccf consistency specs (`CommittedEventIndexes`):
    // `DOMAIN seq` on a concrete `Seq<T>` must infer `Set<Int>` without leaving an
    // unresolved `Ty::Var` diagnostic on helper return types.
    let tla = r#"
---- MODULE ConcreteSeqDomain ----
EXTENDS Naturals, Sequences
VARIABLE hist

Indexes == { i \in DOMAIN hist : hist[i] > 0 }

Init == hist = <<1, 2>>
Next == UNCHANGED hist
Inv == 1 \in Indexes
====
"#;
    let cfg = r#"
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
"#;
    let out =
        migrate_str(tla, Some(cfg), &MigrateOptions::default()).expect("migration should succeed");
    assert!(out.diagnostics.is_empty(), "unexpected diagnostics: {:?}", out.diagnostics);
    assert_eq!(run_check(tla, cfg), Outcome::Ok);
}

#[test]
fn case_guards_and_arm_sets_cluster_bare_model_values() {
    // Regression for vanlightly/kafka-tlaplus kafka_transactions (`ValidPrevTxnStates`):
    // Bare model values compared to the same scrutinee across CASE guards and returned
    // across CASE arm sets must share one model-value carrier type.
    let tla = r#"
---- MODULE CaseMvClustering ----
CONSTANTS Empty, Ongoing, PrepareCommit, PrepareAbort, Dead, IllegalState
VARIABLE st

ValidPrev(s) ==
    CASE s = Empty         -> {Empty}
      [] s = Ongoing       -> {Empty, Ongoing}
      [] s = PrepareCommit -> {Ongoing}
      [] s = PrepareAbort  -> {Ongoing}
      [] s = Dead          -> {PrepareCommit, PrepareAbort}
      [] OTHER             -> {IllegalState}

Init == st = Empty
Next == \E nxt \in {Empty, Ongoing, PrepareCommit, PrepareAbort, Dead} :
            st \in ValidPrev(nxt) /\ st' = nxt
Inv == st \in {Empty, Ongoing, PrepareCommit, PrepareAbort, Dead}
====
"#;
    let cfg = r#"
CONSTANTS
    Empty = Empty
    Ongoing = Ongoing
    PrepareCommit = PrepareCommit
    PrepareAbort = PrepareAbort
    Dead = Dead
    IllegalState = IllegalState
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
"#;
    assert_eq!(run_check(tla, cfg), Outcome::Ok);
}
