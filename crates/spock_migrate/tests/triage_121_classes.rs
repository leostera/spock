//! Regressions for the #121 migration triage classes:
//! PARSE_SYNTAX (record fields named like set keywords), TLC_POSTCONDITION,
//! INIT_PLACEHOLDER (IF-selected init operators) and STRUCT_UPDATE_PLACEHOLDER
//! (record-style field update on a string-keyed function).

use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

fn check_clean(code: &str) -> String {
    let program = spock_types::load("triage.spock", code, None)
        .unwrap_or_else(|diags| panic!("load failed: {diags:?}\n{code}"));
    let report = check(&program, &Options { workers: 1, ..Options::exact() });
    assert_eq!(report.outcome, Outcome::Ok, "{:?}\n{code}", report.outcome);
    code.to_string()
}

fn migrate_clean(spec: &str, cfg: &str) -> String {
    let m = migrate_str(spec, Some(cfg), &MigrateOptions::default())
        .unwrap_or_else(|err| panic!("migrate failed: {err}"));
    assert!(
        m.typecheck_errors.is_empty(),
        "typecheck errors: {:?}\n{}",
        m.typecheck_errors,
        m.code
    );
    check_clean(&m.code)
}

#[test]
fn set_keyword_record_fields_parse_in_record_sets() {
    // VSR.tla: `log: [Nat |-> LogEntryType]` inside a set of records. The
    // grammar lexes `Nat`/`Int`/`STRING`/`BOOLEAN`/`Real` as set tokens, but
    // TLA+ also allows them as record field names.
    for field in ["Nat", "Int", "STRING", "BOOLEAN", "Real"] {
        let spec = format!(
            "---- MODULE S ----\nEXTENDS Naturals\nRec == [a: {{1}}, log: [{field} |-> Int]]\n===="
        );
        let module =
            spock_migrate::parse::parse_tla(&spec).unwrap_or_else(|err| panic!("{field}: {err}"));
        let rec = module.defs.iter().find(|d| d.name == "Rec").expect("Rec definition");
        let fields = match &rec.body.kind {
            spock_migrate::ast::ExprKind::RecordSet(fields) => fields,
            other => panic!("expected record set, got {other:?}"),
        };
        assert_eq!(fields.len(), 2, "{field}: {fields:?}");
        assert_eq!(fields[1].0, "log", "outer field name");
        let nested = match &fields[1].1.kind {
            spock_migrate::ast::ExprKind::RecordLit(fs) => fs,
            other => panic!("{field}: expected record literal, got {other:?}"),
        };
        assert_eq!(nested.len(), 1, "{field}: {nested:?}");
        assert_eq!(nested[0].0, field, "{field}: field name must be preserved");
    }
}

#[test]
fn postcondition_is_accepted_without_changing_the_transition_system() {
    let spec = "---- MODULE P ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nSafe == x >= 0\nPost == TRUE\n====\n";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Safe\nPOSTCONDITION Post\nCHECK_DEADLOCK FALSE";
    let code = migrate_clean(spec, cfg);
    assert!(code.contains("init = State::init"), "{code}");
    assert!(code.contains("next = State::next"), "{code}");
}

#[test]
fn periodic_cfg_operator_is_accepted() {
    let spec = "---- MODULE P ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nSafe == x >= 0\nStats == TRUE\n====\n";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Safe\n_PERIODIC Stats\nCHECK_DEADLOCK FALSE";
    let code = migrate_clean(spec, cfg);
    assert!(code.contains("init = State::init"), "{code}");
}

#[test]
fn if_selected_init_operators_initialize_every_field() {
    // EtcdBinding.tla: `Init0 == /\ IF Bootstrapped THEN BootInit ELSE Init /\ i = 1`.
    // Expanding both arms keeps every variable assigned instead of emitting a
    // `/* TODO: init ... */` placeholder.
    let spec = r#"---- MODULE I ----
EXTENDS Naturals
CONSTANT Bootstrapped
VARIABLE currentTerm, voteFor, i
BootInit == /\ currentTerm = 1 /\ voteFor = "first"
Init == /\ currentTerm = 0 /\ voteFor = "nil"
Init0 == /\ IF Bootstrapped THEN BootInit ELSE Init
         /\ i = 1
Next == UNCHANGED <<currentTerm, voteFor, i>>
===="#;
    for boot in ["TRUE", "FALSE"] {
        let cfg = format!("INIT Init0\nNEXT Next\nCONSTANT Bootstrapped = {boot}\n");
        let code = migrate_clean(spec, &cfg);
        assert!(!code.contains("TODO: init"), "placeholder left:\n{code}");
        assert!(code.contains("let current_term"), "{code}");
        assert!(code.contains("let vote_for"), "{code}");
    }
}

#[test]
fn field_style_except_updates_a_string_keyed_function() {
    // LeapFrog.tla: `[keyValueStores EXCEPT !.coloA[newKey].value = newValue]`
    // where `keyValueStores` is `[{"coloA", "coloB"} -> [KEYS -> Record]]`.
    let spec = r#"---- MODULE E ----
EXTENDS Naturals
CONSTANTS KEYS, Values
COLOS == {"coloA", "coloB"}
VARIABLE stores
Init == stores = [c \in COLOS |-> [k \in KEYS |-> [value |-> "null", count |-> 0]]]
Next == stores' = [stores EXCEPT !.coloA[First].value = "v",
                                 !.coloA[First].count = 1]
First == CHOOSE k \in KEYS : TRUE
===="#;
    let cfg = "INIT Init\nNEXT Next\nCONSTANT KEYS = {\"k1\", \"k2\"}\nCONSTANT Values = {\"v\"}\n";
    let code = migrate_clean(spec, cfg);
    assert!(!code.contains("TODO: Struct"), "struct placeholder left:\n{code}");
    assert!(!code.contains("..self.stores"), "record spread on a map:\n{code}");
}

#[test]
fn option_containers_unwrap_for_domain_index_len_and_membership() {
    // A sentinel `None` collapses a state variable to `Option<T>`. Consumers
    // that operate on the container (DOMAIN, indexing, Len, `\in Seq(S)`)
    // must see the container, not the option.
    let spec = r#"---- MODULE D ----
EXTENDS Naturals, Sequences
CONSTANT None
VARIABLES log, segs
Init == /\ log = None
        /\ segs = [i \in 1..1 |-> None]
Next == /\ log' = (IF Cardinality(DOMAIN log) = 0
                  THEN [i \in 1..1 |-> [v |-> 1]]
                  ELSE log)
        /\ segs' = [segs EXCEPT ![1] = (IF Len(segs[1]) = 0 THEN <<1>> ELSE segs[1])]
        /\ \E id \in DOMAIN log : id > 0
        /\ \A s \in {segs[1]} : s \in Seq({1})
===="#;
    let cfg = "INIT Init\nNEXT Next\nCONSTANT None = None\n";
    let m = migrate_str(spec, Some(cfg), &MigrateOptions::default())
        .unwrap_or_else(|err| panic!("migrate failed: {err}"));
    assert!(m.typecheck_errors.is_empty(), "{:?}\n{}", m.typecheck_errors, m.code);
    assert!(!m.code.contains("has no method keys"), "{}", m.code);
    assert!(!m.code.contains("can't be indexed"), "{}", m.code);
    check_clean(&m.code);
}

#[test]
fn int_keyed_function_reads_back_into_sequence_layout() {
    // A TLA+ sequence is a function on `1..Len`; ObjWAL's
    // `PrefixTrimmedEntries` returns `[pos \in remaming |-> entries[pos]]`
    // which must read back as `Seq<EntryType>`.
    let spec = r#"---- MODULE M ----
EXTENDS Naturals, Sequences
VARIABLES entries, snap
Trim(es, s) ==
    LET remaming == { pos \in DOMAIN es : es[pos] > s }
    IN [pos \in remaming |-> es[pos]]
Init == /\ entries = [i \in 1..3 |-> i]
        /\ snap = 0
Next == /\ entries' = Trim(entries, snap)
        /\ snap' = (IF snap < 3 THEN snap + 1 ELSE snap)
===="#;
    let cfg = "INIT Init\nNEXT Next\n";
    let code = migrate_clean(spec, cfg);
    assert!(!code.contains("expected `Seq<Int>`"), "{code}");
    check_clean(&code);
}

#[test]
fn sum_variant_payload_absorbed_into_tagged_enum_is_dropped() {
    // RaftBinding's `DataMsgVal` sum referenced `Rec3`/`Rec8` payload structs
    // that the clash pass absorbed into a tagged enum, leaving dangling names.
    let spec = r#"---- MODULE M ----
EXTENDS Naturals
VARIABLES msgs
Init == msgs = {[type |-> "a", x |-> 1], [type |-> "b", y |-> "s"]}
Next == msgs' = {m \in msgs : TRUE}
===="#;
    let cfg = "INIT Init\nNEXT Next\n";
    let code = migrate_clean(spec, cfg);
    assert!(!code.contains("there's no type"), "{code}");
    check_clean(&code);
}

#[test]
fn option_int_membership_in_nat_is_false_for_the_absent_value() {
    // A sentinel-collapsed `Option<Int>` compared against `Nat` must not
    // compare the option itself: `None` is not a natural number.
    let spec = r#"---- MODULE M ----
EXTENDS Naturals, Sequences
CONSTANT NULL
Terms == Nat
Lsns == Nat
VARIABLES th
REC == [term |-> 0, lsn |-> 1]
Rec2 == [term |-> 0, lsn |-> NULL]
Range(f) == {f[x] : x \in DOMAIN f}
Init == th = <<REC, Rec2>>
IsTh(s) == \A e \in Range(s) : e.term \in Terms /\ e.lsn \in Lsns
Next == /\ (IsTh(th) => TRUE) /\ th' = th
===="#;
    let cfg = "INIT Init\nNEXT Next\nCONSTANT NULL = NULL\n";
    let code = migrate_clean(spec, cfg);
    assert!(!code.contains("expected `Option<Int>`, found `Int`"), "{code}");
    assert!(code.contains("match"), "{code}");
    assert!(code.contains("Some(_opt_v)"), "{code}");
    check_clean(&code);
}

#[test]
fn empty_function_operator_re_emits_at_the_consumer_map_type() {
    // `EmptyF == [x \in {} |-> 42]` has no intrinsic key type; each consumer
    // (e.g. neon's `votes: Map<Acceptors, Vote>`) supplies one.
    let spec = r#"---- MODULE M ----
EXTENDS Naturals
CONSTANT EmptyF0
EmptyF == [x \in {} |-> 42]
VARIABLES f
Init == f = EmptyF
Next == UNCHANGED f
===="#;
    let cfg = "INIT Init\nNEXT Next\nCONSTANT EmptyF0 = EmptyF0\n";
    let code = migrate_clean(spec, cfg);
    assert!(!code.contains("expected `Map"), "{code}");
    check_clean(&code);
}

#[test]
fn unchanged_expands_a_tuple_operator_inside_an_action_case() {
    // hudi writes `ELSE UNCHANGED lock_vars` inside an IF inside a LET before
    // an action CASE, where `lock_vars == << table_lock, fg_lock >>`.
    let spec = r#"---- MODULE M ----
EXTENDS Naturals
VARIABLES table_lock, fg_lock, writer
lock_vars == << table_lock, fg_lock >>
Init == /\ table_lock = 0 /\ fg_lock = 0 /\ writer = 0
Next == CASE writer = 0 -> LET unlocked == 1
                                IN writer' = 1
                                   /\ IF unlocked = 1 THEN TRUE ELSE UNCHANGED lock_vars
         [] OTHER -> writer' = 0
        /\ UNCHANGED << table_lock, fg_lock >>
===="#;
    let cfg = "INIT Init\nNEXT Next\n";
    let m = migrate_str(spec, Some(cfg), &MigrateOptions::default())
        .unwrap_or_else(|err| panic!("migrate failed: {err}"));
    assert!(m.typecheck_errors.is_empty(), "{:?}\n{}", m.typecheck_errors, m.code);
    assert!(!m.code.contains("_unresolved_tla_expression"), "{}", m.code);
    assert!(m.code.contains("table_lock"), "{}", m.code);
}

#[test]
fn option_sum_projects_onto_a_variant_option() {
    // SwarmKit's `node |-> IF vslot \in Node THEN vslot ELSE None` reads an
    // `Option<Node \cup Slot>` as an `Option<Node>`.
    let spec = r#"---- MODULE M ----
EXTENDS Naturals
CONSTANTS n1, unassigned
Node == {n1}
Slot == 1..2
VARIABLES vslot, node
Init == /\ vslot \in Node \cup Slot \cup {unassigned}
        /\ node \in Node \cup {unassigned}
Next == /\ node' = IF vslot \in Node THEN vslot ELSE unassigned
        /\ vslot' = vslot
===="#;
    let cfg = "INIT Init\nNEXT Next\nCONSTANT n1 = n1\nCONSTANT unassigned = unassigned\n";
    let m = migrate_str(spec, Some(cfg), &MigrateOptions::default())
        .unwrap_or_else(|err| panic!("migrate failed: {err}"));
    assert!(
        !m.typecheck_errors.iter().any(|e| e.contains("Option<Node>")),
        "{:?}\n{}",
        m.typecheck_errors,
        m.code
    );
}

#[test]
fn option_sum_projects_onto_a_narrower_sum() {
    // SwarmKit's `slot |-> IF vslot \in Slot THEN vslot ELSE GLOBAL` reads
    // `Option<Node \cup Slot \cup {unassigned}>` as the narrower `SlotVal`.
    let spec = r#"---- MODULE M ----
EXTENDS Naturals
CONSTANTS n1, unassigned
Node == {n1}
Slot == 1..2
VARIABLES vslot, slot
Init == /\ vslot \in Node \cup Slot \cup {unassigned}
        /\ slot \in Slot \cup {unassigned}
Next == /\ slot' = IF vslot \in Slot THEN vslot ELSE unassigned
        /\ vslot' = vslot
===="#;
    let cfg = "INIT Init\nNEXT Next\nCONSTANT n1 = n1\nCONSTANT unassigned = unassigned\n";
    let m = migrate_str(spec, Some(cfg), &MigrateOptions::default())
        .unwrap_or_else(|err| panic!("migrate failed: {err}"));
    assert!(
        !m.typecheck_errors.iter().any(|e| e.contains("found `UnionVal")),
        "{:?}\n{}",
        m.typecheck_errors,
        m.code
    );
}

#[test]
fn sentinel_collapsed_sets_and_sum_membership_model_check() {
    // SwarmKit's shape: a sentinel-collapsed `node: Option<Node>` field in a
    // record, a `{t.node : t \in running}` projection compared to `Node`, a
    // sum tested against `Nat`, and `Slot \ VSlotsOf(sid)` where the vslots
    // are `Option<Node \cup Slot \cup {unassigned}>`.
    let spec = r#"---- MODULE M ----
EXTENDS Naturals
CONSTANTS n1, t1, unassigned
Node == {n1}
Slot == 1..2
TaskId == {t1}
VARIABLES tasks, services
Task == [id: TaskId, node: Node \cup {unassigned}, slot: Slot \cup {unassigned}]
Spec0 == [replicas: Nat \cup {unassigned}, remove: BOOLEAN]
Replicas(sid) == services[sid].replicas \in Nat
VSlotsOf(sid) == { t.slot : t \in { x \in tasks : x.slot /= unassigned } }
UnusedVSlot(sid) == IF Replicas(sid) THEN Slot \ VSlotsOf(sid) ELSE Node \ VSlotsOf(sid)
Init == /\ tasks = {}
        /\ services = [s1 \in {"s1"} |-> [replicas |-> 1, remove |-> FALSE]]
Add == /\ Replicas("s1") /\ services["s1"].replicas > 0
       /\ \E slot \in UnusedVSlot("s1") :
            \E id \in TaskId :
              tasks' = tasks \cup {[id |-> id, node |-> unassigned, slot |-> slot]}
       /\ services' = services
Done == /\ tasks /= {}
        /\ \A t \in tasks : t.node /= unassigned
       /\ services' = services
Next == Add \/ Done
Inv == Replicas("s1") => services["s1"].replicas \in Nat
===="#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\nCONSTANT n1 = n1\nCONSTANT t1 = t1\nCONSTANT unassigned = unassigned\n";
    let code = migrate_clean(spec, cfg);
    assert!(!code.contains("_unresolved_tla_expression"), "{code}");
}

#[test]
fn sentinel_projection_preserves_membership_and_equality() {
    let spec = r"---- MODULE M ----
EXTENDS Naturals
CONSTANTS Node, t1, t2, None
TaskId == {t1, t2}
VARIABLES tasks, n
Task == [id: TaskId, node: Node \cup {None}]
Init == /\ tasks = {[id |-> t1, node |-> None]}
        /\ n = 0
Next == /\ n = 0
        /\ \E node \in Node : tasks' = tasks \cup {[id |-> t2, node |-> node]}
        /\ n' = 1
Safe == /\ \A node \in Node : (node \in { t.node : t \in tasks }) = (n = 1)
        /\ \A node \in Node : (node \notin { t.node : t \in tasks }) = (n = 0)
        /\ ~({ t.node : t \in tasks } = Node)
        /\ \A t \in tasks : t.node \in { u.node : u \in tasks }
        /\ \A t \in tasks : ~(t.node \notin { u.node : u \in tasks })
====";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Safe\nCHECK_DEADLOCK FALSE\nCONSTANTS Node = {n1}\nt1 = t1\nt2 = t2\nNone = None\n";
    for optimize in [true, false] {
        let out = migrate_str(spec, Some(cfg), &MigrateOptions { optimize, ..Default::default() })
            .unwrap();
        assert!(out.typecheck_errors.is_empty(), "{:?}\n{}", out.typecheck_errors, out.code);
        let program = spock_types::load("sentinel.spock", &out.code, None).unwrap();
        let report = check(&program, &Options { workers: 1, ..Options::exact() });
        assert_eq!(report.outcome, Outcome::Ok, "{}", out.code);
        assert_eq!(report.distinct, 2, "{}", out.code);
    }
}

#[test]
fn a_guard_that_needs_a_let_binding_keeps_later_guards_in_source_order() {
    // SwarmKit's `ProgressTask`: the transition test needs the LET `t2`, and
    // `IsUp(t.node)` comes after it. Hoisting `IsUp` above the transition test
    // makes it look up `unassigned` for a task whose transition does not
    // apply, failing the whole step.
    let spec = r#"---- MODULE M ----
EXTENDS Naturals
CONSTANTS n1, unassigned
Node == {n1}
VARIABLES tasks, nodes
IsUp(n) == nodes[n] = "up"
Task == [id: Int, status: Int, node: Node \cup {unassigned}]
Init == /\ tasks = {[id |-> 1, status |-> 5, node |-> unassigned],
                   [id |-> 2, status |-> 0, node |-> n1]}
        /\ nodes = [n \in Node |-> "up"]
Progress == /\ \E t \in tasks :
              LET t2 == [t EXCEPT !.status = t.status + 1] IN
              /\ <<t.status, t2.status>> \in {<<0, 1>>}
              /\ IsUp(t.node)
              /\ tasks' = {t2}
           /\ nodes' = nodes
Stop == /\ UNCHANGED <<tasks, nodes>>
Next == Progress \/ Stop
Safe == TRUE
===="#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Safe\nCHECK_DEADLOCK FALSE\nCONSTANT n1 = n1\nCONSTANT unassigned = unassigned\n";
    let code = migrate_clean(spec, cfg);
    assert!(!code.contains("_unresolved_tla_expression"), "{code}");
}
