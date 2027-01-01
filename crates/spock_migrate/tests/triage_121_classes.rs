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

