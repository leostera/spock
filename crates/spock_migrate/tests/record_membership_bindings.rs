//! Compare constructed records against the domains given to the operator.
//! Java TLC rejects the first out-of-domain owner even when the storage
//! representation can also hold it.
use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

#[derive(Debug)]
enum Expected {
    Holds(u64, u64),
    InitialViolation,
    RecordViolation,
    ArgumentError,
}
use Expected::*;

fn assert_case(tla: &str, cfg: &str, expected: Expected) {
    for optimize in [true, false] {
        let result =
            migrate_str(tla, Some(cfg), &MigrateOptions { optimize, ..Default::default() })
                .unwrap();
        let context =
            format!("optimize={optimize}, expected {expected:?}\n{tla}\n{cfg}\n{}", result.code);
        assert!(result.typecheck_errors.is_empty(), "{context}\n{:?}", result.typecheck_errors);
        let program = spock_types::load("record.spock", &result.code, None).unwrap();
        assert_eq!(program.model.invariants.len(), 1, "{context}");
        let report = check(&program, &Options { workers: 1, ..Options::exact() });
        assert!(report.unchecked.is_empty(), "{context}\n{:?}", report.unchecked);
        let counts = (report.distinct, report.generated);
        match (&expected, &report.outcome) {
            (Holds(d, g), Outcome::Ok) => assert_eq!(counts, (*d, *g), "{context}"),
            (InitialViolation | RecordViolation, Outcome::InvariantViolated { name, trace }) => {
                let states = if matches!(expected, InitialViolation) { 1 } else { 2 };
                assert_eq!(name, "State::inv", "{context}");
                assert_eq!(counts, (states, states), "{context}");
                assert_eq!(trace.len(), states as usize, "{context}");
            }
            (ArgumentError, Outcome::Error { trace, .. }) => assert_eq!(trace.len(), 1),
            _ => panic!("{context}\n{report:?}"),
        }
    }
}

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\n";

const RECORD: &str = r#"
---- MODULE T ----
EXTENDS Integers
Workers == {"w1", "w2"}
Mk(w) == [type |-> "a", o |-> w]
Locks == [type : {"a"}, o : Workers]
Msg == Locks \cup [type : {"b"}, n : {0, 1}]
VARIABLE owner
Init == owner = {init}
Next == owner' = owner
Inv == {inv}
====
"#;

fn record(init: &str, inv: &str, expected: Expected) {
    let tla = RECORD.replace("{init}", init).replace("{inv}", inv);
    assert_case(&tla, "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n", expected);
}

const VALID: &str = r#""w1""#;
const INVALID: &str = r#""none""#;
const INLINE_MSG: &str = r#"[type |-> "a", o |-> owner] \in Msg"#;

const POOL_MODEL: &str = r#"---- MODULE BoundDomain ----
EXTENDS Integers
CONSTANT Pool
VARIABLE owner
Init == owner = "w1"
Next == owner' = "none"
{property}
===="#;

const POOL_CFG: &str = r#"CONSTANT Pool = {"w1", "w2"}
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
"#;

#[test]
fn declared_string_domains_survive_record_field_bindings() {
    // The enum must be able to store "none" without adding it to Pool.
    let member = r#"[type |-> "a", o |-> owner] \in ([type : {"a"}, o : W] \cup [type : {"b"}, n : {0, 1}])"#;
    let local = POOL_MODEL.replace("{property}", &format!("Inv == LET W == Pool IN {member}"));
    let declared = local.replace("CONSTANT Pool", r#"Pool == {"w1", "w2"}"#);
    let parameter =
        POOL_MODEL.replace("{property}", &format!("Check(W) == {member}\nInv == Check(Pool)"));
    let stored = POOL_MODEL
        .replace("{property}", &format!("Inv == {member}"))
        .replace("o : W", "o : allowed")
        .replace("VARIABLE owner", "VARIABLES owner, allowed")
        .replace(r#"owner = "w1""#, r#"owner = "w1" /\ allowed = Pool"#)
        .replace(r#"owner' = "none""#, r#"owner' = "none" /\ allowed' = allowed"#);
    let quantified =
        POOL_MODEL.replace("{property}", &format!(r"Inv == \E W \in {{Pool}} : {member}"));
    for (tla, cfg) in [
        (declared, "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n"),
        (local, POOL_CFG),
        (parameter, POOL_CFG),
        (stored, POOL_CFG),
        (quantified, POOL_CFG),
    ] {
        assert_case(&tla, cfg, Expected::RecordViolation);
        assert_case(&tla.replace(r#""none""#, r#""w2""#), cfg, Holds(2, 3));
    }
}

#[test]
fn configured_string_domains_cannot_widen_inside_a_computed_set() {
    // Inference adds "none" to Pool's representation to store the successor.
    // Reading that enum in Workers would admit "none" even in the initial state.
    let tla = RECORD
        .replace(
            r#"Workers == {"w1", "w2"}"#,
            "CONSTANT Pool\nWorkers == IF TRUE THEN Pool ELSE {}",
        )
        .replace("{inv}", INLINE_MSG)
        .replace("owner = {init}", r"owner \in Pool")
        .replace("owner' = owner", r#"owner' = "none""#);
    let cfg = format!("CONSTANT Pool = {{\"w1\"}}\n{CFG}");
    let other_branch = tla.replace("IF TRUE THEN Pool ELSE {}", "IF FALSE THEN {} ELSE Pool");
    for model in [tla, other_branch] {
        assert_case(&model, &cfg, RecordViolation);
        assert_case(&model.replace(INVALID, VALID), &cfg, Holds(1, 2));
    }
}

#[test]
fn record_membership_uses_the_configured_domain_and_avoids_capture() {
    let cfg = format!("CONSTANT Locks <- Actual\n{CFG}CHECK_DEADLOCK FALSE\n");
    let tla = RECORD
        .replace("VARIABLE owner", "Actual == [type : {\"a\"}, o : {\"none\"}]\nVARIABLE owner")
        .replace("{inv}", INLINE_MSG);
    assert_case(&tla.replace("{init}", VALID), &cfg, InitialViolation);
    assert_case(&tla.replace("{init}", INVALID), &cfg, Holds(1, 2));

    // The inner M ranges over records. The outer m supplies the field.
    let filter =
        r#"\A m \in {owner} : [o |-> m] \in {M \in [o : {"none", "w1"}] : M.o \in Workers}"#;
    record(INVALID, filter, InitialViolation);
    record(VALID, filter, Holds(1, 2));
}

#[test]
fn record_domain_argument_is_evaluated_even_when_the_tag_mismatches() {
    let query = r#"Check(W) == [type |-> "z", o |-> owner] \in ([type : {"a"}, o : W] \cup [type : {"b"}, n : {0, 1}])
Inv == Check({IF 1 \div 0 = 0 THEN "w1" ELSE "w2"})"#;
    let tla = POOL_MODEL.replace("{property}", query);
    assert_case(&tla, POOL_CFG, ArgumentError);
    let guarded = tla.replace("Inv == Check", r"Inv == TRUE \/ Check");
    assert_case(&guarded, POOL_CFG, Holds(2, 3));
}
