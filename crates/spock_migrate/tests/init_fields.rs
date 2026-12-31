//! Initial-state predicates may reject candidates before constructing State.
//! Compare the optimized helpers with ordinary methods, including demand order.

use spock_engine::{Options, check};
use spock_migrate::{MigrateOptions, migrate_str};

fn check_migrated(code: &str) -> spock_engine::Report {
    let program = spock_types::load_all("migrated.spock", code, None)
        .unwrap_or_else(|errs| panic!("typecheck failed:\n{code}\nerrors: {errs:?}"));
    let report = check(&program, &Options { workers: 1, ..Options::exact() });
    assert!(report.unchecked.is_empty(), "{report:?}");
    report
}

fn migrate_and_check(tla: &str, cfg: &str) -> (String, spock_engine::Report) {
    let code = migrate_str(tla, Some(cfg), &MigrateOptions::default()).expect("migrates").code;
    let report = check_migrated(&code);
    (code, report)
}

#[test]
fn migrate_init_state_predicate_passes_fields_without_interning_state() {
    // MCBakery-style inductive invariant: `Init` starts from `Inv == TypeOK /\ IInv`, where `IInv`
    // calls a parameterized state helper `Before(i, j)` and is also checked as an `INVARIANT`.
    let tla = r#"
---- MODULE MiniBakery ----
EXTENDS Naturals
CONSTANT N
VARIABLES pc, num, flag
vars == <<pc, num, flag>>
Procs == 1..N
TypeOK == /\ pc \in [Procs -> {"ncs", "wait", "cs"}]
          /\ num \in [Procs -> 0..2]
          /\ flag \in [Procs -> BOOLEAN]
Before(i, j) == /\ num[i] > 0
                /\ (pc[j] = "ncs" \/ num[i] < num[j] \/ (num[i] = num[j] /\ i < j))
IInv == \A i \in Procs :
          /\ (pc[i] \in {"wait", "cs"} => num[i] > 0)
          /\ (pc[i] = "wait" => flag[i])
          /\ (pc[i] = "cs" => \A j \in Procs \ {i} : Before(i, j))
Inv == TypeOK /\ IInv
Step(p) == \/ /\ pc[p] = "ncs"
              /\ pc' = [pc EXCEPT ![p] = "ncs"]
              /\ UNCHANGED <<num, flag>>
           \/ /\ pc[p] = "cs"
              /\ pc' = [pc EXCEPT ![p] = "ncs"]
              /\ num' = [num EXCEPT ![p] = 0]
              /\ UNCHANGED flag
Next == \E p \in Procs : Step(p)
ISpec == Inv /\ [][Next]_vars
====
"#;
    let cfg = "SPECIFICATION ISpec\nCONSTANT N = 2\nINVARIANTS TypeOK Inv\nCHECK_DEADLOCK FALSE\n";

    // Optimized migration must avoid constructing `init_state` before checking `IInv`.
    let (opt_code, opt_report) = migrate_and_check(tla, cfg);
    assert_eq!(opt_report.outcome, spock_engine::Outcome::Ok, "{opt_code}");
    assert!(
        !opt_code.contains("let init_state = State"),
        "expected init predicate to pass fields directly without `let init_state`:\n{opt_code}"
    );
    assert!(opt_code.contains("fn i_inv_fields("), "{opt_code}");
    assert!(opt_code.contains("fn before_fields("), "{opt_code}");
    assert!(opt_code.contains("fn i_inv(self) -> Bool"), "{opt_code}");
    assert!(opt_code.contains("fn inv(self) -> Bool"), "{opt_code}");

    // Unoptimized migration must agree on exact distinct/generated counts.
    let raw_opts = MigrateOptions { optimize: false, ..MigrateOptions::default() };
    let raw_out = migrate_str(tla, Some(cfg), &raw_opts).expect("raw migrate");
    assert!(raw_out.typecheck_errors.is_empty(), "{:?}", raw_out.typecheck_errors);
    let raw_report = check_migrated(&raw_out.code);
    assert_eq!(raw_report.outcome, spock_engine::Outcome::Ok);
    assert_eq!(opt_report.distinct, raw_report.distinct, "{opt_code}");
    assert_eq!(opt_report.generated, raw_report.generated, "{opt_code}");
    assert!(opt_report.distinct > 0 && opt_report.distinct < 3 * 3 * 3 * 3 * 2 * 2);

    // Negative control 1: breaking `Step` so a transition violates `Inv` must still fail.
    let broken_step = tla.replace(
        "pc' = [pc EXCEPT ![p] = \"ncs\"]\n              /\\ UNCHANGED <<num, flag>>",
        "pc' = [pc EXCEPT ![p] = \"cs\"]\n              /\\ num' = [num EXCEPT ![p] = 0]\n              /\\ UNCHANGED flag",
    );
    let (broken_code, broken_report) = migrate_and_check(&broken_step, cfg);
    assert!(
        matches!(broken_report.outcome, spock_engine::Outcome::InvariantViolated { .. }),
        "expected invariant violation on broken transition, got {:?}\n{broken_code}",
        broken_report.outcome
    );

    // Negative control 2: tightening the init predicate rejects more initial candidates identically.
    let tighter_init = tla.replace("num[i] > 0)", "num[i] > 5)");
    let (tighter_code, tighter_report) = migrate_and_check(&tighter_init, cfg);
    assert_eq!(tighter_report.outcome, spock_engine::Outcome::Ok, "{tighter_code}");
    assert!(tighter_report.distinct < opt_report.distinct, "{tighter_code}");
    assert_eq!(
        tighter_report.distinct,
        check_migrated(
            &migrate_str(&tighter_init, Some(cfg), &raw_opts).expect("raw tighter").code
        )
        .distinct,
        "{tighter_code}"
    );
}

#[test]
fn migrate_init_state_predicate_handles_hoisted_assigns_and_param_shadowing() {
    // Tests two edge cases together:
    // 1. Deterministic `assign` (`limit = 3`) referenced only by the init state predicate.
    // 2. Parameter name (`p`) colliding with a state variable name (`p`) while calling a helper
    //    (`ReadsP`) that reads the state variable `p`.
    let tla = r#"
---- MODULE ShadowInit ----
EXTENDS Naturals
VARIABLES p, limit
vars == <<p, limit>>
ReadsP == p < limit
Check(p) == ReadsP /\ p = 2
Init == /\ p \in 0..5
        /\ limit = 3
        /\ Check(2)
Next == p' = (p + 1) % limit /\ UNCHANGED limit
Spec == Init /\ [][Next]_vars
Inv == ReadsP
====
"#;
    let cfg = "SPECIFICATION Spec\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let (code, report) = migrate_and_check(tla, cfg);
    assert_eq!(report.outcome, spock_engine::Outcome::Ok, "{code}");
    assert!(!code.contains("let init_state = State"), "{code}");
    // Valid initial states are p \in {0, 1, 2} with limit = 3.
    assert_eq!(report.distinct, 3, "{code}");

    // Negative control: if `Check(2)` is changed to `Check(1)`, `p = 2` fails and 0 states pass init.
    let (empty_code, empty_report) = migrate_and_check(&tla.replace("Check(2)", "Check(1)"), cfg);
    assert_eq!(empty_report.outcome, spock_engine::Outcome::Ok, "{empty_code}");
    assert_eq!(empty_report.distinct, 0, "{empty_code}");
}

#[test]
fn migrate_init_field_helper_nested_binder_never_captures_state_field() {
    // Regression: `to_snake("Y")` collides with parameter `y`, so `fresh_local_name` renames it.
    // It must NOT pick `y_`, which is the state-field parameter name!
    // Uses stuttering `Next` so initial-state regressions cannot be masked by transitions.
    let tla = r#"
---- MODULE BinderCapture ----
EXTENDS Naturals
VARIABLE y_
Good(y) == \A Y \in 1..2 : y_ > Y + y
Init == y_ \in 0..5 /\ Good(1)
Next == UNCHANGED y_
Spec == Init /\ [][Next]_y_
====
"#;
    let cfg = "SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\n";
    let (opt_code, opt_report) = migrate_and_check(tla, cfg);
    let raw_opts = MigrateOptions { optimize: false, ..MigrateOptions::default() };
    let raw_out = migrate_str(tla, Some(cfg), &raw_opts).expect("raw migrate");
    assert!(
        raw_out.typecheck_errors.is_empty(),
        "{:?}\n{}",
        raw_out.typecheck_errors,
        raw_out.code
    );
    let raw_report = check_migrated(&raw_out.code);

    assert_eq!(opt_report.outcome, spock_engine::Outcome::Ok, "{opt_code}");
    assert!(!opt_code.contains("let init_state = State"), "{opt_code}");
    // Valid initial states: y_ > 2 + 1 => y_ \in {4, 5} (2 distinct states).
    assert_eq!(opt_report.distinct, 2, "{opt_code}");
    assert_eq!(opt_report.distinct, raw_report.distinct, "{opt_code}");
    assert_eq!(opt_report.generated, raw_report.generated, "{opt_code}");
}

#[test]
fn migrate_init_field_helper_preserves_evaluation_order_and_div_by_zero_errors() {
    let raw_opts = MigrateOptions { optimize: false, ..MigrateOptions::default() };

    // Case 1: non-state guard `x > 0` runs BEFORE `y = 1 \div x`, so `x = 0` must NOT divide by 0.
    let safe_tla = r#"
---- MODULE GuardBeforeDiv ----
EXTENDS Integers
VARIABLES x, y
vars == <<x, y>>
Good == x + y > 0
Init == x \in 0..2 /\ x > 0 /\ y = 1 \div x /\ Good
Next == UNCHANGED vars
Spec == Init /\ [][Next]_vars
====
"#;
    let cfg = "SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\n";
    let (opt_code, opt_report) = migrate_and_check(safe_tla, cfg);
    let raw_out = migrate_str(safe_tla, Some(cfg), &raw_opts).expect("raw migrate");
    let raw_report = check_migrated(&raw_out.code);
    assert_eq!(opt_report.outcome, spock_engine::Outcome::Ok, "{opt_code}");
    assert!(!opt_code.contains("let init_state = State"), "{opt_code}");
    assert_eq!(opt_report.distinct, 2, "{opt_code}");
    assert_eq!(opt_report.distinct, raw_report.distinct, "{opt_code}");

    // Case 2: `y = 1 \div x` has NO prior `x > 0` guard (only state predicate `Good`), so both
    // optimized and unoptimized must evaluate `1 / 0` and report the exact same error outcome!
    let err_tla = r#"
---- MODULE DivBeforeStatePred ----
EXTENDS Integers
VARIABLES x, y
vars == <<x, y>>
Good == x > 0
Init == x \in 0..2 /\ y = 1 \div x /\ Good
Next == UNCHANGED vars
Spec == Init /\ [][Next]_vars
====
"#;
    let (opt_err_code, opt_err_report) = migrate_and_check(err_tla, cfg);
    let raw_err_out = migrate_str(err_tla, Some(cfg), &raw_opts).expect("raw err migrate");
    let raw_err_report = check_migrated(&raw_err_out.code);
    assert!(!opt_err_code.contains("let init_state = State"), "{opt_err_code}");
    match (&opt_err_report.outcome, &raw_err_report.outcome) {
        (
            spock_engine::Outcome::Error { message: opt_msg, .. },
            spock_engine::Outcome::Error { message: raw_msg, .. },
        ) => {
            assert_eq!(opt_msg, raw_msg, "{opt_err_code}");
        }
        other => panic!("expected matching div-by-zero errors, got {other:?}\n{opt_err_code}"),
    }
}

#[test]
fn migrate_init_field_helper_supports_recursive_predicates_and_safe_fallbacks() {
    let raw_opts = MigrateOptions { optimize: false, ..MigrateOptions::default() };

    // 1. Recursive state predicate called in `Init`.
    let rec_tla = r#"
---- MODULE RecInit ----
EXTENDS Naturals
VARIABLE x
RECURSIVE Countdown(_)
Countdown(n) == IF n = 0 THEN x > 1 ELSE Countdown(n - 1)
Init == x \in 0..3 /\ Countdown(2)
Next == UNCHANGED x
Spec == Init /\ [][Next]_x
====
"#;
    let cfg = "SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\n";
    let (rec_code, rec_report) = migrate_and_check(rec_tla, cfg);
    let raw_rec = migrate_str(rec_tla, Some(cfg), &raw_opts).expect("raw rec");
    let raw_rec_report = check_migrated(&raw_rec.code);
    assert_eq!(rec_report.outcome, spock_engine::Outcome::Ok, "{rec_code}");
    assert!(!rec_code.contains("let init_state = State"), "{rec_code}");
    assert_eq!(rec_report.distinct, 2, "{rec_code}");
    assert_eq!(rec_report.distinct, raw_rec_report.distinct, "{rec_code}");

    // 2. Fallback: `ENABLED` inside init state predicate must fall back to `let init_state = State`.
    let enabled_tla = r#"
---- MODULE EnabledInit ----
EXTENDS Naturals
VARIABLE x
Step == x < 2 /\ x' = x + 1
CanStep == ENABLED Step
Init == x \in 0..3 /\ CanStep
Next == Step \/ (x >= 2 /\ UNCHANGED x)
Spec == Init /\ [][Next]_x
====
"#;
    let (en_code, en_report) = migrate_and_check(enabled_tla, cfg);
    let raw_en = migrate_str(enabled_tla, Some(cfg), &raw_opts).expect("raw enabled");
    let raw_en_report = check_migrated(&raw_en.code);
    assert_eq!(en_report.outcome, spock_engine::Outcome::Ok, "{en_code}");
    assert!(en_code.contains("let init_state = State"), "{en_code}");
    assert_eq!(en_report.distinct, raw_en_report.distinct, "{en_code}");

    // 3. Fallback: tag-set split variable referenced by init predicate must fall back cleanly.
    let split_tla = r#"
---- MODULE SplitInit ----
EXTENDS Naturals
VARIABLE msgs
Msg == [type : {"a"}, v : {1}] \cup [type : {"b"}, v : {2}]
HasNoA == ~\E m \in msgs : m.type = "a"
Init == msgs = {} /\ HasNoA
Next == \/ msgs' = msgs \cup {[type |-> "a", v |-> 1]}
        \/ msgs' = msgs \cup {[type |-> "b", v |-> 2]}
Spec == Init /\ [][Next]_msgs
====
"#;
    let (sp_code, sp_report) = migrate_and_check(split_tla, cfg);
    let raw_sp = migrate_str(split_tla, Some(cfg), &raw_opts).expect("raw split");
    let raw_sp_report = check_migrated(&raw_sp.code);
    assert_eq!(sp_report.outcome, spock_engine::Outcome::Ok, "{sp_code}");
    assert!(sp_code.contains("let init_state = State"), "{sp_code}");
    assert_eq!(sp_report.distinct, raw_sp_report.distinct, "{sp_code}");
}
