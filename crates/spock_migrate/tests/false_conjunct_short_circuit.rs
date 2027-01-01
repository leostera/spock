//! A literal FALSE conjunct disables everything after it. TLC never evaluates
//! those conjuncts, so their primed reads and partial projections must not
//! become obligations of the disabled branch.
use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

fn migrate(src: &str) -> spock_migrate::MigrateResult {
    let result = migrate_str(src, Some(CFG), &MigrateOptions::default()).unwrap();
    assert!(result.typecheck_errors.is_empty(), "{:?}\n{}", result.typecheck_errors, result.code);
    result
}

fn outcome(code: &str) -> Outcome {
    let program = spock_types::load("short_circuit.spock", code, None).unwrap();
    let report =
        check(&program, &Options { workers: 1, max_distinct: Some(16), ..Options::exact() });
    assert!(report.unchecked.is_empty(), "{report:?}");
    report.outcome
}

#[test]
fn conjuncts_after_a_literal_false_are_not_evaluated() {
    // The CASE arm falls through to OTHER -> FALSE, then `Remember` reads
    // `msgs'`, which that arm never assigns. A disabled branch must stay
    // disabled instead of demanding the successor's value.
    let src = r"---- MODULE Disabled ----
EXTENDS Integers, Sequences
VARIABLE x, msgs
Remember == msgs' = msgs' \ msgs
Set == CASE x = 1 -> x' = 1 /\ msgs' = msgs [] OTHER -> FALSE
Step == Set /\ Remember
Init == x = 0 /\ msgs = {}
Next == Step
Inv == x \in {0, 1}
====";
    let result = migrate(src);
    assert!(!result.code.contains("_unresolved_tla_expression"), "{}", result.code);
    assert_eq!(outcome(&result.code), Outcome::Ok);
}

#[test]
fn an_enabled_arm_still_demands_its_successor() {
    // Short-circuiting must not drop live conjuncts: an arm that is TRUE keeps
    // the assignment after it.
    let src = r"---- MODULE Enabled ----
EXTENDS Integers, Sequences
VARIABLE x, msgs
Set == CASE x = 0 -> x' = 1 [] OTHER -> FALSE
Step == Set /\ msgs' = msgs \cup {x}
Init == x = 0 /\ msgs = {}
Next == Step
Inv == x = 0
====";
    let result = migrate(src);
    assert!(!result.code.contains("_unresolved_tla_expression"), "{}", result.code);
    assert!(matches!(outcome(&result.code), Outcome::InvariantViolated { .. }));
}

#[test]
fn false_before_an_action_keeps_the_branch_unreachable() {
    let src = r"---- MODULE Guarded ----
EXTENDS Integers
VARIABLE x, y
Init == x = 0 /\ y = 0
Next == /\ FALSE
        /\ y' = y' + 1
        /\ x' = x
Inv == y = 0
====";
    let result = migrate(src);
    assert!(!result.code.contains("_unresolved_tla_expression"), "{}", result.code);
    // No successor is enabled, so the invariant holds at the initial state and
    // the model deadlocks only if deadlock checking were enabled.
    assert_eq!(outcome(&result.code), Outcome::Ok);
}
