//! An action conjunct that calls a state-reading operator which primes a field
//! reads the successor of that field. Ordering the conjunct after the sibling
//! that assigns the field keeps the successor value available instead of
//! lowering the primed read as an unresolved expression.
use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

fn migrate(src: &str) -> spock_migrate::MigrateResult {
    let result = migrate_str(src, Some(CFG), &MigrateOptions::default()).unwrap();
    assert!(result.typecheck_errors.is_empty(), "{:?}\n{}", result.typecheck_errors, result.code);
    result
}

fn outcome(code: &str) -> Outcome {
    let program = spock_types::load("primed_order.spock", code, None).unwrap();
    let report =
        check(&program, &Options { workers: 1, max_distinct: Some(32), ..Options::exact() });
    assert!(report.unchecked.is_empty(), "{report:?}");
    report.outcome
}

#[test]
fn a_primed_operator_call_reads_the_assigned_successor() {
    // `Durable` reads `log'`, assigned by a sibling conjunct that appears
    // after the conjunct calling `Durable`. TLC evaluates the whole successor
    // as one state, so `log'` is the value assigned by the action.
    let src = r"---- MODULE PrimedOrder ----
EXTENDS Integers
VARIABLES log, durable
Init == log = 0 /\ durable = 0
Durable(n) == log' + n
Next == durable' = Durable(1) /\ log' = 2
Inv == (log = 0 /\ durable = 0) \/ (log = 2 /\ durable = 3)
====";
    let result = migrate(src);
    assert!(!result.code.contains("_unresolved_tla_expression"), "{}", result.code);
    assert_eq!(outcome(&result.code), Outcome::Ok);
}

#[test]
fn a_primed_operator_call_reads_a_primed_argument() {
    // `Read(n)` primes its parameter `n` and reads the map at the successor
    // index; `m'` is assigned by a sibling conjunct after the call.
    let src = r"---- MODULE PrimedParam ----
EXTENDS Integers
VARIABLES m, n, out
Init == m = [i \in 1..2 |-> 0] /\ n = 1 /\ out = 0
Read(k) == m'[k']
Next == out' = Read(n) /\ n' = 2 /\ m' = [m EXCEPT ![2] = 5]
Inv == (n = 1 /\ out = 0) \/ (n = 2 /\ out = 5)
====";
    let result = migrate(src);
    assert!(!result.code.contains("_unresolved_tla_expression"), "{}", result.code);
    assert_eq!(outcome(&result.code), Outcome::Ok);
}
