use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

fn check_invariant(predicate: &str, expect: fn(&Outcome) -> bool) {
    let spec = format!(
        r"---- MODULE EmptyValues ----
EXTENDS Integers, FiniteSets
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == {predicate}
===="
    );
    for optimize in [true, false] {
        let out = migrate_str(
            &spec,
            Some("INIT Init NEXT Next INVARIANT Inv"),
            &MigrateOptions { optimize, ..Default::default() },
        )
        .unwrap();
        assert!(out.typecheck_errors.is_empty(), "{:?}\n{}", out.typecheck_errors, out.code);
        let p = spock_types::load("empty.spock", &out.code, None).unwrap();
        let r = check(&p, &Options::exact());
        assert!(expect(&r.outcome), "{:?}\n{}", r.outcome, out.code);
    }
}

#[test]
fn empty_domains_keep_their_extensional_values() {
    check_invariant(
        r"LET A == {} B == A F[i \in B] == 1 \div x
                      IN /\ F = <<>>
                         /\ <<>> = [i \in {} |-> i]
                         /\ {<<>>} = [B -> {0}]
                         /\ SUBSET A = {B}
                         /\ B = {}",
        |o| matches!(o, Outcome::Ok),
    );
    check_invariant(r"[{} -> {}] # {<<>>}", |o| matches!(o, Outcome::InvariantViolated { .. }));
}

#[test]
fn partial_domain_expressions_are_still_demanded() {
    check_invariant(r"[i \in {1 \div x} |-> 0] = <<>>", |o| matches!(o, Outcome::Error { .. }));
}

#[test]
fn empty_comprehensions_and_spaces_respect_domain_demand() {
    check_invariant(
        r"LET D == {x}
          IN /\ UNION {} = {}
             /\ D \cup {1 \div x : i \in {}} = D
             /\ Cardinality([{} -> D]) = 1
             /\ [D -> {}] = {}
             /\ {} # [{} -> {}]",
        |o| matches!(o, Outcome::Ok),
    );
    check_invariant(r"Cardinality([{} -> {1 \div x}]) = 1", |o| matches!(o, Outcome::Error { .. }));
    check_invariant(r"[{1 \div x} -> {}] = {}", |o| matches!(o, Outcome::Error { .. }));
    check_invariant(r"{x} \cup {1 \div x : i \in {1}} = {x}", |o| {
        matches!(o, Outcome::Error { .. })
    });
}

#[test]
fn empty_choices_and_hoisted_assignments_keep_the_state_type() {
    for (init, next, count) in
        [(r"x \in {}", "x' = x", 0), (r"x = {TRUE}", r"x' = {} /\ x' # {TRUE}", 2)]
    {
        let spec =
            format!("---- MODULE EmptyInit ----\nVARIABLE x\nInit == {init}\nNext == {next}\n====");
        let out =
            migrate_str(&spec, Some("INIT Init NEXT Next"), &MigrateOptions::default()).unwrap();
        assert!(out.typecheck_errors.is_empty(), "{:?}\n{}", out.typecheck_errors, out.code);
        let p = spock_types::load("empty.spock", &out.code, None).unwrap();
        let r = check(&p, &Options::exact());
        assert!(matches!(r.outcome, Outcome::Ok), "{:?}\n{}", r.outcome, out.code);
        assert_eq!(r.distinct, count, "{}", out.code);
    }
}

#[test]
fn count_interval_functions_without_enumerating_their_graphs() {
    check_invariant(
        r"/\ Cardinality([0..1 -> 1..200]) = 40000
          /\ Cardinality([1..0 -> 1..0]) = 1
          /\ Cardinality([0..0 -> 1..0]) = 0",
        |o| matches!(o, Outcome::Ok),
    );
    check_invariant("Cardinality([0..1 -> 1..3]) = 6 + x", |o| {
        matches!(o, Outcome::InvariantViolated { .. })
    });
    check_invariant(r"Cardinality([1..0 -> 1..(1 \div x)]) = 1", |o| {
        matches!(o, Outcome::Error { .. })
    });
}

#[test]
fn an_empty_function_body_is_never_evaluated() {
    // TLC builds `[x \in {} |-> body]` without demanding `body`, so an
    // error in the body cannot surface from an empty domain.
    for (init, expect_error) in [
        (r"m = [i \in {} |-> [a |-> 1 \div x]]", false),
        (r"m = [i \in {x} |-> [a |-> 1 \div x]]", true),
    ] {
        let spec = format!(
            "---- MODULE EmptyFunction ----\nEXTENDS Integers\nVARIABLE m, x\nInit == {init} /\\ x = 1\nNext == UNCHANGED <<m, x>>\n===="
        );
        let out =
            migrate_str(&spec, Some("INIT Init NEXT Next"), &MigrateOptions::default()).unwrap();
        assert!(out.typecheck_errors.is_empty(), "{:?}\n{}", out.typecheck_errors, out.code);
        let p = spock_types::load("empty_function.spock", &out.code, None).unwrap();
        let r = check(&p, &Options::exact());
        if expect_error {
            assert!(matches!(r.outcome, Outcome::Error { .. }), "{:?}\n{}", r.outcome, out.code);
        } else {
            assert_eq!(r.outcome, Outcome::Ok, "{:?}\n{}", r.outcome, out.code);
        }
    }
}
