use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

#[test]
fn configured_operator_replaces_an_infinite_implementation_and_retains_its_helpers() {
    let src = r"---- MODULE Finite ----
EXTENDS Naturals, FiniteSets
VARIABLE x
Init == x = 0
Next == x' = 1 - x
All(n) == {k \in Nat : k > n}
More(n) == 2 + n
Window(z) == 1..More(z)
Error(z) == 1..(1 \div z)
Exact == /\ Cardinality(All(x)) = x + 2
         /\ 1 \in All(x)
         /\ 0 \notin All(x)
Bad == Cardinality(All(x)) = 2
Initial == Cardinality(All(x)) = 3
====";
    for optimize in [true, false] {
        let opts = MigrateOptions { optimize, ..Default::default() };
        let raw = migrate_str(src, Some("INIT Init NEXT Next INVARIANT Exact"), &opts).unwrap();
        assert!(!raw.typecheck_errors.is_empty(), "{}", raw.code);
        for (inv, target) in
            [("Exact", "Window"), ("Bad", "Window"), ("Initial", "Window"), ("Exact", "Error")]
        {
            let cfg = format!("INIT Init NEXT Next INVARIANT {inv} CONSTANT All <- {target}");
            let m = migrate_str(src, Some(&cfg), &opts).unwrap();
            assert!(
                m.typecheck_errors.is_empty() && m.diagnostics.is_empty(),
                "{:?}\n{:?}\n{}",
                m.typecheck_errors,
                m.diagnostics,
                m.code
            );
            let p = spock_types::load("finite.spock", &m.code, None).unwrap();
            let r = check(&p, &Options { workers: 1, ..Options::exact() });
            assert!(r.unchecked.is_empty());
            match (target, inv, &r.outcome) {
                ("Window", "Exact", Outcome::Ok) => assert_eq!((r.distinct, r.generated), (2, 3)),
                ("Window", "Bad", Outcome::InvariantViolated { trace, .. }) => {
                    assert_eq!(trace.len(), 2)
                }
                ("Window", "Initial", Outcome::InvariantViolated { trace, .. }) => {
                    assert_eq!(trace.len(), 1)
                }
                ("Error", _, Outcome::Error { message, .. }) => {
                    assert!(message.contains("zero"), "{message}")
                }
                _ => panic!("{inv}: {:?}\n{}", r.outcome, m.code),
            }
        }
    }
}
