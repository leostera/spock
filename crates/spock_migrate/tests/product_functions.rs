use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

#[test]
fn concrete_lookups_and_intersections_preserve_the_remaining_factor() {
    let src = r"---- MODULE Grid ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = 1-x
Exact == /\ [p \in Nat \X Int |-> p[1] - p[2]][2, -3] = 5
         /\ [p \in Int \X Int |-> p[1] - p[2]][<<2, -3>>] = 5
         /\ [1..2 -> {1,2}] \cap ({1} \X {2,3}) = {<<1,2>>}
         /\ ({1} \X {2,3}) \cap [1..2 -> {1,2}] = {<<1,2>>}
         /\ {2} \X {} = {3} \X {8} \X {i \in {1,2} : i < 0}
         /\ [a: {}, b: {2}] = [c: {1}, d: {1,2} \ 1..2]
         /\ [a: {}, b: {2}] # [c: {1}, d: SUBSET {}]
Bad == [p \in Int \X Int |-> p[1] - p[2]][2, -3] = 5 + x
Filter == [a: {}, b: {2}] = [c: {1}, d: {i \in {1,2} : i <= x}]
Cap == ({1} \X {2,3}) \cap [1..2 -> {1,2}] = {<<1,2>>,<<1,3>>} \/ x = 0
Fails == [p \in Int \X Int |-> p[1] \div x][1, 2] = 1
Fault == [a: {}, b: {2}] = [c: {1}, d: {i \in {1,2} : 1 \div x = i}]
====";
    for optimize in [true, false] {
        for inv in ["Exact", "Bad", "Cap", "Filter", "Fails", "Fault"] {
            let cfg = format!("INIT Init NEXT Next INVARIANT {inv}");
            let m =
                migrate_str(src, Some(&cfg), &MigrateOptions { optimize, ..Default::default() })
                    .unwrap();
            assert!(
                m.typecheck_errors.is_empty() && m.diagnostics.is_empty(),
                "{:?}\n{:?}\n{}",
                m.typecheck_errors,
                m.diagnostics,
                m.code
            );
            let p = spock_types::load("grid.spock", &m.code, None).unwrap();
            let r = check(&p, &Options { workers: 1, ..Options::exact() });
            assert!(r.unchecked.is_empty());
            match (inv, &r.outcome) {
                ("Exact", Outcome::Ok) => assert_eq!((r.distinct, r.generated), (2, 3)),
                ("Bad" | "Cap" | "Filter", Outcome::InvariantViolated { trace, .. }) => {
                    assert_eq!(trace.len(), 2)
                }
                ("Fails" | "Fault", Outcome::Error { message, .. }) => {
                    assert!(message.contains("division by zero"), "{message}")
                }
                _ => panic!("{inv}: {:?}\n{}", r.outcome, m.code),
            }
        }
    }
}
