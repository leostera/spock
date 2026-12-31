use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

#[test]
fn concrete_table_reads_apply_every_update_in_source_order() {
    let src = r"---- MODULE Tables ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = 1-x
F[i \in Int] == i+2
R[i,j \in Int] == [key |-> i, value |-> j]
P[i \in Int, <<j,k>> \in Int \X Int, m \in {2,4}] == i + j - k + m
Exact ==
   LET W == [R EXCEPT ![1,2].value = 19, ![<<1,2>>].value = @ + 3]
   IN /\ W[1,2].value = 22
      /\ W[1,2].key = 1
      /\ W[1,3].value = 3
      /\ P[1, <<2,3>>, 4] = 4
      /\ P[<<1, <<2,3>>, 4>>] = 4
      /\ [F EXCEPT ![3] = [i \in Int |-> @ + i], ![3][6] = 42][3][6] = 42
      /\ [F EXCEPT ![3] = [i \in Int |-> @ + i], ![3][6] = 42][3][7] = 12
Bad == [R EXCEPT ![1,2].key = @ + 3][1,2].key = 4 + x
Initial == P[1, <<2,3>>, 4] = 0 + x
Fault == [F EXCEPT ![2] = 1 \div x][3] = 5
Outside == P[1, <<2,3>>, 0] = x
====";
    for optimize in [true, false] {
        for inv in ["Exact", "Bad", "Initial", "Fault", "Outside"] {
            let cfg = format!("INIT Init NEXT Next INVARIANT {inv}");
            let m =
                migrate_str(src, Some(&cfg), &MigrateOptions { optimize, ..Default::default() })
                    .unwrap();
            // Only closed, total edits are reducible. Keep an unsupported
            // table fail-closed or surface its evaluation error.
            if matches!(inv, "Fault" | "Outside") && !m.typecheck_errors.is_empty() {
                continue;
            }
            assert!(
                m.typecheck_errors.is_empty() && m.diagnostics.is_empty(),
                "{:?}\n{:?}\n{}",
                m.typecheck_errors,
                m.diagnostics,
                m.code
            );
            let p = spock_types::load("tables.spock", &m.code, None).unwrap();
            let r = check(&p, &Options { workers: 1, ..Options::exact() });
            assert!(r.unchecked.is_empty());
            match (inv, &r.outcome) {
                ("Exact", Outcome::Ok) => assert_eq!((r.distinct, r.generated), (2, 3)),
                ("Bad", Outcome::InvariantViolated { trace, .. }) => assert_eq!(trace.len(), 2),
                ("Initial", Outcome::InvariantViolated { trace, .. }) => assert_eq!(trace.len(), 1),
                ("Fault" | "Outside", Outcome::Error { .. }) => (),
                _ => panic!("{inv}: {:?}\n{}", r.outcome, m.code),
            }
        }
    }
}
