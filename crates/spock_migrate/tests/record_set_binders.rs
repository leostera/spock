//! Apalache test46 constructs request IDs by taking a union of record sets.
use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

#[test]
fn a_singleton_record_field_keeps_the_enclosing_binder_type_and_value() {
    let source = r"---- MODULE RecordIds ----
EXTENDS Naturals, Sequences, FiniteSets
CONSTANT Procs
VARIABLE q
Init == q = [p \in Procs |-> <<>>]
Next == \E p \in Procs : Len(q[p]) = 0 /\ q' = [q EXCEPT ![p] = <<1>>]
Ids == UNION {[proc : {p}, idx : DOMAIN q[p]] : p \in Procs}
Exact == \A p \in Procs : ([proc |-> p, idx |-> 1] \in Ids) <=> (Len(q[p]) > 0)
Empty == Cardinality(Ids) = 0
====";
    for optimize in [false, true] {
        for invariant in ["Exact", "Empty"] {
            let cfg = format!(
                "CONSTANT Procs = {{a,b}}\nINIT Init\nNEXT Next\nINVARIANT {invariant}\nCHECK_DEADLOCK FALSE\n"
            );
            let opts = MigrateOptions { optimize, ..Default::default() };
            let model = migrate_str(source, Some(&cfg), &opts).unwrap();
            assert!(
                model.typecheck_errors.is_empty(),
                "{:?}\n{}",
                model.typecheck_errors,
                model.code
            );
            assert!(model.diagnostics.is_empty(), "{:?}", model.diagnostics);
            let program = spock_types::load("ids.spock", &model.code, None).unwrap();
            let report = check(&program, &Options { workers: 1, ..Options::exact() });
            assert!(report.unchecked.is_empty());
            let counts = (report.distinct, report.generated, report.depth);
            match (invariant, &report.outcome) {
                ("Exact", Outcome::Ok) => assert_eq!(counts, (4, 5, 3)),
                ("Empty", Outcome::InvariantViolated { name, trace }) => {
                    assert_eq!(name, "State::empty");
                    assert_eq!(trace.len(), 2);
                    assert_eq!(counts, (2, 2, 2));
                }
                _ => panic!("{invariant} optimize={optimize}\n{report:?}\n{}", model.code),
            }
        }
    }
}
