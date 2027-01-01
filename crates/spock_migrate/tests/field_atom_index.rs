use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

// An optional donor can index the ownership map only after Begin. Its
// unassigned marker is not an extra shard, even if spelled like one.
#[test]
fn a_field_sentinel_does_not_enter_the_domain_of_a_copied_map() {
    let source = r#"---- MODULE Owners ----
EXTENDS Naturals
CONSTANT Shards
VARIABLES table, ownership, migration
NoneYet == "s1"
Empty == [donor |-> NoneYet, ready |-> FALSE]
Read(s) == ownership[s]
Init == /\ migration = Empty
        /\ table \in [Shards -> {0}]
        /\ ownership = table
Begin(s) == /\ ~migration.ready
            /\ Read(s) = 0
            /\ migration' = [migration EXCEPT !["donor"] = s, !["ready"] = TRUE]
            /\ UNCHANGED <<table, ownership>>
Commit == /\ migration.ready
          /\ LET src == migration.donor IN
              /\ Read(src) = 0
              /\ ownership' = [ownership EXCEPT ![src] = 1]
          /\ migration' = Empty
          /\ UNCHANGED table
Next == (\E s \in Shards : Begin(s)) \/ Commit \/ UNCHANGED <<table, ownership, migration>>
Spec == Init /\ [][Next]_<<table, ownership, migration>>
Good == /\ DOMAIN ownership = Shards
        /\ (migration.ready <=> migration.donor # NoneYet)
Bad == \A s \in Shards: ownership[s] = 0
===="#;
    for optimize in [true, false] {
        for inv in ["Good", "Bad"] {
            let cfg =
                format!("CONSTANT Shards = {{s1, s2}}\nSPECIFICATION Spec\nINVARIANT {inv}\n");
            let m =
                migrate_str(source, Some(&cfg), &MigrateOptions { optimize, ..Default::default() })
                    .unwrap();
            assert!(m.diagnostics.is_empty(), "{:?}", m.diagnostics);
            assert!(m.typecheck_errors.is_empty(), "{:?}\n{}", m.typecheck_errors, m.code);
            assert!(m.code.contains("ownership: Map<Shards, Int>"), "{}", m.code);
            let p = spock_types::load("owners.spock", &m.code, None).unwrap();
            let r = check(&p, &Options { workers: 1, ..Options::exact() });
            assert!(r.unchecked.is_empty());
            if inv == "Good" {
                assert_eq!(r.outcome, Outcome::Ok, "{}", m.code);
                assert_eq!(r.distinct, 8);
            } else {
                assert!(
                    matches!(r.outcome, Outcome::InvariantViolated { trace, .. } if trace.len() == 3)
                );
            }
        }
    }
}

// Before Begin the donor is a string, so `s = donor` is false for every shard.
// The operand order must not turn that comparison into a failed projection.
#[test]
fn a_shard_compared_with_an_unset_field_is_unequal_in_either_order() {
    for guard in ["s = src", "src = s"] {
        let source = format!(
            r#"---- MODULE Marks ----
EXTENDS Naturals
CONSTANT Shards
VARIABLES ownership, migration
NoneYet == "s1"
Empty == [donor |-> NoneYet, ready |-> FALSE]
Init == /\ migration = Empty
        /\ ownership = [s \in Shards |-> 0]
Begin(s) == /\ ~migration.ready
            /\ ownership[s] = 0
            /\ migration' = [migration EXCEPT !["donor"] = s, !["ready"] = TRUE]
            /\ UNCHANGED ownership
Mark(s) == /\ LET src == migration.donor IN
                /\ {guard}
                /\ ownership[src] = 0
                /\ ownership' = [ownership EXCEPT ![src] = 1]
           /\ migration' = Empty
Next == (\E s \in Shards : Begin(s) \/ Mark(s)) \/ UNCHANGED <<ownership, migration>>
Spec == Init /\ [][Next]_<<ownership, migration>>
Good == DOMAIN ownership = Shards
===="#
        );
        for optimize in [true, false] {
            let cfg = "CONSTANT Shards = {s1, s2}\nSPECIFICATION Spec\nINVARIANT Good\n";
            let m =
                migrate_str(&source, Some(cfg), &MigrateOptions { optimize, ..Default::default() })
                    .unwrap();
            assert!(m.typecheck_errors.is_empty(), "{:?}\n{}", m.typecheck_errors, m.code);
            let p = spock_types::load("marks.spock", &m.code, None).unwrap();
            let r = check(&p, &Options { workers: 1, ..Options::exact() });
            assert_eq!(r.outcome, Outcome::Ok, "{guard}\n{}", m.code);
            // TLC: 8 distinct states, depth 5.
            assert_eq!(r.distinct, 8, "{guard}");
        }
    }
}

// A lookup can demand a key. Copies and set insertions must retain both variants.
#[test]
fn copying_a_mixed_field_preserves_the_sentinel() {
    let scalar = r#"---- MODULE CopyVar ----
EXTENDS Naturals, Sequences
CONSTANT Shards
VARIABLES ownership, migration, aux
NoneYet == "none"
Empty == [donor |-> NoneYet, ready |-> FALSE]
vars == <<ownership, migration, aux>>
Init == /\ migration = Empty
        /\ ownership \in [Shards -> {0}]
        /\ aux = NoneYet
Begin(s) == /\ ~migration.ready
            /\ ownership[s] = 0
            /\ migration' = [migration EXCEPT !["donor"] = s, !["ready"] = TRUE]
            /\ aux' = s
            /\ UNCHANGED ownership
Commit == /\ migration.ready
          /\ LET src == migration.donor IN ownership' = [ownership EXCEPT ![src] = 1]
          /\ migration' = Empty
          /\ aux' = aux
Copy == /\ aux' = migration.donor
        /\ UNCHANGED <<ownership, migration>>
Next == (\E s \in Shards : Begin(s)) \/ Commit \/ Copy \/ UNCHANGED vars
Spec == Init /\ [][Next]_vars
Good == (aux = NoneYet) \/ (aux \in Shards)
Bad == ~(migration.ready = FALSE /\ aux \in Shards)
===="#;
    let set = r#"---- MODULE InSet ----
EXTENDS Naturals, Sequences
CONSTANT Shards
VARIABLES ownership, migration, aux
NoneYet == "none"
Empty == [donor |-> NoneYet, ready |-> FALSE]
vars == <<ownership, migration, aux>>
Init == /\ migration = Empty
        /\ ownership \in [Shards -> {0}]
        /\ aux = {}
Begin(s) == /\ ~migration.ready
            /\ ownership[s] = 0
            /\ migration' = [migration EXCEPT !["donor"] = s, !["ready"] = TRUE]
            /\ aux' = aux \cup {s}
            /\ UNCHANGED ownership
Commit == /\ migration.ready
          /\ LET src == migration.donor IN ownership' = [ownership EXCEPT ![src] = 1]
          /\ migration' = Empty
          /\ aux' = aux
Copy == /\ aux' = aux \cup {migration.donor}
        /\ UNCHANGED <<ownership, migration>>
Next == (\E s \in Shards : Begin(s)) \/ Commit \/ Copy \/ UNCHANGED vars
Spec == Init /\ [][Next]_vars
Good == \A x \in aux : x = NoneYet \/ x \in Shards
===="#;
    for optimize in [true, false] {
        for (source, inv, distinct) in
            [(scalar, "Good", Some(12)), (set, "Good", Some(16)), (scalar, "Bad", None)]
        {
            let cfg =
                format!("CONSTANT Shards = {{s1, s2}}\nSPECIFICATION Spec\nINVARIANT {inv}\n");
            let m =
                migrate_str(source, Some(&cfg), &MigrateOptions { optimize, ..Default::default() })
                    .unwrap();
            assert!(m.typecheck_errors.is_empty(), "{:?}\n{}", m.typecheck_errors, m.code);
            let p = spock_types::load("copies.spock", &m.code, None).unwrap();
            let r = check(&p, &Options { workers: 1, ..Options::exact() });
            assert!(r.unchecked.is_empty());
            if let Some(count) = distinct {
                assert_eq!(r.outcome, Outcome::Ok, "{}", m.code);
                assert_eq!(r.distinct, count);
            } else {
                assert!(
                    matches!(r.outcome, Outcome::InvariantViolated { trace, .. } if trace.len() == 3)
                );
            }
        }
    }
}
