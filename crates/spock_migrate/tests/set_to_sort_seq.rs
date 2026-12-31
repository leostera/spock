use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

#[test]
fn set_enumeration_uses_the_supplied_order_and_retains_distinct_ties() {
    let tla = r#"---- MODULE Sorted ----
EXTENDS SequencesExt, Integers
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Descending(a,b) == a > b
Asc == SetToSortSeq({3,1,2,1}, LAMBDA a,b: a < b)
Desc == SetToSortSeq({3,1,2,1}, Descending)
Tied == SetToSortSeq({3,1,2}, LAMBDA a,b: a % 2 < b % 2)
Inv == /\ Asc[1] = 1 /\ Asc[2] = 2 /\ Asc[3] = 3 /\ Len(Asc) = 3
       /\ Desc[1] = 3 /\ Desc[2] = 2 /\ Desc[3] = 1
       /\ Tied[1] = 2 /\ {Tied[2],Tied[3]} = {1,3}
       /\ Len(SetToSortSeq({}, Descending)) = 0
       /\ SetToSortSeq({7}, LAMBDA a,b: 1 \div x > 0)[1] = 7
===="#;
    for optimize in [false, true] {
        let migrated = migrate_str(
            tla,
            Some("INIT Init NEXT Next INVARIANT Inv"),
            &MigrateOptions { optimize, ..Default::default() },
        )
        .unwrap();
        assert!(
            migrated.typecheck_errors.is_empty() && migrated.diagnostics.is_empty(),
            "{:?}\n{:?}\n{}",
            migrated.typecheck_errors,
            migrated.diagnostics,
            migrated.code
        );
        let program = spock_types::load("sort.spock", &migrated.code, None).unwrap();
        let report = check(&program, &Options::exact());
        assert_eq!(report.outcome, Outcome::Ok, "{}", migrated.code);
        assert_eq!(report.distinct, 2);
        assert!(report.unchecked.is_empty());
    }
}

#[test]
fn sequence_sort_keeps_duplicates_and_demands_only_compared_pairs() {
    // Inserting 4 into <<2,3>> compares it to 3 and stops there.
    let tla = r#"---- MODULE Sort ----
EXTENDS TLC, Integers, Sequences
VARIABLE s
Init == s = <<3,2,4,2>>
Next == UNCHANGED s
Cmp(a,b) == IF a = 4 /\ b = 2 THEN 1 \div 0 = 0 ELSE a < b
Fault(a,b) == IF a = 4 /\ b = 3 THEN 1 \div 0 = 0 ELSE a < b
Static == /\ SortSeq(<<3,2,4,2>>, \leq) = <<2,2,3,4>>
          /\ SortSeq(<<3,2,4,2>>, <) = <<2,2,3,4>>
          /\ SortSeq(<<>>, >) = <<>>
          /\ SortSeq(<<1>>, >) = <<1>>
Stable == SortSeq(s, Cmp) = <<2,2,3,4>>
Bad == SortSeq(s, >) = <<2,2,3,4>>
Fails == SortSeq(s, Fault) = <<2,2,3,4>>
===="#;
    for optimize in [false, true] {
        for name in ["Static", "Stable", "Bad", "Fails"] {
            let migrated = migrate_str(
                tla,
                Some(&format!("INIT Init NEXT Next INVARIANT {name}")),
                &MigrateOptions { optimize, ..Default::default() },
            )
            .unwrap();
            assert!(
                migrated.typecheck_errors.is_empty() && migrated.diagnostics.is_empty(),
                "{:?}\n{:?}\n{}",
                migrated.typecheck_errors,
                migrated.diagnostics,
                migrated.code
            );
            let program = spock_types::load("sort.spock", &migrated.code, None).unwrap();
            let report = check(&program, &Options { workers: 1, ..Options::exact() });
            assert!(report.unchecked.is_empty());
            match (name, &report.outcome) {
                ("Static" | "Stable", Outcome::Ok) => {
                    assert_eq!((report.distinct, report.generated), (1, 2))
                }
                ("Bad", Outcome::InvariantViolated { trace, .. }) => assert_eq!(trace.len(), 1),
                ("Fails", Outcome::Error { message, .. }) => {
                    assert!(message.contains("division by zero"), "{message}")
                }
                _ => panic!("{name}: {:?}\n{}", report.outcome, migrated.code),
            }
        }
    }
}
