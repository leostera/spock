//! `SequencesExt` folds a sequence left to right with `op(acc, elem)` and
//! right to left with `op(elem, acc)`. `FoldSeq` reduces in any order.
use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

const SOURCE: &str = r#"---- MODULE SequenceFolds ----
EXTENDS Naturals, Sequences, SequencesExt, Folds, Functions, FiniteSetsExt
CONSTANT HEIGHT
VARIABLE blocks, acc
Combine(a, b) == a * 10 + b
Sum(a, b) == a + b
Left == FoldLeft(Combine, 0, <<1, 2, 3>>)
Right == FoldRight(Combine, <<1, 2, 3>>, 0)
Summed == FoldSeq(Sum, 0, <<1, 2, 3>>)
FromRange == FoldLeft(Combine, 0, [i \in 2..HEIGHT |-> blocks[i]])
Init == blocks = [i \in 1..HEIGHT |-> i] /\ acc = 0
Next == UNCHANGED <<blocks, acc>>
Inv == Left = 123 /\ Right = 60 /\ FromRange = 234 /\ Summed = 6
===="#;

const CFG: &str =
    "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\nCONSTANT HEIGHT = 4\n";

#[test]
fn left_and_right_folds_follow_the_argument_order_of_each_side() {
    for optimize in [true, false] {
        let out =
            migrate_str(SOURCE, Some(CFG), &MigrateOptions { optimize, ..Default::default() })
                .unwrap();
        assert!(out.typecheck_errors.is_empty(), "{:?}\n{}", out.typecheck_errors, out.code);
        let program = spock_types::load("sequence_folds.spock", &out.code, None).unwrap();
        let report = check(&program, &Options { workers: 1, ..Options::exact() });
        assert!(matches!(report.outcome, Outcome::Ok), "{:?}\n{}", report.outcome, out.code);
    }
}

#[test]
fn a_fold_over_a_range_function_reads_keys_in_order() {
    let out = migrate_str(SOURCE, Some(CFG), &MigrateOptions::default()).unwrap();
    assert!(out.typecheck_errors.is_empty(), "{:?}\n{}", out.typecheck_errors, out.code);
    assert!(out.code.contains("_seq_from_"), "expected a sequence builder:\n{}", out.code);
}
