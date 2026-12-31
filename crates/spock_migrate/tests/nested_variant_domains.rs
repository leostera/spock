//! The storage type of a sequence can contain more than its declared domain.
use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

const SOURCE: &str = r#"---- MODULE Nested ----
EXTENDS Integers, Sequences
VARIABLE log
Entry == LET Plain == [type : {"start"}] \cup [type : {"write"}, n : Nat]
         IN Plain \cup [type : {"batch"}, entries : Seq(Plain)]
State == [logs : Seq(Entry)]
Init == log = [logs |-> << [type |-> "start"] >>]
Next == /\ Len(log.logs) < 2
        /\ log' = [log EXCEPT !.logs = Append(@, [type |-> "batch", entries |-> @])]
TypeInvariant == log \in State
===="#;
const CFG: &str = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT TypeInvariant";

#[test]
fn nested_sequences_recheck_their_own_variant_domain() {
    for optimize in [true, false] {
        for (source, violation) in [
            (SOURCE.to_owned(), None),
            (SOURCE.replace("< 2", "< 3"), Some(3)),
            (SOURCE.replace("|-> \"start\"", "|-> \"write\", n |-> -1"), Some(1)),
        ] {
            let opts = MigrateOptions { optimize, ..Default::default() };
            let out = migrate_str(&source, Some(CFG), &opts).unwrap();
            assert!(out.typecheck_errors.is_empty(), "{:?}\n{}", out.typecheck_errors, out.code);
            assert!(out.diagnostics.is_empty(), "{:?}", out.diagnostics);
            let p = spock_types::load("test.spock", &out.code, None).unwrap();
            let report = check(&p, &Options { workers: 1, ..Options::exact() });
            assert!(report.unchecked.is_empty());
            if let Some(depth) = violation {
                assert!(
                    matches!(&report.outcome, Outcome::InvariantViolated { trace, .. } if trace.len() == depth),
                    "{report:?}"
                );
            } else {
                assert_eq!(report.outcome, Outcome::Ok);
                assert_eq!((report.distinct, report.generated), (2, 2));
            }
        }
    }
}
