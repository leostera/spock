//! No vote is distinct from a vote for any server, even after
//! lowering Nil to None and filtering the powerset of servers.
use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

const SOURCE: &str = r#"---- MODULE Quorum ----
EXTENDS FiniteSets, Integers
CONSTANTS Server, Nil
VARIABLE i
Quorums == {q \in SUBSET(Server) : Cardinality(q) > 0}
Init == i = Nil
Next == i' \in Server
Good == /\ ({i} \in Quorums) = (i # Nil)
        /\ ({i} \in SUBSET(Server)) = (i # Nil)
        /\ ({i} \notin SUBSET(Server)) = (i = Nil)
===="#;
const CFG: &str = "CONSTANTS Server = {a,b} Nil = Nil\nINIT Init\nNEXT Next\nINVARIANT Good";

#[test]
fn missing_server_is_never_a_quorum_member() {
    for optimize in [true, false] {
        for (source, valid) in
            [(SOURCE.to_owned(), true), (SOURCE.replacen("i # Nil", "i = Nil", 1), false)]
        {
            let out =
                migrate_str(&source, Some(CFG), &MigrateOptions { optimize, ..Default::default() })
                    .unwrap();
            assert!(out.typecheck_errors.is_empty(), "{:?}\n{}", out.typecheck_errors, out.code);
            assert!(out.diagnostics.is_empty(), "{:?}", out.diagnostics);
            let p = spock_types::load("quorum.spock", &out.code, None).unwrap();
            let report = check(&p, &Options { workers: 1, ..Options::exact() });
            assert!(report.unchecked.is_empty());
            if valid {
                assert_eq!(report.outcome, Outcome::Ok);
                assert_eq!((report.distinct, report.generated, report.depth), (3, 7, 2));
            } else {
                assert!(
                    matches!(&report.outcome, Outcome::InvariantViolated{trace,..} if trace.len()==1),
                    "{report:?}"
                );
            }
        }
    }
}
