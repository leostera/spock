//! Passing a configured model atom to a tag test preserves the
//! original message keys, server symmetry and state projection.
use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

const SOURCE: &str = r#"---- MODULE Guard ----
EXTENDS TLC, Integers
CONSTANTS Nodes, Read, Write
VARIABLE msgs
Initial == [m \in {} |-> 0]
Init == msgs = Initial
Push(m) == msgs' = (m :> 1) @@ msgs
HasTag(m, kind) == /\ msgs[m] = 1
                   /\ m.mtype = kind
Next == /\ DOMAIN msgs = {}
        /\ \E n \in Nodes :
            \/ Push([mtype |-> Read, source |-> n])
            \/ Push([mtype |-> Write, source |-> n, size |-> 2])
Good == \A m \in DOMAIN msgs : HasTag(m, Read) \/ (HasTag(m, Write) /\ m.size = 2)
Sym == Permutations(Nodes)
View == <<msgs>>
===="#;
const CFG: &str = r#"CONSTANTS n1 = n1 n2 = n2 Nodes = {n1,n2}
Read = Read
Write = Write
INIT Init
NEXT Next
SYMMETRY Sym
VIEW View
CHECK_DEADLOCK FALSE
INVARIANT Good"#;

#[test]
fn all_server_orbits_check_the_real_payload() {
    for optimize in [true, false] {
        for (source, valid) in
            [(SOURCE.to_owned(), true), (SOURCE.replace("m.size = 2", "m.size = 3"), false)]
        {
            let out =
                migrate_str(&source, Some(CFG), &MigrateOptions { optimize, ..Default::default() })
                    .unwrap();
            assert!(out.typecheck_errors.is_empty(), "{:?}\n{}", out.typecheck_errors, out.code);
            assert!(out.diagnostics.is_empty(), "{:?}", out.diagnostics);
            assert!(out.code.contains("view = State::view;"));
            assert!(out.code.contains("symmetry = [Nodes];"));
            let p = spock_types::load("routing.spock", &out.code, None).unwrap();
            let report = check(&p, &Options { workers: 1, ..Options::exact() });
            assert!(report.unchecked.is_empty());
            if valid {
                assert_eq!(report.outcome, Outcome::Ok);
                assert_eq!((report.distinct, report.generated, report.depth), (3, 5, 2));
            } else {
                assert!(
                    matches!(&report.outcome,Outcome::InvariantViolated{trace,..} if trace.len()==2),
                    "{report:?}"
                );
            }
        }
    }
}

#[test]
fn escaping_or_moving_a_model_tag_is_not_a_closed_guard() {
    for (source, cfg) in [
        (SOURCE.replace("m.mtype = kind", r"m.mtype = kind /\ kind = Read"), CFG.to_owned()),
        (SOURCE.replace("HasTag(m, Read)", "HasTag(m, n1)"), CFG.to_owned()),
        (SOURCE.to_owned(), CFG.replace("Nodes = {n1,n2}", "Nodes = {Read,Write}")),
        (SOURCE.replace("HasTag(m, Read)", "HasTag(m, m.mtype)"), CFG.to_owned()),
    ] {
        let out = migrate_str(&source, Some(&cfg), &Default::default()).unwrap();
        assert!(
            out.optimizations_applied.iter().all(|label| !label.contains("{\"atom\":")),
            "{source}\n{cfg}\n{}",
            out.code
        );
    }
}

fn split_response() -> String {
    SOURCE
        .replace(
            "size |-> 2])",
            r"ok |-> TRUE, size |-> 2])
            \/ Push([mtype |-> Write, source |-> n, ok |-> FALSE, index |-> 9])",
        )
        .replace("m.size = 2", "IF m.ok THEN m.size = 2 ELSE m.index = 9")
}

#[test]
fn one_response_tag_can_identify_two_disjoint_payloads() {
    for optimize in [true, false] {
        let source = split_response();
        for (input, valid) in [
            (source.clone(), true),
            (source.replace("m.size = 2", "m.size = 3"), false),
            (source.replace("m.index = 9", "m.index = 8"), false),
        ] {
            let out =
                migrate_str(&input, Some(CFG), &MigrateOptions { optimize, ..Default::default() })
                    .unwrap();
            assert!(out.typecheck_errors.is_empty(), "{:?}\n{}", out.typecheck_errors, out.code);
            assert!(out.diagnostics.is_empty(), "{:?}", out.diagnostics);
            let p = spock_types::load("reply.spock", &out.code, None).unwrap();
            let report = check(&p, &Options { workers: 1, ..Options::exact() });
            assert!(report.unchecked.is_empty());
            if valid {
                assert_eq!(report.outcome, Outcome::Ok);
                assert_eq!((report.distinct, report.generated, report.depth), (4, 7, 2));
            } else {
                assert!(
                    matches!(&report.outcome,Outcome::InvariantViolated{trace,..} if trace.len()==2),
                    "{report:?}"
                );
            }
        }
    }
}

#[test]
fn reject_ambiguous_or_unstable_response_layouts() {
    let source = split_response();
    for input in [
        source.replace("ok |-> FALSE", "ok |-> TRUE"),
        source.replace("ok |-> FALSE", "ok |-> n = n"),
        source.replace("ok |-> FALSE, ", ""),
        source.replace("ok |-> FALSE, index |-> 9", "ok |-> FALSE"),
        source.replace(
            "index |-> 9])",
            r"index |-> 9])
            \/ Push([mtype |-> Write, source |-> n, ok |-> TRUE, index |-> 8])",
        ),
    ] {
        let out = migrate_str(&input, Some(CFG), &Default::default()).unwrap();
        assert!(
            out.optimizations_applied.iter().all(|label| !label.contains("{\"atom\":")),
            "{input}\n{}",
            out.code
        );
    }
}
