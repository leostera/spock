//! A field may be optional in only one of the tagged alternatives.
use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

#[test]
fn a_tag_guard_narrows_the_field_type_of_a_destructured_message() {
    let source = r#"---- MODULE Tagged ----
EXTENDS Naturals
CONSTANTS Nodes, Nil
VARIABLES msgs, seen
Message == [type: {"grant"}, dst: Nodes \cup {Nil}] \cup [type: {"append"}, dst: Nodes, term: {1}]
TypeInvariant == msgs \subseteq Message
Init == msgs = {} /\ seen = [i \in Nodes |-> FALSE]
Grant(j) == msgs' = msgs \cup {[type |-> "grant", dst |-> j]} /\ UNCHANGED seen
Append(i) == msgs' = msgs \cup {[type |-> "append", dst |-> i, term |-> 1]} /\ UNCHANGED seen
Next == \/ Grant(Nil)
        \/ \E i \in Nodes : Grant(i) \/ Append(i)
        \/ \E m \in msgs :
             /\ m.type = "append"
             /\ ~seen[m.dst]
             /\ seen' = [seen EXCEPT ![m.dst] = TRUE]
             /\ UNCHANGED msgs
Good == \A i \in Nodes : seen[i] => [type |-> "append", dst |-> i, term |-> 1] \in msgs
Wrong == \A i \in Nodes : ~seen[i]
===="#;
    let cfg = "INIT Init\nNEXT Next\nCONSTANTS Nodes = {n1,n2}\nNil = Nil\nCHECK_DEADLOCK FALSE\n";
    for optimize in [true, false] {
        for inv in ["Good", "Wrong"] {
            let options = MigrateOptions { optimize, ..Default::default() };
            let config = format!("{cfg}INVARIANT {inv}\n");
            let out = migrate_str(source, Some(&config), &options).unwrap();
            assert!(out.diagnostics.is_empty(), "{:?}", out.diagnostics);
            assert!(out.typecheck_errors.is_empty(), "{:?}\n{}", out.typecheck_errors, out.code);
            let p = spock_types::load("tagged.spock", &out.code, None).unwrap();
            let report = check(&p, &Options { workers: 1, ..Options::exact() });
            assert!(report.unchecked.is_empty());
            if inv == "Good" {
                assert_eq!(report.outcome, Outcome::Ok);
                assert_eq!((report.distinct, report.generated, report.depth), (72, 409, 8));
            } else {
                assert!(
                    matches!(report.outcome, Outcome::InvariantViolated { ref trace, .. } if trace.len()==3),
                    "{report:?}"
                );
            }
        }
    }
}
