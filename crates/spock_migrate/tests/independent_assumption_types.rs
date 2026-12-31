//! The same operator can receive a string and empty set in a unit test
//! and an atom and empty sequence in the actual protocol.
use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

const SOURCE: &str = r#"---- MODULE Both ----
EXTENDS Sequences, FiniteSets
CONSTANT Servers
VARIABLE queue
Put(i, k, v, t) == [t EXCEPT ![i] = [t[i] EXCEPT ![k] = v]]
Make(owner, payload) == [owner |-> owner, payload |-> payload]
ASSUME Cardinality(Servers) = 1
ASSUME Make("make", {}) = [owner |-> "make", payload |-> {}]
Init == queue = [i \in Servers |-> [row |-> Make(i, <<>>), ready |-> FALSE]]
Next == \E i \in Servers: /\ ~queue[i].ready
                           /\ queue' = Put(i, "ready", TRUE, queue)
Keep == \A i \in Servers: queue[i].row.owner = i /\ Len(queue[i].row.payload) = 0
Broken == \A i \in Servers: ~queue[i].ready
===="#;
const CFG: &str =
    "CONSTANT Servers = {s1}\nINIT Init\nNEXT Next\nINVARIANT Keep\nCHECK_DEADLOCK FALSE\n";

#[test]
fn independent_record_types_still_check_the_assumptions_and_protocol() {
    for optimize in [true, false] {
        let opts = MigrateOptions { optimize, ..Default::default() };
        for (src, cfg, expect) in [
            (SOURCE.to_owned(), CFG.to_owned(), "pass"),
            (SOURCE.replace(" = 1\nASSUME", " = 2\nASSUME"), CFG.to_owned(), "assumption_1"),
            (
                SOURCE.replace("owner |-> \"make\"", "owner |-> \"other\""),
                CFG.to_owned(),
                "assumption_2",
            ),
            (SOURCE.to_owned(), CFG.replace("Keep", "Broken"), "invariant"),
        ] {
            let out = migrate_str(&src, Some(&cfg), &opts).unwrap();
            assert!(out.typecheck_errors.is_empty(), "{:?}\n{}", out.typecheck_errors, out.code);
            assert!(out.diagnostics.is_empty(), "{:?}", out.diagnostics);
            assert!(out.code.contains("\"make\""));
            let p = spock_types::load("both.spock", &out.code, None).unwrap();
            let report = check(&p, &Options { workers: 1, ..Options::exact() });
            assert!(report.unchecked.is_empty(), "{report:?}");
            match expect {
                "pass" => {
                    assert_eq!(report.outcome, Outcome::Ok);
                    assert_eq!((report.distinct, report.generated, report.depth), (2, 2, 2));
                }
                "invariant" => assert!(
                    matches!(&report.outcome, Outcome::InvariantViolated {trace,..} if trace.len()==2),
                    "{report:?}"
                ),
                name => assert!(
                    matches!(&report.outcome,Outcome::AssumptionViolated{name:failed,..} if failed==name),
                    "{report:?}"
                ),
            }
        }
    }
}
