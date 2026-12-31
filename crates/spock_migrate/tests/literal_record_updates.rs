//! A stateless TLA+ test still has executable ASSUME declarations.
use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

const SOURCE: &str = r#"---- MODULE Literal ----
EXTENDS Sequences
Put(key, value, table, field) ==
    [table EXCEPT ![key] = [table[key] EXCEPT ![field] = value]]
Make(payload) == [payload |-> payload, n |-> 1]
Unused == Make([flag |-> TRUE])
ASSUME LET table == [i \in {"a", "b"} |-> [text |-> "old", count |-> 2]]
       IN Put("a", "new", table, "text") = [
          a |-> [text |-> "new", count |-> 2], b |-> [text |-> "old", count |-> 2]]
ASSUME Make({}).payload = {}
===="#;

#[test]
fn literal_updates_and_empty_payloads_keep_each_assertion() {
    for optimize in [true, false] {
        for (module, failed) in [
            (SOURCE.to_owned(), None),
            (
                SOURCE.replace("a |-> [text |-> \"new\"", "a |-> [text |-> \"old\""),
                Some("assumption_1"),
            ),
            (SOURCE.replace("payload = {}", "payload # {}"), Some("assumption_2")),
        ] {
            let opts = MigrateOptions { optimize, ..Default::default() };
            let out = migrate_str(&module, Some(""), &opts).unwrap();
            assert!(out.typecheck_errors.is_empty(), "{:?}\n{}", out.typecheck_errors, out.code);
            assert!(out.diagnostics.is_empty(), "{:?}", out.diagnostics);
            let p = spock_types::load("example.spock", &out.code, None).unwrap();
            let report = check(&p, &Options { workers: 1, ..Options::exact() });
            assert_eq!((report.distinct, report.generated, report.depth), (0, 0, 0));
            assert!(report.unchecked.is_empty());
            match failed {
                None => assert_eq!(report.outcome, Outcome::Ok),
                Some(target) => assert!(
                    matches!(&report.outcome, Outcome::AssumptionViolated{name,..} if name==target),
                    "{report:?}"
                ),
            }
        }
    }
}
