//! A record field that receives both an integer and a string keeps both
//! payloads instead of letting the first literal win.
use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

const SOURCE: &str = r#"---- MODULE Values ----
EXTENDS Integers, Sequences
VARIABLE events
Init == events = << [e |-> "log.store", value |-> 5],
                    [e |-> "stable.set", value |-> "raft1"] >>
Next == events' = events
Inv == TRUE
===="#;
const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\n";

#[test]
fn a_record_field_holding_an_int_and_a_string_keeps_both_payloads() {
    for optimize in [true, false] {
        let out =
            migrate_str(SOURCE, Some(CFG), &MigrateOptions { optimize, ..Default::default() })
                .unwrap();
        assert!(out.typecheck_errors.is_empty(), "{:?}\n{}", out.typecheck_errors, out.code);
        assert!(out.code.contains("value: FieldVal"), "{}", out.code);
        let p = spock_types::load("values.spock", &out.code, None).unwrap();
        let report = check(&p, &Options { workers: 1, ..Options::exact() });
        assert_eq!(report.outcome, Outcome::Ok, "{}", out.code);
        assert_eq!((report.distinct, report.depth), (1, 1), "{}", out.code);
    }
}
