//! Inferred records must distinguish model values from homonymous strings.
use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

const SOURCE: &str = r#"---- MODULE Holders ----
EXTENDS FiniteSets
CONSTANTS Rids
VARIABLE rec
Init == rec = [holder |-> "r1"]
Next == \E r \in Rids : rec' = [holder |-> r]
Spec == Init /\ [][Next]_rec
Exact == Cardinality(Rids) = 2
Initial == rec.holder = "r1"
===="#;
const CFG: &str = "CONSTANTS Rids = {r1, r2}\nSPECIFICATION Spec\nINVARIANT Exact\n";

#[test]
fn string_and_atom_holders_have_distinct_reachable_states() {
    for optimize in [true, false] {
        let out =
            migrate_str(SOURCE, Some(CFG), &MigrateOptions { optimize, ..Default::default() })
                .unwrap();
        assert!(out.typecheck_errors.is_empty(), "{:?}\n{}", out.typecheck_errors, out.code);
        let p = spock_types::load("holders.spock", &out.code, None).unwrap();
        let report = check(&p, &Options { workers: 1, ..Options::exact() });
        assert_eq!(report.outcome, Outcome::Ok, "{}", out.code);
        assert!(report.unchecked.is_empty());
        assert_eq!((report.distinct, report.generated), (3, 7), "{}", out.code);
    }
}

#[test]
fn a_model_value_does_not_equal_its_printed_string() {
    let cfg = format!("{CFG}INVARIANT Initial\n");
    let out = migrate_str(SOURCE, Some(&cfg), &MigrateOptions::default()).unwrap();
    assert!(out.typecheck_errors.is_empty(), "{:?}\n{}", out.typecheck_errors, out.code);
    let p = spock_types::load("holders.spock", &out.code, None).unwrap();
    let report = check(&p, &Options { workers: 1, ..Options::exact() });
    assert!(
        matches!(report.outcome, Outcome::InvariantViolated { .. }),
        "{:?}\n{}",
        report.outcome,
        out.code
    );
}

#[test]
fn string_process_and_model_values_share_a_tagged_domain() {
    let source = r#"---- MODULE Workers ----
EXTENDS FiniteSets
CONSTANTS Workers
VARIABLE pc
ProcSet == {"leader"} \cup Workers
Init == pc = [p \in ProcSet |-> IF p = "leader" THEN 1 ELSE 0]
Next == UNCHANGED pc
Three == Cardinality(DOMAIN pc) = 3
Two == Cardinality(DOMAIN pc) = 2
===="#;
    for optimize in [true, false] {
        for inv in ["Three", "Two"] {
            let cfg = format!(
                "CONSTANTS Workers = {{w1,w2}}\nINIT Init\nNEXT Next\nINVARIANT {inv}\nCHECK_DEADLOCK FALSE\n"
            );
            let out =
                migrate_str(source, Some(&cfg), &MigrateOptions { optimize, ..Default::default() })
                    .unwrap();
            assert!(out.typecheck_errors.is_empty(), "{:?}\n{}", out.typecheck_errors, out.code);
            let p = spock_types::load("workers.spock", &out.code, None).unwrap();
            let report = check(&p, &Options { workers: 1, ..Options::exact() });
            assert!(report.unchecked.is_empty());
            match inv {
                "Three" => assert_eq!(report.outcome, Outcome::Ok, "{}", out.code),
                _ => assert!(
                    matches!(report.outcome, Outcome::InvariantViolated { .. }),
                    "{report:?}"
                ),
            }
        }
    }
}

#[test]
fn string_indexed_except_preserves_the_sibling_and_tags_the_selected_field() {
    let source = r#"---- MODULE Records ----
EXTENDS Integers
CONSTANTS Rids
VARIABLE rec
Init == rec = [holder |-> "r1", count |-> 0]
Next == \E r \in Rids : rec' = [rec EXCEPT !["holder"] = r, !["count"] = 1 - @]
Good == rec.count \in 0..1
OnlyString == rec.holder = "r1"
===="#;
    for path in [
        source.to_owned(),
        source.replace(r#"["holder"]"#, ".holder").replace(r#"["count"]"#, ".count"),
    ] {
        for optimize in [true, false] {
            for inv in ["Good", "OnlyString"] {
                let cfg =
                    format!("CONSTANTS Rids = {{r1, r2}}\nINIT Init\nNEXT Next\nINVARIANT {inv}\n");
                let out = migrate_str(
                    &path,
                    Some(&cfg),
                    &MigrateOptions { optimize, ..Default::default() },
                )
                .unwrap();
                assert!(
                    out.typecheck_errors.is_empty(),
                    "{:?}\n{}",
                    out.typecheck_errors,
                    out.code
                );
                let p = spock_types::load("records.spock", &out.code, None).unwrap();
                let r =
                    check(&p, &Options { workers: 1, max_distinct: Some(7), ..Options::exact() });
                assert!(r.unchecked.is_empty());
                if inv == "Good" {
                    assert_eq!(r.outcome, Outcome::Ok, "{}", out.code);
                    assert_eq!((r.distinct, r.generated), (5, 11), "{}", out.code);
                } else {
                    assert!(
                        matches!(r.outcome, Outcome::InvariantViolated { .. }),
                        "{:?}\n{}",
                        r.outcome,
                        out.code
                    );
                }
            }
        }
    }
}
