use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
const REGISTER: &str = r"---- MODULE M ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == TLCSet(1, 42) /\ x' = TLCGet(1)
Inv == x = 0
====";

#[test]
fn unsupported_register_access_cannot_produce_a_runnable_model() {
    for next in [
        r"TLCSet(1, 42) /\ x' = TLCGet(1)",
        r"TLCSet(x + 1, 42) /\ x' = TLCGet(x + 1)",
        r"TLCSet(x + 1, 42) /\ x' = x",
        "x' = TLCGet(x + 1)",
        "x' = TLCGet(1)",
        r#"x' = TLCGet("config").missing"#,
    ] {
        let src = REGISTER.replace(r"TLCSet(1, 42) /\ x' = TLCGet(1)", next);
        for optimize in [true, false] {
            let r =
                migrate_str(&src, Some(CFG), &MigrateOptions { optimize, ..Default::default() })
                    .unwrap();
            assert!(
                r.typecheck_errors.iter().any(|e| e.contains("TLCGet") || e.contains("TLCSet")),
                "{next}: {:?}\n{}",
                r.typecheck_errors,
                r.code
            );
            assert!(spock_types::load("register.spock", &r.code, None).is_err());
        }
    }
}

fn check_model(src: &str, fails: bool) {
    for optimize in [true, false] {
        let r = migrate_str(src, Some(CFG), &MigrateOptions { optimize, ..Default::default() })
            .unwrap();
        assert!(r.typecheck_errors.is_empty(), "{:?}\n{}", r.typecheck_errors, r.code);
        let p = spock_types::load("control.spock", &r.code, None).unwrap();
        let report = check(&p, &Options { workers: 1, max_distinct: Some(8), ..Options::exact() });
        assert!(report.unchecked.is_empty());
        if fails {
            assert!(
                matches!(report.outcome, Outcome::InvariantViolated { .. }),
                "{:?}",
                report.outcome
            );
            assert_eq!((report.distinct, report.generated), (2, 2));
        } else {
            assert_eq!(report.outcome, Outcome::Ok);
            assert_eq!((report.distinct, report.generated), (1, 2));
        }
    }
}

#[test]
fn config_metadata_requires_the_actual_runtime_configuration() {
    // The imported specification is independent of the eventual search
    // strategy and worker count. Neither is a TLA+ constant.
    let base = REGISTER.replace(r"TLCSet(1, 42) /\ x' = TLCGet(1)", "x' = x");
    for test in [
        r#"TLCGet("config").mode = "bfs""#,
        r#"TLCGet("config").worker = 1"#,
        r#"TLCGet("config").depth = 0"#,
    ] {
        let src = base.replace("Inv == x = 0", &format!("Inv == {test}"));
        for optimize in [true, false] {
            let r =
                migrate_str(&src, Some(CFG), &MigrateOptions { optimize, ..Default::default() })
                    .unwrap();
            assert!(
                r.typecheck_errors.iter().any(|e| e.contains("TLCGet")),
                "{test}: {:?}",
                r.typecheck_errors
            );
            assert!(spock_types::load("metadata.spock", &r.code, None).is_err());
        }
    }
}

#[test]
fn user_operators_keep_their_own_results() {
    check_model(
        r#"---- MODULE M ----
EXTENDS Integers
VARIABLE x
TLCSet(i, v) == i + v
TLCGet(i) == i + 1
Init == x = 0
Next == x' = TLCGet(TLCSet(1, 40))
Inv == x = 0
===="#,
        true,
    );
}

#[test]
fn user_config_field_is_not_builtin_metadata() {
    check_model(
        r#"---- MODULE M ----
EXTENDS Integers
VARIABLE x
TLCGet(k) == [worker |-> 42]
Init == x = 0
Next == x' = TLCGet("config").worker
Inv == x <= 1
===="#,
        true,
    );
}

#[test]
fn deadlock_metadata_follows_the_model_configuration() {
    let base = REGISTER.replace(r"TLCSet(1, 42) /\ x' = TLCGet(1)", "x' = x");
    for (setting, enabled) in
        [("", true), ("CHECK_DEADLOCK TRUE", true), ("CHECK_DEADLOCK FALSE", false)]
    {
        let cfg = CFG.replace("CHECK_DEADLOCK FALSE", setting);
        for read in [r#"TLCGet("config").deadlock"#, r#"TLCGet("config")["deadlock"]"#] {
            for optimize in [true, false] {
                let src = base.replace("Inv == x = 0", &format!("Inv == {read}"));
                let opts = MigrateOptions { optimize, ..Default::default() };
                let r = migrate_str(&src, Some(&cfg), &opts).unwrap();
                assert!(r.typecheck_errors.is_empty(), "{:?}\n{}", r.typecheck_errors, r.code);
                let p = spock_types::load("metadata.spock", &r.code, None).unwrap();
                let report = check(&p, &Options { workers: 1, ..Options::exact() });
                assert!(report.unchecked.is_empty());
                if enabled {
                    assert_eq!(report.outcome, Outcome::Ok);
                } else {
                    assert!(matches!(report.outcome, Outcome::InvariantViolated { .. }));
                }
            }
        }
    }
}

#[test]
fn deadlock_metadata_cannot_replace_a_user_definition() {
    check_model(
        r#"---- MODULE M ----
EXTENDS Integers
VARIABLE x
TLCGet(k) == [deadlock |-> TRUE]
Init == x = 0
Next == x' = x
Inv == TLCGet("config").deadlock
===="#,
        false,
    );
}
