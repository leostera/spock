//! With deadlock checking disabled, a disabled step passes but an undefined CASE must fail.
use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

fn check_case(next: &str, generated: Option<u64>) {
    let (vars, init) =
        if next.contains("y'") { ("x, y", r"x = 0 /\ y = 0") } else { ("x", "x = 0") };
    let src = format!(
        "---- MODULE M ----\nEXTENDS Integers\nVARIABLES {vars}\nInit == {init}\nNext == {next}\n====\n"
    );
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    for optimize in [true, false] {
        let result =
            migrate_str(&src, Some(cfg), &MigrateOptions { optimize, ..Default::default() })
                .unwrap();
        let p = spock_types::load("case.spock", &result.code, None)
            .unwrap_or_else(|e| panic!("{e:?}\n{}", result.code));
        let report = check(
            &p,
            &Options { workers: 1, max_memory_bytes: Some(200000000), ..Options::exact() },
        );
        assert!(report.unchecked.is_empty());
        let outcome = report.outcome;
        let ok = match generated {
            None => {
                matches!(&outcome, Outcome::Error { message, .. } if message.contains("choose found no element"))
            }
            Some(n) => {
                matches!(outcome, Outcome::Ok) && (report.distinct, report.generated) == (2, n)
            }
        };
        assert!(ok, "{next} optimize={optimize}: {outcome:?}\n{}", result.code);
    }
}

#[test]
fn reached_action_case_without_other_errors() {
    check_case("CASE x = 0 -> x' = 1", None);
}

#[test]
fn conjoined_action_case_without_other_errors() {
    check_case(r"y' = y /\ (CASE x = 0 -> x' = 1)", None);
}

#[test]
fn later_guard_cannot_hide_an_undefined_case() {
    check_case(r"(CASE x = 0 -> x' = 1) /\ x = 0", None);
}

#[test]
fn earlier_guard_and_unselected_branch_are_lazy() {
    check_case(r"x = 0 /\ (CASE x = 0 -> x' = 1)", Some(2));
    check_case("IF x = 0 THEN x' = 1 ELSE (CASE x = 1 -> x' = 1)", Some(3));
}

#[test]
fn explicit_other_allows_the_stuttering_step() {
    check_case("CASE x = 0 -> x' = 1 [] OTHER -> x' = x", Some(3));
    check_case(r"y' = y /\ (CASE x = 0 -> x' = 1 [] OTHER -> x' = x)", Some(3));
}

#[test]
fn value_case_without_other_still_errors() {
    check_case("x' = (CASE x = 0 -> 1)", None);
}
