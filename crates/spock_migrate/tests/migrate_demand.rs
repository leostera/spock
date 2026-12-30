//! LET operators in a conjunct must only demand CHOOSE on a taken path.
use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

const SOURCE: &str = r"---- MODULE Demand ----
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
Pick(S) == LET chosen == CHOOSE n \in S : TRUE
               plus == chosen + 1
           IN x' = RHS
Next == /\ Pick(DOM)
        /\ y' = y
Inv == x = 0
====
";
const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

fn verify(rhs: &str, domain: &str, error: bool) {
    verify_source(SOURCE, rhs, domain, error);
}

fn verify_source(template: &str, rhs: &str, domain: &str, error: bool) {
    let source = template.replace("RHS", rhs).replace("DOM", domain);
    for optimize in [true, false] {
        let r = migrate_str(&source, Some(CFG), &MigrateOptions { optimize, ..Default::default() })
            .unwrap();
        assert!(r.typecheck_errors.is_empty(), "{:?}\n{}", r.typecheck_errors, r.code);
        let p = spock_types::load("demand.spock", &r.code, None).unwrap();
        let report = check(
            &p,
            &Options { workers: 1, max_memory_bytes: Some(256 * 1024 * 1024), ..Options::exact() },
        );
        assert!(report.unchecked.is_empty());
        if error {
            assert!(matches!(report.outcome, Outcome::Error { .. }), "{}", r.code);
        } else {
            assert_eq!(report.outcome, Outcome::Ok, "{rhs}\n{}", r.code);
            assert_eq!((report.distinct, report.generated), (1, 2));
        }
    }
}

#[test]
fn choice_case() {
    verify("CASE S = {} -> 0 [] OTHER -> plus", "1..0", false);
}

#[test]
fn choice_use() {
    verify("plus", "1..0", true);
}

#[test]
fn choice_unused() {
    verify("0", "1..0", false);
}

#[test]
fn choice_repeat() {
    verify("plus - chosen - 1", "1..3", false);
}

#[test]
fn choice_guard() {
    verify("IF S = {} THEN 0 ELSE chosen", "1..0", false);
}

#[test]
fn unused_choice_inside_case_is_not_evaluated() {
    let template = SOURCE
        .replace(r"CHOOSE n \in S : TRUE", r"CASE TRUE -> (CHOOSE n \in S : TRUE) [] OTHER -> 0");
    verify_source(&template, "0", "1..0", false);
}

fn check_assert_let(next_body: &str, expect_error: bool) {
    let source = format!(
        r#"---- MODULE AssertDemand ----
EXTENDS Integers, TLC
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == {next_body}
====
"#
    );
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    for optimize in [true, false] {
        let r = migrate_str(&source, Some(cfg), &MigrateOptions { optimize, ..Default::default() })
            .unwrap();
        assert!(
            r.typecheck_errors.is_empty(),
            "optimize={optimize}: {:?}\n{}",
            r.typecheck_errors,
            r.code
        );
        let p = spock_types::load("assert_demand.spock", &r.code, None).unwrap();
        let report = check(
            &p,
            &Options { workers: 1, max_memory_bytes: Some(256 * 1024 * 1024), ..Options::exact() },
        );
        assert!(report.unchecked.is_empty());
        if expect_error {
            assert!(
                matches!(report.outcome, Outcome::Error { .. }),
                "optimize={optimize}: expected Error, got {:?}\n{}",
                report.outcome,
                r.code
            );
        } else {
            assert_eq!(report.outcome, Outcome::Ok, "optimize={optimize}:\n{}", r.code);
            assert_eq!(report.distinct, 2, "optimize={optimize}:\n{}", r.code);
        }
    }
}

#[test]
fn unused_or_untaken_assert_in_action_let_is_not_evaluated() {
    // Fails without the `Assert` arm in `expr_may_choose`.
    check_assert_let(r#"LET a == Assert(FALSE, "m") IN x' = 1 /\ y' = y"#, false);
    check_assert_let(
        r#"LET a == Assert(FALSE, "m") IN IF y = 1 THEN a /\ x' = 1 /\ y' = y ELSE x' = 1 /\ y' = y"#,
        false,
    );
}

#[test]
fn used_assert_in_action_let_still_errors() {
    check_assert_let(r#"LET a == Assert(FALSE, "m") IN a /\ x' = 1 /\ y' = y"#, true);
    check_assert_let(r#"LET a == Assert(FALSE, "m") IN a /\ x = 5 /\ x' = 1 /\ y' = y"#, true);
}

#[test]
fn action_let_follows_choice_through_indirect_calls() {
    let template = SOURCE
        .replace(
            "Pick(S) ==",
            r"A(d) == CHOOSE i \in d : TRUE
B(d) == A(d)
C(d) == B(d)
D(d) == C(d)
E(d) == D(d)
Pick(S) ==",
        )
        .replace(r"CHOOSE n \in S : TRUE", "E(S)");
    verify_source(&template, "0", "1..0", false);
    verify_source(&template, "plus", "1..0", true);
}

#[test]
fn a_choice_already_demanded_by_the_condition_is_shared() {
    let src = r"---- MODULE StrictRead ----
EXTENDS Integers
VARIABLE x
Pick(n) == CHOOSE y \in {n} : TRUE
Value(n) ==
    LET a == Pick(n)
        b == Pick(a)
        pos == b > 0
        bad == CHOOSE y \in {} : y > 0
    IN IF ~pos THEN bad ELSE b + b
Init == x = 1
Next == UNCHANGED x
Inv == Value(x) = 2
====";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    for optimize in [false, true] {
        let opts = MigrateOptions { optimize, ..Default::default() };
        for (n, bad) in [(1, false), (0, true)] {
            let text = src.replace("x = 1", &format!("x = {n}"));
            let r = migrate_str(&text, Some(cfg), &opts).unwrap();
            assert!(r.typecheck_errors.is_empty(), "{:?}\n{}", r.typecheck_errors, r.code);
            assert_eq!(r.code.matches("pick(").count(), 3, "{}", r.code);
            let p = spock_types::load("strict.spock", &r.code, None).unwrap();
            let result = check(&p, &Options { workers: 1, ..Options::exact() });
            if bad {
                assert!(matches!(result.outcome, Outcome::Error { .. }), "{result:?}");
            } else {
                assert_eq!(result.outcome, Outcome::Ok);
                assert_eq!(result.distinct, 1);
            }
        }
    }
}
