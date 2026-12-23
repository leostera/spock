//! Bounds in TLA+ range definitions keep the source arithmetic grouping.
use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

fn migrate_and_check(tla: &str, cfg: &str) -> (String, spock_engine::Report) {
    let run = |optimize| {
        let opts = MigrateOptions { optimize, ..MigrateOptions::default() };
        let output = migrate_str(tla, Some(cfg), &opts).expect("migrates");
        assert!(output.typecheck_errors.is_empty(), "{output:?}");
        let program = spock_types::load_all("bound.spock", &output.code, None).unwrap();
        let report = check(&program, &Options { workers: 1, ..Options::exact() });
        assert!(report.unchecked.is_empty(), "{report:?}");
        (output.code, report)
    };
    let (code, report) = run(true);
    let (plain, other) = run(false);
    assert_eq!(other.outcome.exit_code(), report.outcome.exit_code(), "{plain}");
    assert_eq!(other.distinct, report.distinct, "{plain}");
    (code, report)
}

#[test]
fn grouped_range_bounds_change_the_reachable_states() {
    let tla = r#"
---- MODULE Bounds ----
EXTENDS Naturals
Upper == (1 + 2) * 3
Keys == (5 - (3 - 1))..Upper
VARIABLE x
Init == x \in Keys
Next == UNCHANGED x
Valid == x >= 3
====
"#;
    let (code, report) = migrate_and_check(tla, "INIT Init\nNEXT Next\nINVARIANT Valid\n");
    assert_eq!(report.outcome, Outcome::Ok, "{code}");
    assert_eq!(report.distinct, 7, "{code}");
}

fn assert_each_edit_breaks_an_invariant(
    tla: &str,
    cfg: &str,
    distinct: u64,
    edits: &[(&str, &str)],
) {
    let (code, report) = migrate_and_check(tla, cfg);
    assert_eq!(report.outcome, spock_engine::Outcome::Ok, "{code}");
    assert_eq!(report.distinct, distinct, "{code}");
    for (from, to) in edits {
        assert!(tla.contains(from), "{from} is not in the module");
        let (code, report) = migrate_and_check(&tla.replacen(from, to, 1), cfg);
        assert!(
            matches!(report.outcome, spock_engine::Outcome::InvariantViolated { .. }),
            "{from} => {to}: {:?}\n{code}",
            report.outcome
        );
    }
}

#[test]
fn migrate_range_without_its_first_value_is_a_range() {
    // `(lo..hi) \ {lo}` becomes `lo+1..=hi` (including through `.cfg` overrides).
    let tla = r#"
---- MODULE RangeMinusFirst ----
EXTENDS Naturals
CONSTANT MaxN
NatOverride == 0..MaxN
Pos == Nat \ {0}
Gap == (0..4) \ {2}
DropLast == (0..4) \ {4}
VARIABLES a, b, c
vars == <<a, b, c>>
TypeOK == /\ a \in Pos
          /\ b \in Gap
          /\ c \in DropLast
Init == a = 1 /\ b = 0 /\ c = 0
Next == /\ a' = IF a < MaxN THEN a + 1 ELSE 1
        /\ b' = IF b = 1 THEN 3 ELSE IF b = 4 THEN 0 ELSE b + 1
        /\ c' = IF c = 3 THEN 0 ELSE c + 1
Spec == Init /\ [][Next]_vars
====
"#;
    let cfg = "SPECIFICATION Spec\nCONSTANT MaxN = 4\nNat <- NatOverride\nINVARIANT TypeOK\n";
    let (code, report) = migrate_and_check(tla, cfg);
    assert_eq!(report.outcome, spock_engine::Outcome::Ok, "{code}");
    assert_eq!(report.distinct, 4, "{code}");
    assert!(code.contains("type Pos = 1..=MAX_N;"), "{code}");
    assert!(!code.contains("type Gap ="), "must decline removing a middle element:\n{code}");
    assert!(!code.contains("type DropLast ="), "must decline removing the last element:\n{code}");

    // Hitting the removed element `2` in `Gap` or `4` in `DropLast` must still fail `TypeOK`.
    assert_each_edit_breaks_an_invariant(
        tla,
        cfg,
        4,
        &[
            ("IF b = 1 THEN 3 ELSE ", ""),
            ("IF c = 3 THEN 0 ELSE c + 1", "IF c = 4 THEN 0 ELSE c + 1"),
            ("IF a < MaxN THEN a + 1 ELSE 1", "IF a < MaxN THEN a + 1 ELSE 0"),
        ],
    );
}

#[test]
fn migrate_range_preserves_parentheses_and_structured_bound_equality() {
    let tla = r#"
---- MODULE RangeParens ----
EXTENDS Naturals
S == (0..((1 + 2) * 3)) \ {0}
NotFirst == (((1 + 2) * 3)..12) \ {1 + (2 * 3)}
VARIABLES a, b
vars == <<a, b>>
TypeOK == a \in S /\ b \in NotFirst
Init == a = 9 /\ b = 9
Next == UNCHANGED vars
Spec == Init /\ [][Next]_vars
====
"#;
    let cfg = "SPECIFICATION Spec\nINVARIANT TypeOK\n";
    let (code, report) = migrate_and_check(tla, cfg);
    assert_eq!(
        report.outcome,
        spock_engine::Outcome::Ok,
        "a = 9 in (0..((1+2)*3)) \\ {{0}} and b = 9 in (((1+2)*3)..12) \\ {{1+(2*3)}} must pass:\n{code}"
    );
    assert_eq!(report.distinct, 1, "{code}");
    assert!(code.contains("type S = 1..=(1 + 2) * 3;"), "{code}");
    assert!(
        !code.contains("type NotFirst ="),
        "removing 1 + (2 * 3) = 7 from 9..12 must not match lo = 9:\n{code}"
    );

    // Negative control: a = 10 is outside 1..=9 and must fail, and a = 0 must fail.
    let (bad_code, bad_report) = migrate_and_check(&tla.replace("a = 9", "a = 10"), cfg);
    assert!(
        matches!(bad_report.outcome, spock_engine::Outcome::InvariantViolated { .. }),
        "a = 10 must fail outside 1..=9: {:?}\n{bad_code}",
        bad_report.outcome
    );
    let (bad_code2, bad_report2) = migrate_and_check(&tla.replace("b = 9", "b = 7"), cfg);
    assert!(
        matches!(bad_report2.outcome, spock_engine::Outcome::InvariantViolated { .. }),
        "b = 7 must fail NotFirst (9..12): {:?}\n{bad_code2}",
        bad_report2.outcome
    );

    // Checked i64 reassociation: `1 + (M - M)` must not reassociate to `(1 + M) - M` (overflow).
    let assoc_tla = r#"
---- MODULE RangeAssoc ----
EXTENDS Naturals
M == 9223372036854775807
S == (0..(1 + (M - M))) \ {0}
VARIABLE x
TypeOK == x \in S
Init == x = 1
Next == UNCHANGED x
Spec == Init /\ [][Next]_x
====
"#;
    let (assoc_code, assoc_report) = migrate_and_check(assoc_tla, cfg);
    assert_eq!(
        assoc_report.outcome,
        spock_engine::Outcome::Ok,
        "1 + (M - M) must not overflow by reassociating:\n{assoc_code}"
    );
    assert_eq!(assoc_report.distinct, 1, "{assoc_code}");
    assert!(assoc_code.contains("1 + (9223372036854775807 - 9223372036854775807)"), "{assoc_code}");
}
