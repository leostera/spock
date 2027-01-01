//! Regression tests for the `spock diff` exit-code contract (RFD0028):
//! 0 identical/bisimilar/refines_*, 1 differs, 15 unknown, 150 error, and worst selection
//! across multiple model pairs.

use spock_diff::{DiffReport, SideInfo, StructuralDiff, Verdict, worst_exit_code};

fn report(verdict: Verdict) -> DiffReport {
    let side = SideInfo { path: "spec.spock".into(), cfg: None, model: Some("m".into()) };
    DiffReport {
        a: side.clone(),
        b: side,
        verdict,
        structural: StructuralDiff::default(),
        behaviour: None,
        witness: None,
        properties: Vec::new(),
        notes: Vec::new(),
    }
}

const ALL_VERDICTS: [Verdict; 7] = [
    Verdict::Identical,
    Verdict::Bisimilar,
    Verdict::RefinesAB,
    Verdict::RefinesBA,
    Verdict::Differs,
    Verdict::Unknown,
    Verdict::Error,
];

#[test]
fn every_verdict_maps_to_its_contract_exit_code() {
    let expected = [
        (Verdict::Identical, 0),
        (Verdict::Bisimilar, 0),
        (Verdict::RefinesAB, 0),
        (Verdict::RefinesBA, 0),
        (Verdict::Differs, 1),
        (Verdict::Unknown, 15),
        (Verdict::Error, 150),
    ];
    for (verdict, code) in expected {
        assert_eq!(verdict.exit_code(), code, "verdict {verdict:?}");
        assert_eq!(worst_exit_code(&[report(verdict)]), code, "worst for {verdict:?}");
    }
}

#[test]
fn empty_report_list_exits_zero() {
    assert_eq!(worst_exit_code(&[]), 0);
}

#[test]
fn all_good_verdicts_together_exit_zero() {
    let good = [Verdict::Identical, Verdict::Bisimilar, Verdict::RefinesAB, Verdict::RefinesBA];
    let reports: Vec<DiffReport> = good.iter().copied().map(report).collect();
    assert_eq!(worst_exit_code(&reports), 0);
}

#[test]
fn differs_dominates_every_good_verdict_and_exits_one() {
    let good = [Verdict::Identical, Verdict::Bisimilar, Verdict::RefinesAB, Verdict::RefinesBA];
    for verdict in good {
        // differs before and after the good verdict, so order cannot matter.
        assert_eq!(worst_exit_code(&[report(Verdict::Differs), report(verdict)]), 1);
        assert_eq!(worst_exit_code(&[report(verdict), report(Verdict::Differs)]), 1);
    }
    assert_eq!(
        worst_exit_code(&[
            report(Verdict::Identical),
            report(Verdict::Differs),
            report(Verdict::RefinesAB),
        ]),
        1
    );
}

#[test]
fn unknown_and_error_dominate_differs() {
    for worse in [Verdict::Unknown, Verdict::Error] {
        let expected = worse.exit_code();
        assert_eq!(worst_exit_code(&[report(Verdict::Differs), report(worse)]), expected);
        assert_eq!(worst_exit_code(&[report(worse), report(Verdict::Differs)]), expected);
        assert_eq!(
            worst_exit_code(&[report(Verdict::Identical), report(Verdict::Differs), report(worse)]),
            expected
        );
    }
}

#[test]
fn error_dominates_unknown() {
    assert_eq!(worst_exit_code(&[report(Verdict::Unknown), report(Verdict::Error)]), 150);
    assert_eq!(worst_exit_code(&[report(Verdict::Error), report(Verdict::Unknown)]), 150);
}

#[test]
fn worst_selection_is_order_independent_over_all_verdicts() {
    for worst in ALL_VERDICTS {
        // Every report is at most as severe as `worst`.
        let reports: Vec<DiffReport> = ALL_VERDICTS
            .iter()
            .copied()
            .filter(|v| v.severity() <= worst.severity())
            .map(report)
            .collect();
        assert_eq!(worst_exit_code(&reports), worst.exit_code(), "worst {worst:?}");

        // Reversing the order yields the same code.
        let mut reversed = reports.clone();
        reversed.reverse();
        assert_eq!(worst_exit_code(&reversed), worst.exit_code(), "reversed worst {worst:?}");
    }
}
