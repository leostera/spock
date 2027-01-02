//! A case's actual answer, and how it measures up to the model's `expect` (RFD0021).
//!
//! The actual answer is what the engine, the bounded symbolic checker or the prover reported,
//! untouched. The assessment is read from its typed outcome, never from a rendered report:
//! a complete answer that meets the expectation matches; runtime errors, limits, unknowns,
//! unchecked requirements and models with nothing to prove never do. A counterexample to
//! induction alone supplies no reachability proof. Consecution CTIs do not meet
//! `expect = invariant(..)` under the current conservative grading policy.

use spock_engine::{Outcome, Report};
use spock_ir::{Program, TypeDefKind};
use spock_smt::{
    CtiReachability, Failure, ObligationKind, ProveOutcome, ProveReport, SymbolicOutcome,
    SymbolicReport,
};
use spock_types::Expect;

use crate::SPEC_ERROR;

use super::select::FileProblem;

/// What running one case gave.
pub(crate) enum Actual {
    /// A trace-only model loaded successfully. No engine ran.
    Skipped { expect: Expect },
    /// The model loaded, and an engine answered.
    Answered { program: Box<Program>, expect: Expect, answer: Answer },
    /// Nothing answered: the file or the model has an error, or the run itself failed.
    NotRun(NotRun),
}

pub(crate) struct NotRun {
    pub(crate) problem: FileProblem,
    pub(crate) cause: NotRunCause,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum NotRunCause {
    /// The file couldn't be read or parsed, or the model doesn't lower.
    Source,
    /// Spock itself failed: a worker thread couldn't start or panicked.
    Infrastructure,
}

/// An engine's actual report.
pub(crate) enum Answer {
    /// Explicit-state search, on the CPU or the GPU, maybe from the cache.
    Checked { report: Report, cached: bool },
    /// Bounded symbolic search, and what it doesn't check.
    Symbolic { report: SymbolicReport, unchecked: Vec<String> },
    /// An inductive proof, with what it doesn't check and any reachability triage of its CTIs.
    Proved {
        report: ProveReport,
        triage: Vec<Option<CtiReachability>>,
        unchecked: Vec<String>,
        checked_vacuity: bool,
    },
}

/// How an actual answer measures up to the model's expectation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Verdict {
    /// Excluded by the model itself, independent of expectation grading.
    Skipped,
    /// A complete answer that is what the model expects.
    Matched,
    /// A definite answer other than the expected one.
    Mismatch,
    /// No definite answer about the expectation: unknown, unchecked, nothing to prove, a
    /// counterexample to induction whose reachability isn't known, or a bounded search that
    /// didn't find the expected violation.
    Incomplete,
    /// The spec has an error, the check hit a runtime error or a limit, or spock failed.
    Error,
}

/// Whether a run grades cases by their expectations or by their actual outcomes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Grading {
    Expectations,
    /// `--ignore-expect`: a case passes when its actual outcome is a success, and the exit
    /// code is the actual outcomes', for debuggers and oracles.
    ActualOutcomes,
}

/// A case's grade.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Assessment {
    /// The model's expectation; `None` when it didn't load.
    pub(crate) expected: Option<Expect>,
    pub(crate) verdict: Verdict,
    /// The exit code of the actual outcome alone, as a single-model run without expectations
    /// gives it.
    pub(crate) raw_exit: u8,
}

impl Assessment {
    pub(crate) fn passed(&self, grading: Grading) -> bool {
        match grading {
            Grading::Expectations => self.verdict == Verdict::Matched,
            Grading::ActualOutcomes => self.verdict != Verdict::Skipped && self.raw_exit == 0,
        }
    }

    /// The additive fields of a case's JSON report.
    pub(crate) fn json(&self, grading: Grading) -> spock_report::json::Assessment {
        spock_report::json::Assessment {
            expected: self.expected.as_ref().map(Expect::to_string),
            expectation_matched: self.verdict == Verdict::Matched,
            passed: self.passed(grading),
        }
    }
}

impl Actual {
    pub(crate) fn assess(&self) -> Assessment {
        match self {
            Actual::Skipped { expect } => Assessment {
                expected: Some(expect.clone()),
                verdict: Verdict::Skipped,
                raw_exit: 0,
            },
            Actual::NotRun(_) => {
                Assessment { expected: None, verdict: Verdict::Error, raw_exit: SPEC_ERROR }
            }
            Actual::Answered { expect, answer, .. } => Assessment {
                expected: Some(expect.clone()),
                verdict: answer.verdict(expect),
                raw_exit: answer.raw_exit(),
            },
        }
    }

    /// The actual outcome in a few words, as a suite's `ok`/`FAIL` line writes it.
    pub(crate) fn describe(&self) -> String {
        match self {
            Actual::Skipped { .. } => "not checked (check = false)".into(),
            Actual::NotRun(not) => {
                let kind = match not.cause {
                    NotRunCause::Source => "error",
                    NotRunCause::Infrastructure => "infrastructure error",
                };
                format!("{kind}: {}", not.problem.message)
            }
            Actual::Answered { answer, expect, .. } => answer.describe(expect),
        }
    }
}

impl Answer {
    fn verdict(&self, expect: &Expect) -> Verdict {
        match self {
            Answer::Checked { report, .. } => checked_verdict(expect, report),
            Answer::Symbolic { report, unchecked } => symbolic_verdict(expect, report, unchecked),
            Answer::Proved { report, unchecked, checked_vacuity, .. } => {
                proof_verdict(expect, report, unchecked, *checked_vacuity)
            }
        }
    }

    fn raw_exit(&self) -> u8 {
        let code = match self {
            Answer::Checked { report, .. } => report.outcome.exit_code(),
            Answer::Symbolic { report, .. } => symbolic_exit(&report.outcome),
            Answer::Proved { report, .. } => report.outcome.exit_code(),
        };
        u8::try_from(code).unwrap_or(SPEC_ERROR)
    }

    fn describe(&self, expect: &Expect) -> String {
        match self {
            Answer::Checked { report, .. } => {
                describe_unchecked(describe_check(&report.outcome), &report.unchecked)
            }
            Answer::Symbolic { report, unchecked } => {
                describe_unchecked(describe_symbolic(report), unchecked)
            }
            Answer::Proved { report, unchecked, .. } => describe_proof(report, unchecked, expect),
        }
    }
}

/// The exit code of `spock check --symbolic` for a bounded symbolic outcome (RFD0009).
pub(crate) fn symbolic_exit(outcome: &SymbolicOutcome) -> i32 {
    match outcome {
        SymbolicOutcome::Ok => 0,
        SymbolicOutcome::AssumptionViolated { .. } => 10,
        SymbolicOutcome::InvariantViolated { .. } | SymbolicOutcome::ContractViolated { .. } => 12,
        SymbolicOutcome::PropertyViolated { .. } => 13,
        SymbolicOutcome::Unknown { .. } => 15,
        SymbolicOutcome::Error { .. } => i32::from(SPEC_ERROR),
    }
}

/// Whether `program` leaves a type or a constant unbound, so only a proof can check it.
pub(crate) fn is_abstract(program: &Program) -> bool {
    program.types.iter().any(|t| matches!(t.kind, TypeDefKind::Abstract))
        || program.consts.iter().any(|c| c.value.is_none())
}

/// Whether `program`'s model asks for anything a proof checks.
pub(crate) fn has_proof_obligations(program: &Program) -> bool {
    let m = &program.model;
    if program.has_contracts()
        || !m.invariants.is_empty()
        || !m.inductive.is_empty()
        || !m.step_properties.is_empty()
    {
        return true;
    }
    m.properties.iter().any(|p| spock_report::temporal_proof_candidate(&p.formula))
}

fn describe_unchecked(actual: String, unchecked: &[String]) -> String {
    if unchecked.is_empty() {
        actual
    } else {
        format!("{actual}; unchecked: {}", unchecked.join(", "))
    }
}

fn named(want: &Option<String>, name: &str) -> bool {
    want.as_deref().is_none_or(|w| w == name)
}

fn checked_verdict(expect: &Expect, report: &Report) -> Verdict {
    let outcome = &report.outcome;
    if matches!(outcome, Outcome::Error { .. }) {
        return Verdict::Error;
    }
    if !report.unchecked.is_empty() {
        return Verdict::Incomplete;
    }
    if matches_check_expect(expect, outcome) {
        return Verdict::Matched;
    }
    match outcome {
        Outcome::Error { .. } => Verdict::Error,
        Outcome::Ok if !report.unchecked.is_empty() => Verdict::Incomplete,
        _ => Verdict::Mismatch,
    }
}

fn matches_check_expect(expect: &Expect, outcome: &Outcome) -> bool {
    match (expect, outcome) {
        (Expect::Ok, Outcome::Ok) => true,
        (Expect::Deadlock, Outcome::Deadlock { .. }) => true,
        (Expect::Assumption(want), Outcome::AssumptionViolated { name }) => named(want, name),
        (Expect::Contract(want), Outcome::ContractViolated { name, .. }) => named(want, name),
        (Expect::Invariant(want), Outcome::InvariantViolated { name, .. }) => named(want, name),
        (Expect::StepProperty(want), Outcome::PropertyViolated { name, .. }) => named(want, name),
        (Expect::Property(want), Outcome::TemporalViolated { name, .. }) => named(want, name),
        _ => false,
    }
}

fn describe_check(outcome: &Outcome) -> String {
    match outcome {
        Outcome::Ok => "ok".into(),
        Outcome::Deadlock { .. } => "deadlock".into(),
        Outcome::AssumptionViolated { name } => format!("assumption({name})"),
        Outcome::ContractViolated { name, .. } => format!("contract({name})"),
        Outcome::InvariantViolated { name, .. } => format!("invariant({name})"),
        Outcome::PropertyViolated { name, .. } => format!("step_property({name})"),
        Outcome::TemporalViolated { name, .. } => format!("property({name})"),
        Outcome::Error { message, .. } => format!("error: {message}"),
    }
}

/// A bounded symbolic violation is a real behavior, so it meets an expected violation; finding
/// none within the depth says nothing beyond it.
fn symbolic_verdict(expect: &Expect, report: &SymbolicReport, unchecked: &[String]) -> Verdict {
    match (expect, &report.outcome) {
        (_, SymbolicOutcome::Error { .. }) => Verdict::Error,
        (_, SymbolicOutcome::Unknown { .. }) => Verdict::Incomplete,
        _ if !unchecked.is_empty() => Verdict::Incomplete,
        (Expect::Ok, SymbolicOutcome::Ok) => Verdict::Matched,
        (_, SymbolicOutcome::Ok) => Verdict::Incomplete,
        (Expect::Assumption(want), SymbolicOutcome::AssumptionViolated { name })
        | (Expect::Contract(want), SymbolicOutcome::ContractViolated { name, .. })
        | (Expect::Invariant(want), SymbolicOutcome::InvariantViolated { name, .. })
        | (Expect::StepProperty(want), SymbolicOutcome::PropertyViolated { name, .. })
            if named(want, name) =>
        {
            Verdict::Matched
        }
        _ => Verdict::Mismatch,
    }
}

fn describe_symbolic(report: &SymbolicReport) -> String {
    match &report.outcome {
        SymbolicOutcome::Ok => format!("ok up to depth {}", report.depth_checked),
        SymbolicOutcome::AssumptionViolated { name } => format!("assumption({name})"),
        SymbolicOutcome::ContractViolated { name, .. } => format!("contract({name})"),
        SymbolicOutcome::InvariantViolated { name, .. } => format!("invariant({name})"),
        SymbolicOutcome::PropertyViolated { name, .. } => format!("step_property({name})"),
        SymbolicOutcome::Unknown { depth, reason } => format!("unknown at depth {depth}: {reason}"),
        SymbolicOutcome::Error { message, .. } => format!("error: {message}"),
    }
}

fn base_target(target: &str) -> &str {
    target.split_once('#').map_or(target, |(base, _)| base)
}

/// An initiation failure: a state `init` reaches, so a real violation.
fn is_initiation(kind: ObligationKind) -> bool {
    matches!(kind, ObligationKind::InitType | ObligationKind::InitInductive)
}

/// A well-definedness failure without a pre-state: evaluating `init` itself fails, the runtime
/// error `spock check` reports with exit 150.
fn is_evaluation_error(failure: &Failure) -> bool {
    failure.kind == ObligationKind::WellDefined
        && failure.cti.pre.is_none()
        && !failure.target.starts_with("requires ")
        && !failure.target.starts_with("ensures ")
}

/// Whether a failed obligation is only a counterexample to induction, whose pre-state may be
/// unreachable.
fn is_cti_only(kind: ObligationKind) -> bool {
    matches!(
        kind,
        ObligationKind::StepType
            | ObligationKind::StepInductive
            | ObligationKind::SafetyInvariant
            | ObligationKind::StepProperty
    )
}

/// Whether a proof meets `expect`. Deliberately narrow (RFD0021): `expect = ok` needs every
/// applicable obligation proved with nothing unchecked, and an expected invariant violation
/// needs an initiation failure, a state `init` really reaches; a counterexample to induction
/// never matches.
fn matches_prove_expect(expect: &Expect, outcome: &ProveOutcome, unchecked: &[String]) -> bool {
    match (expect, outcome) {
        (Expect::Ok, ProveOutcome::Proved) => unchecked.is_empty(),
        (Expect::Assumption(want), ProveOutcome::Failed { failures }) => failures.iter().any(|f| {
            f.kind == ObligationKind::Vacuity
                && f.target_span.is_none()
                && f.target != "init"
                && named(want, base_target(&f.target))
        }),
        (Expect::Invariant(want), ProveOutcome::Failed { failures }) => {
            !failures.iter().any(is_evaluation_error)
                && failures
                    .iter()
                    .any(|f| is_initiation(f.kind) && named(want, base_target(&f.target)))
        }
        _ => false,
    }
}

fn proof_verdict(
    expect: &Expect,
    report: &ProveReport,
    unchecked: &[String],
    checked_vacuity: bool,
) -> Verdict {
    if matches!(&report.outcome, ProveOutcome::Error { .. })
        || matches!(&report.outcome, ProveOutcome::Failed { failures } if failures.iter().any(is_evaluation_error))
    {
        return Verdict::Error;
    }
    if report.unknown > 0 || !unchecked.is_empty() {
        return Verdict::Incomplete;
    }
    if report.obligations > 0 && matches_prove_expect(expect, &report.outcome, unchecked) {
        return Verdict::Matched;
    }
    match &report.outcome {
        ProveOutcome::Error { .. } => Verdict::Error,
        ProveOutcome::Unknown { .. } | ProveOutcome::Aborted { .. } => Verdict::Incomplete,
        ProveOutcome::Proved => proved_verdict(expect, unchecked, checked_vacuity),
        ProveOutcome::Failed { failures } => failed_verdict(expect, failures),
    }
}

/// Every applicable obligation is proved, yet the expectation isn't met.
fn proved_verdict(expect: &Expect, unchecked: &[String], checked_vacuity: bool) -> Verdict {
    match expect {
        // Something is unchecked, or there was nothing to prove.
        Expect::Ok | Expect::Deadlock => Verdict::Incomplete,
        Expect::Property(want) => {
            let open = match want {
                Some(name) => unchecked.contains(name),
                None => unchecked.iter().any(|name| name != "deadlock"),
            };
            if open { Verdict::Incomplete } else { Verdict::Mismatch }
        }
        Expect::Assumption(_) if !checked_vacuity => Verdict::Incomplete,
        // The invariants and step properties hold on every reachable state, and the
        // assumptions are satisfiable: the expected violation can't happen.
        Expect::Assumption(_)
        | Expect::Contract(_)
        | Expect::Invariant(_)
        | Expect::StepProperty(_) => Verdict::Mismatch,
    }
}

fn failed_verdict(expect: &Expect, failures: &[Failure]) -> Verdict {
    if failures.iter().any(is_evaluation_error) {
        return Verdict::Error;
    }
    match expect {
        Expect::Ok => Verdict::Mismatch,
        // Consecution CTIs alone do not meet a reachable-violation expectation. Grading
        // stays conservative; separate bounded triage may still report a reachable witness.
        Expect::Contract(_) => Verdict::Incomplete,
        _ if failures.iter().all(|f| is_cti_only(f.kind)) => Verdict::Incomplete,
        _ => Verdict::Mismatch,
    }
}

fn describe_proof(report: &ProveReport, unchecked: &[String], expect: &Expect) -> String {
    match &report.outcome {
        ProveOutcome::Proved if !unchecked.is_empty() => format!(
            "unchecked: {} (proved {}/{} obligations)",
            unchecked.join(", "),
            report.proved,
            report.obligations
        ),
        ProveOutcome::Proved if report.obligations == 0 => {
            "nothing to prove (0 obligations)".into()
        }
        ProveOutcome::Proved => {
            format!("proved {}/{} obligations", report.proved, report.obligations)
        }
        ProveOutcome::Failed { failures } => describe_failures(report, failures, expect),
        ProveOutcome::Unknown { .. } => format!(
            "unknown ({}/{} proved, {} unknown)",
            report.proved, report.obligations, report.unknown
        ),
        ProveOutcome::Aborted { reason } => {
            format!("aborted ({reason}; {}/{} proved)", report.proved, report.obligations)
        }
        ProveOutcome::Error { message, .. } => format!("error: {message}"),
    }
}

fn describe_failures(report: &ProveReport, failures: &[Failure], expect: &Expect) -> String {
    if let Some(f) = failures.iter().find(|f| is_evaluation_error(f)) {
        return format!("evaluation error ({})", f.label);
    }
    let Some(f) = failures.first() else {
        return format!("failed ({}/{})", report.proved, report.obligations);
    };
    let target = base_target(&f.target);
    match f.kind {
        ObligationKind::Vacuity if f.target_span.is_some() => f.label.clone(),
        ObligationKind::Vacuity if f.target == "init" => "init has no enabled branch".into(),
        ObligationKind::Vacuity => "assumption".into(),
        ObligationKind::WellDefined => format!("well-definedness CTI ({target})"),
        kind if is_initiation(kind) => format!("invariant({target})"),
        ObligationKind::InitProperty => format!("property({target})"),
        kind if is_cti_only(kind) => {
            if matches!(expect, Expect::Invariant(_) | Expect::StepProperty(_)) {
                format!(
                    "counterexample to induction for {target}; not graded as an expected reachable violation"
                )
            } else {
                format!("{target} is not inductive")
            }
        }
        _ => format!("failed({target})"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use spock_smt::Cti;
    use std::time::Duration;

    fn proof(outcome: ProveOutcome, obligations: usize) -> ProveReport {
        ProveReport {
            obligations,
            proved: usize::from(matches!(outcome, ProveOutcome::Proved)) * obligations,
            failed: usize::from(matches!(outcome, ProveOutcome::Failed { .. })),
            unknown: usize::from(matches!(outcome, ProveOutcome::Unknown { .. })),
            unknowns: Vec::new(),
            proved_total_maps: Vec::new(),
            elapsed: Duration::ZERO,
            outcome,
        }
    }

    fn failure(kind: ObligationKind, pre: bool) -> Failure {
        Failure {
            target_span: None,
            kind,
            label: "test obligation".to_owned(),
            action: None,
            target: "State::safe#2".to_owned(),
            cti: Cti {
                pre: pre.then(|| spock_smt::DecodedState {
                    fields: Vec::new(),
                    action: None,
                    args: Vec::new(),
                }),
                post: None,
                decode_error: None,
            },
            smt: None,
        }
    }

    #[test]
    fn only_reachable_initiation_failures_match_invariant_expectations() {
        let expect = Expect::Invariant(Some("State::safe".to_owned()));
        for kind in [ObligationKind::InitType, ObligationKind::InitInductive] {
            let report = proof(ProveOutcome::Failed { failures: vec![failure(kind, false)] }, 1);
            assert_eq!(proof_verdict(&expect, &report, &[], true), Verdict::Matched);
            assert_eq!(
                proof_verdict(&Expect::Invariant(Some("other".into())), &report, &[], true),
                Verdict::Mismatch
            );
        }
        for kind in [
            ObligationKind::StepType,
            ObligationKind::StepInductive,
            ObligationKind::SafetyInvariant,
            ObligationKind::StepProperty,
        ] {
            let report = proof(ProveOutcome::Failed { failures: vec![failure(kind, true)] }, 1);
            assert_eq!(proof_verdict(&expect, &report, &[], true), Verdict::Incomplete);
            assert!(
                describe_proof(&report, &[], &expect)
                    .contains("not graded as an expected reachable violation")
            );
        }
    }

    #[test]
    fn no_work_unknown_unchecked_vacuity_and_evaluation_errors_never_prove_ok() {
        let complete = proof(ProveOutcome::Proved, 3);
        assert_eq!(proof_verdict(&Expect::Ok, &complete, &[], true), Verdict::Matched);
        assert_eq!(
            proof_verdict(&Expect::Ok, &complete, &["deadlock".into()], true),
            Verdict::Incomplete
        );
        let empty = proof(ProveOutcome::Proved, 0);
        assert_eq!(proof_verdict(&Expect::Ok, &empty, &[], true), Verdict::Incomplete);
        let unknown = proof(ProveOutcome::Unknown { unknowns: Vec::new() }, 1);
        assert_eq!(proof_verdict(&Expect::Ok, &unknown, &[], true), Verdict::Incomplete);
        let vacuity = proof(
            ProveOutcome::Failed { failures: vec![failure(ObligationKind::Vacuity, false)] },
            1,
        );
        assert_eq!(proof_verdict(&Expect::Ok, &vacuity, &[], true), Verdict::Mismatch);
        assert_eq!(proof_verdict(&Expect::Assumption(None), &vacuity, &[], true), Verdict::Matched);
        let mut empty_domain = failure(ObligationKind::Vacuity, false);
        empty_domain.target_span = Some(spock_ir::Span::default());
        let impossible = ProveOutcome::Failed { failures: vec![empty_domain] };
        assert!(!matches_prove_expect(&Expect::Assumption(None), &impossible, &[]));
        let mut empty_init = failure(ObligationKind::Vacuity, false);
        empty_init.target = "init".into();
        let disabled = ProveOutcome::Failed { failures: vec![empty_init] };
        assert!(!matches_prove_expect(&Expect::Assumption(None), &disabled, &[]));
        let eval = proof(
            ProveOutcome::Failed { failures: vec![failure(ObligationKind::WellDefined, false)] },
            1,
        );
        assert_eq!(proof_verdict(&Expect::Invariant(None), &eval, &[], true), Verdict::Error);
        let mut mixed = proof(
            ProveOutcome::Failed { failures: vec![failure(ObligationKind::InitInductive, false)] },
            2,
        );
        mixed.unknown = 1;
        assert_eq!(proof_verdict(&Expect::Invariant(None), &mixed, &[], true), Verdict::Incomplete);
    }

    #[test]
    fn bounded_symbolic_evidence_and_raw_grading_are_distinct_from_expectations() {
        let mut report = SymbolicReport {
            depth_checked: 4,
            elapsed: Duration::ZERO,
            outcome: SymbolicOutcome::Ok,
            trace_decode_error: None,
            smt: None,
        };
        assert_eq!(symbolic_verdict(&Expect::Ok, &report, &[]), Verdict::Matched);
        assert_eq!(symbolic_verdict(&Expect::Invariant(None), &report, &[]), Verdict::Incomplete);
        assert_eq!(
            symbolic_verdict(&Expect::Ok, &report, &["liveness".into()]),
            Verdict::Incomplete
        );
        report.outcome = SymbolicOutcome::Unknown { depth: 3, reason: "timeout".into() };
        assert_eq!(symbolic_verdict(&Expect::Ok, &report, &[]), Verdict::Incomplete);
        let matched_bug = Assessment {
            expected: Some(Expect::Invariant(None)),
            verdict: Verdict::Matched,
            raw_exit: 12,
        };
        assert!(matched_bug.passed(Grading::Expectations));
        assert!(!matched_bug.passed(Grading::ActualOutcomes));
        let missing_bug = Assessment {
            expected: Some(Expect::Invariant(None)),
            verdict: Verdict::Mismatch,
            raw_exit: 0,
        };
        assert!(!missing_bug.passed(Grading::Expectations));
        assert!(missing_bug.passed(Grading::ActualOutcomes));
    }
}
