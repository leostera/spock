//! Reports for `spock prove` and `spock check --symbolic` (RFD0009).

use std::fmt::Write as _;

use spock_engine::State;
use spock_ir::{Program, Temporal};
use spock_smt::{
    CtiReachability, DecodedState, Failure, ObligationKind, ProveOutcome, ProveReport,
    SymbolicOutcome, SymbolicReport,
};

use crate::{Sources, quote, show, states};

fn as_state(s: &DecodedState) -> State {
    State { action: s.action, args: s.args.clone(), fields: s.fields.clone() }
}

/// Formats a failed obligation's positive label (`"A preserves B"`, `"A establishes B"`, ...)
/// as a clear failure message (`"A doesn't preserve B"`, `"A doesn't establish B"`, ...).
fn failure_headline(f: &Failure) -> String {
    if f.kind == ObligationKind::Vacuity {
        if f.target == "init" && f.target_span.is_none() {
            return "init has no enabled branch under the model assumptions (vacuous proof)"
                .to_owned();
        }
        return f.label.clone();
    }
    for (pos, neg) in [
        (" preserves ", " doesn't preserve "),
        (" establishes ", " doesn't establish "),
        (" satisfies ", " doesn't satisfy "),
        (" implies ", " doesn't imply "),
    ] {
        if let Some((lhs, rhs)) = f.label.split_once(pos) {
            return format!("{lhs}{neg}{rhs}");
        }
    }
    f.label.clone()
}

/// Top-level extended operators are either encoded in full or rejected
/// by the encoder. Unlike ordinary temporal parts they are never silently
/// skipped. Only credit them when a result confirms the corresponding mode.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Extensions {
    Unconfirmed,
    Proof,
    Symbolic,
}

/// Conservative shared coverage before either SMT engine has run.
pub fn smt_unchecked(program: &Program) -> Vec<String> {
    unchecked(program, Extensions::Unconfirmed, None)
}

/// Whether an abstract model can request a proof. The encoder still
/// checks every extended body and rejects unsupported shapes.
pub fn temporal_proof_candidate(t: &Temporal) -> bool {
    temporal_is_smt_safety(t, Extensions::Proof)
}

pub fn prove_unchecked(program: &Program, report: &ProveReport) -> Vec<String> {
    let decided = match &report.outcome {
        ProveOutcome::Proved => report.obligations > 0,
        ProveOutcome::Failed { failures } => {
            report.unknown == 0 && failures.iter().any(|f| f.kind != ObligationKind::Vacuity)
        }
        _ => false,
    };
    if decided { unchecked(program, Extensions::Proof, None) } else { smt_unchecked(program) }
}

pub fn symbolic_unchecked(program: &Program, report: &SymbolicReport) -> Vec<String> {
    match &report.outcome {
        SymbolicOutcome::Ok => unchecked(program, Extensions::Symbolic, None),
        SymbolicOutcome::PropertyViolated { name, .. } => {
            // The first failure may precede other monitors at this depth.
            // A counterexample settles its own property, even if it is split.
            unchecked(program, Extensions::Unconfirmed, Some(name))
        }
        _ => smt_unchecked(program),
    }
}

fn unchecked(program: &Program, extensions: Extensions, violated: Option<&str>) -> Vec<String> {
    let mut out = Vec::new();
    if program.model.deadlock {
        out.push("deadlock".to_owned());
    }
    for prop in &program.model.properties {
        if Some(prop.name.as_str()) != violated
            && !temporal_is_smt_safety(&prop.formula, extensions)
        {
            out.push(prop.name.clone());
        }
    }
    out
}

fn temporal_is_smt_safety(t: &Temporal, extensions: Extensions) -> bool {
    match t {
        Temporal::And(xs) => xs.iter().all(|x| temporal_is_smt_safety(x, extensions)),
        Temporal::All(_, _, inner) => temporal_is_smt_safety(inner, extensions),
        Temporal::Guarantees(..) | Temporal::ForallVar { .. } => {
            extensions != Extensions::Unconfirmed
        }
        Temporal::ExistsVar { .. } => extensions == Extensions::Symbolic,
        Temporal::State(_, _) => true,
        Temporal::Always(inner) => {
            matches!(inner.as_ref(), Temporal::State(_, _) | Temporal::Step(_, _))
        }
        Temporal::Not(inner) => matches!(
            inner.as_ref(),
            Temporal::Eventually(ev) if matches!(ev.as_ref(), Temporal::State(_, _))
        ),
        _ => false,
    }
}

fn write_failure(out: &mut String, sources: &Sources, f: &Failure) {
    let program = sources.program;
    let target = f.target.split_once('#').map_or(f.target.as_str(), |(base, _)| base);
    let span = f.target_span.or_else(|| match f.kind {
        ObligationKind::Vacuity => None,
        _ => sources.function(target),
    });
    *out += &sources.error(failure_headline(f), span);
    match (&f.cti.pre, &f.cti.post) {
        (Some(pre), Some(post)) => {
            *out += "counterexample to induction:\n";
            *out +=
                &show::cti_in_color(program, &as_state(pre), Some(&as_state(post)), sources.color);
        }
        (Some(pre), None) => {
            *out += "counterexample state:\n";
            *out += &show::cti_in_color(program, &as_state(pre), None, sources.color);
        }
        (None, Some(post)) => {
            let one = [as_state(post)];
            *out += if f.cti.decode_error.is_some() {
                "counterexample post-state:\n"
            } else {
                "counterexample initial state:\n"
            };
            *out += &show::trace_in_color(program, &one, sources.color);
        }
        (None, None) => {}
    }
    if let Some(err) = &f.cti.decode_error {
        let _ = writeln!(out, "  (counterexample could not be decoded completely: {err})");
    }
    if let Some(smt) = &f.smt {
        let _ = writeln!(out, "--- smt-lib2 ---\n{smt}");
    }
}

fn write_unknowns(out: &mut String, unknowns: &[spock_smt::UnknownObligation]) {
    for u in unknowns {
        let _ = writeln!(out, "warning: solver returned unknown for {}: {}", u.label, u.reason);
        if let Some(smt) = &u.smt {
            let _ = writeln!(out, "--- smt-lib2 ---\n{smt}");
        }
    }
}

fn write_triage(out: &mut String, sources: &Sources, reachability: &CtiReachability) {
    let program = sources.program;
    match reachability {
        CtiReachability::Reachable { witness } => {
            let steps = witness.len().saturating_sub(1);
            let unit = if steps == 1 { "step" } else { "steps" };
            let _ = writeln!(out, "triage: pre-state is reachable in {steps} {unit} (real bug):");
            let states: Vec<State> = witness.iter().map(as_state).collect();
            *out += &show::trace_in_color(program, &states, sources.color);
        }
        CtiReachability::Unreachable { depth } => {
            let unit = if *depth == 1 { "step" } else { "steps" };
            let _ = writeln!(
                out,
                "triage: pre-state is unreachable within {depth} {unit} (strengthen `inductive`)"
            );
        }
    }
}

/// The report of an inductive proof, as `spock prove` prints it.
pub fn prove(sources: &Sources, report: &ProveReport) -> String {
    prove_with_triage(sources, report, &[])
}

/// The report of an inductive proof with optional per-failure CTI reachability triage.
pub fn prove_with_triage(
    sources: &Sources,
    report: &ProveReport,
    triage: &[Option<CtiReachability>],
) -> String {
    let program = sources.program;
    let model = &program.model.name;
    let mut out = String::new();
    match &report.outcome {
        ProveOutcome::Proved => {}
        ProveOutcome::Failed { failures } => {
            for (i, f) in failures.iter().enumerate() {
                write_failure(&mut out, sources, f);
                if let Some(Some(reach)) = triage.get(i) {
                    write_triage(&mut out, sources, reach);
                }
            }
            write_unknowns(&mut out, &report.unknowns);
        }
        ProveOutcome::Unknown { unknowns } => {
            let list = if report.unknowns.is_empty() { unknowns } else { &report.unknowns };
            write_unknowns(&mut out, list);
        }
        ProveOutcome::Aborted { reason } => {
            out += &sources.error(format!("proof aborted: {reason}"), None);
        }
        ProveOutcome::Error { message, span } => {
            out += &sources.error(message.clone(), *span);
        }
    }
    let elapsed = show::seconds(report.elapsed);
    let unchecked = prove_unchecked(program, report);
    match &report.outcome {
        ProveOutcome::Proved if report.obligations == 0 && !unchecked.is_empty() => {
            let _ = writeln!(out, "{model}: nothing to prove (0 obligations in {elapsed})");
        }
        ProveOutcome::Proved => {
            let _ = writeln!(
                out,
                "{model}: proved {}/{} obligations in {elapsed} 🖖",
                report.proved, report.obligations
            );
        }
        ProveOutcome::Failed { .. } if report.unknown > 0 => {
            let _ = writeln!(
                out,
                "{model}: failed ({}/{} proved, {} failed, {} unknown in {elapsed})",
                report.proved, report.obligations, report.failed, report.unknown
            );
        }
        ProveOutcome::Failed { .. } => {
            let _ = writeln!(
                out,
                "{model}: failed ({}/{} proved, {} failed in {elapsed})",
                report.proved, report.obligations, report.failed
            );
        }
        ProveOutcome::Unknown { .. } => {
            let _ = writeln!(
                out,
                "{model}: unknown ({}/{} proved, {} unknown in {elapsed})",
                report.proved, report.obligations, report.unknown
            );
        }
        ProveOutcome::Aborted { reason } => {
            let _ = writeln!(
                out,
                "{model}: aborted ({reason}; {}/{} proved in {elapsed})",
                report.proved, report.obligations
            );
        }
        ProveOutcome::Error { .. } => {
            let _ = writeln!(out, "{model}: error in {elapsed}");
        }
    }
    if !unchecked.is_empty() && !matches!(report.outcome, ProveOutcome::Error { .. }) {
        let _ = writeln!(out, "warning: not checked by `spock prove`: {}", unchecked.join(", "));
    }
    if let Some(q) = quote::for_prove(model, &report.outcome) {
        out += &q;
    }
    out
}

/// The report of a bounded symbolic check, as `spock check --symbolic` prints it.
pub fn symbolic(sources: &Sources, report: &SymbolicReport) -> String {
    let program = sources.program;
    let model = &program.model.name;
    let behavior = |what: &str, trace: &[DecodedState]| {
        if trace.is_empty() {
            return match &report.trace_decode_error {
                Some(err) => format!("  (counterexample trace could not be decoded: {err})\n"),
                None => "  (counterexample trace could not be decoded completely)\n".to_owned(),
            };
        }
        let converted: Vec<State> = trace.iter().map(as_state).collect();
        let what = if report.trace_decode_error.is_some() {
            "decoded prefix of the counterexample"
        } else {
            what
        };
        let mut rendered = format!(
            "{what}, {}:\n{}",
            states(converted.len()),
            show::trace_in_color(program, &converted, sources.color)
        );
        if let Some(err) = &report.trace_decode_error {
            let _ =
                writeln!(rendered, "  (counterexample trace truncated: could not decode {err})");
        }
        rendered
    };
    let mut out = match &report.outcome {
        SymbolicOutcome::Ok => String::new(),
        SymbolicOutcome::AssumptionViolated { name } => {
            sources.error(format!("assumption {name} is false"), sources.function(name))
        }
        SymbolicOutcome::InvariantViolated { name, trace } => {
            sources.error(format!("invariant {name} is violated"), sources.function(name))
                + &behavior("a shortest behavior to a state that violates it", trace)
        }
        SymbolicOutcome::ContractViolated { name, post, span, trace } => {
            let clause = if *post { "ensures" } else { "requires" };
            let mut out = sources.error(format!("{clause} clause failed in {name}"), *span);
            if !trace.is_empty() || report.trace_decode_error.is_some() {
                out += &behavior("a behavior reaching the failing call", trace);
            }
            out
        }
        SymbolicOutcome::PropertyViolated { name, trace } => {
            sources.error(format!("step property {name} is violated"), sources.function(name))
                + &behavior("a shortest behavior whose last step violates it", trace)
        }
        SymbolicOutcome::Unknown { depth, reason } => {
            format!("warning: solver returned unknown at depth {depth}: {reason}\n")
        }
        SymbolicOutcome::Error { message, span, trace } => {
            let mut out = sources.error(message.clone(), *span);
            if !trace.is_empty() || report.trace_decode_error.is_some() {
                out += &behavior("a shortest behavior to a state where this error occurs", trace);
            }
            out
        }
    };
    if let Some(smt) = &report.smt {
        let _ = writeln!(out, "--- smt-lib2 ---\n{smt}");
    }
    let elapsed = show::seconds(report.elapsed);
    if matches!(report.outcome, SymbolicOutcome::Ok) {
        let _ = writeln!(
            out,
            "{model}: ok, symbolic up to depth {} in {elapsed} 🖖",
            report.depth_checked
        );
    } else {
        let _ = writeln!(out, "{model}: symbolic, depth {} in {elapsed}", report.depth_checked);
    }
    let unchecked = symbolic_unchecked(program, report);
    if !unchecked.is_empty() && !matches!(report.outcome, SymbolicOutcome::Error { .. }) {
        let _ = writeln!(
            out,
            "warning: not checked by `spock check --symbolic`: {}",
            unchecked.join(", ")
        );
    }
    if let Some(q) = quote::for_symbolic(model, &report.outcome) {
        out += &q;
    }
    out
}

#[cfg(test)]
mod tests {
    use std::time::Duration;

    use spock_ir::{Model, Program};
    use spock_smt::{Cti, UnknownObligation};

    use super::*;

    fn empty_program() -> Program {
        let mut program = Program::default();
        program.model = Model { name: "m".into(), deadlock: false, ..Model::default() };
        program
    }

    #[test]
    fn failed_proof_still_reports_unknown_obligations() {
        let program = empty_program();
        let sources = Sources {
            spec: "t.spock",
            source: "",
            program: &program,
            files: &crate::Disk,
            color: false,
        };
        let report = ProveReport {
            obligations: 3,
            proved: 1,
            failed: 1,
            unknown: 1,
            unknowns: vec![UnknownObligation {
                kind: ObligationKind::StepInductive,
                label: "State::b preserves State::inv".into(),
                reason: "timeout".into(),
                smt: None,
            }],
            proved_total_maps: Vec::new(),
            elapsed: Duration::from_millis(10),
            outcome: ProveOutcome::Failed {
                failures: vec![Failure {
                    kind: ObligationKind::StepInductive,
                    label: "State::a preserves State::inv".into(),
                    action: None,
                    target: "State::inv".into(),
                    target_span: None,
                    cti: Cti { pre: None, post: None, decode_error: None },
                    smt: None,
                }],
            },
        };
        let rendered = prove(&sources, &report);
        assert!(rendered.contains("State::a doesn't preserve State::inv"), "{rendered}");
        assert!(
            rendered.contains(
                "warning: solver returned unknown for State::b preserves State::inv: timeout"
            ),
            "{rendered}"
        );
        assert!(rendered.contains("m: failed (1/3 proved, 1 failed, 1 unknown in"), "{rendered}");
    }

    #[test]
    fn symbolic_unknown_prints_warning_not_error() {
        let program = empty_program();
        let sources = Sources {
            spec: "t.spock",
            source: "",
            program: &program,
            files: &crate::Disk,
            color: false,
        };
        let report = SymbolicReport {
            depth_checked: 3,
            elapsed: Duration::from_millis(20),
            outcome: SymbolicOutcome::Unknown { depth: 3, reason: "timeout".into() },
            trace_decode_error: None,
            smt: None,
        };
        let rendered = symbolic(&sources, &report);
        assert!(
            rendered.contains("warning: solver returned unknown at depth 3: timeout"),
            "{rendered}"
        );
        assert!(!rendered.contains("error: solver returned unknown"), "{rendered}");
    }

    #[test]
    fn symbolic_empty_trace_explains_decode_omission() {
        let program = empty_program();
        let sources = Sources {
            spec: "t.spock",
            source: "",
            program: &program,
            files: &crate::Disk,
            color: false,
        };
        let report = SymbolicReport {
            depth_checked: 1,
            elapsed: Duration::from_millis(5),
            outcome: SymbolicOutcome::InvariantViolated {
                name: "State::big".into(),
                trace: Vec::new(),
            },
            trace_decode_error: None,
            smt: None,
        };
        let rendered = symbolic(&sources, &report);
        assert!(rendered.contains("counterexample trace could not be decoded"), "{rendered}");
        assert!(!rendered.contains("0 states"), "{rendered}");
    }

    #[test]
    fn partial_witnesses_keep_the_decoded_side_and_explain_the_omission() {
        let base = r#"
const LAST: Rational = Rational::new(1,4611686018427387904);
struct State { q: Rational }
impl State {
    action init() -> State { State { q: LAST } }
    action next(self) -> State { State { q: self.q / Rational::from_int(2) } }
    fn fits(self) -> Bool { self.q == LAST }
}
model m { init = State::init; next = State::next; invariants = [State::fits]; deadlock = false; }
"#;
        let large = "LAST / Rational::from_int(2)";
        let missing_pre = base
            .replace("q: LAST", &format!("q: {large}"))
            .replace("self.q == LAST", &format!("self.q == {large}"))
            .replace("q: self.q / Rational::from_int(2)", "q: LAST");
        for (source, prefix, side, missing) in
            [(base, 1, "pre", "post"), (&missing_pre, 0, "post", "pre")]
        {
            let program = spock_types::load("witness.spock", source, None).unwrap();
            let sources = Sources {
                spec: "witness.spock",
                source,
                program: &program,
                files: &crate::Disk,
                color: false,
            };
            let sym = spock_smt::check_symbolic_with_cache(
                &program,
                &spock_smt::SymbolicOptions {
                    depth: 1,
                    solver: spock_smt::Solver::Native,
                    ..Default::default()
                },
                true,
                None,
            );
            let sym_text = symbolic(&sources, &sym);
            let sym_json: serde_json::Value = serde_json::from_str(&crate::json::symbolic_report(
                "witness.spock",
                &program,
                &sym,
                None,
            ))
            .unwrap();
            assert_eq!(sym_json["outcome"]["kind"], "invariant", "{sym_text}");
            assert_eq!(sym_json["trace"].as_array().unwrap().len(), prefix);
            let reason = sym_json["trace_decode_error"].as_str().unwrap();
            assert!(reason.contains(&format!("state at depth {prefix}: field `q`")), "{reason}");
            assert!(reason.contains("1/9223372036854775808"), "{reason}");
            assert!(sym_text.contains(reason), "{sym_text}");
            assert!(!sym_text.contains("a shortest behavior"), "{sym_text}");
            assert_eq!(sym_text.contains("decoded prefix"), prefix > 0);

            let prov = spock_smt::prove(
                &program,
                &spock_smt::ProveOptions {
                    solver: spock_smt::Solver::Native,
                    no_cache: true,
                    workers: 1,
                    ..Default::default()
                },
            );
            let prov_text = prove(&sources, &prov);
            let prov_json: serde_json::Value = serde_json::from_str(&crate::json::prove_report(
                "witness.spock",
                &program,
                &prov,
                &[],
                None,
            ))
            .unwrap();
            let f = &prov_json["failures"][0];
            assert!(f.get(side).is_some() && f.get(missing).is_none(), "{prov_text}");
            let reason = f["decode_error"].as_str().unwrap();
            assert!(reason.contains(&format!("{missing}-state: field `q`")), "{reason}");
            assert!(reason.contains("1/9223372036854775808"), "{reason}");
            assert!(prov_text.contains(reason), "{prov_text}");
            assert!(!prov_text.contains("initial state"), "{prov_text}");
            assert!(prov_text.contains(&format!("{side}-state")), "{prov_text}");
        }
    }
}
