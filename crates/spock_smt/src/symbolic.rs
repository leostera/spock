//! Bounded symbolic model checking via SMT (RFD0009, Slice 2 — Apalache's niche).
//!
//! Unrolls `Init(s_0) /\ Next(s_0, s_1) /\ ... /\ Next(s_{k-1}, s_k)` incrementally in Z3
//! (or cvc5), checking types, invariants, initial properties, and step properties at every
//! depth `0..=depth` so any violation found is guaranteed to be a shortest counterexample.

use crate::source::Source;
use std::time::{Duration, Instant};

use serde::{Deserialize, Serialize};
use spock_ir::{Program, Span, TypeDefKind};

use crate::{
    decode::{DecodedState, decode_int, decode_state_with_card},
    encode::{Branch, Encoded, NamedPred, encode_for, smt_and, smt_or},
    evidence::{CtiReachability, ObligationKind},
    progress::{Silent, TriageEvent, TriageObserver, TriageVerdict},
    prove::replace_ident,
    solver::{CheckSat, Session, Solver},
};

type ArgBinding = (String, spock_ir::Ty, String);
type StepBranchArgs = Vec<Vec<ArgBinding>>;

/// Options for [`check_symbolic`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SymbolicOptions {
    pub solver: Solver,
    /// Maximum number of steps to unroll (depth 0 checks initial states only).
    pub depth: usize,
    /// Per-check-sat timeout.
    pub timeout: Duration,
    /// Record SMT-LIB2 transcript.
    pub dump_smt: bool,
}

impl Default for SymbolicOptions {
    fn default() -> Self {
        SymbolicOptions {
            solver: Solver::Z3,
            depth: 10,
            timeout: Duration::from_secs(30),
            dump_smt: false,
        }
    }
}

/// Outcome of [`check_symbolic`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum SymbolicOutcome {
    /// No safety violation exists within `depth` steps.
    Ok,
    /// An assumption does not hold.
    AssumptionViolated { name: String },
    /// An invariant or state type is violated at `trace.last()`.
    InvariantViolated { name: String, trace: Vec<DecodedState> },
    /// An initial property or step property is violated at `trace.last()`.
    PropertyViolated { name: String, trace: Vec<DecodedState> },
    /// Solver returned `unknown` or timed out at step `depth`.
    Unknown { depth: usize, reason: String },
    /// Encoding, evaluation, or solver error.
    Error {
        message: String,
        span: Option<Span>,
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        trace: Vec<DecodedState>,
    },
}

/// Report of [`check_symbolic`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SymbolicReport {
    /// Highest step depth completely checked without violation.
    pub depth_checked: usize,
    pub elapsed: Duration,
    pub outcome: SymbolicOutcome,
    pub smt: Option<String>,
}

/// Runs bounded symbolic model checking on `program` up to `options.depth` steps.
pub fn check_symbolic(program: &Program, options: &SymbolicOptions) -> SymbolicReport {
    crate::stack::on_big_stack(|| {
        let flat = spock_ir::sroa::flatten_opaque_fields(program);
        let active = flat.as_ref().map_or(program, |f| &f.program);
        let mut report = check_symbolic_here(active, options);
        if let Some(f) = &flat {
            match &mut report.outcome {
                SymbolicOutcome::InvariantViolated { name, trace } => {
                    *name = f.unflatten.remap_type_violation(name);
                    for s in trace {
                        s.fields = f.unflatten.unflatten_fields(&s.fields);
                    }
                }
                SymbolicOutcome::PropertyViolated { trace, .. }
                | SymbolicOutcome::Error { trace, .. } => {
                    for s in trace {
                        s.fields = f.unflatten.unflatten_fields(&s.fields);
                    }
                }
                SymbolicOutcome::Ok
                | SymbolicOutcome::AssumptionViolated { .. }
                | SymbolicOutcome::Unknown { .. } => {}
            }
        }
        report
    })
}

/// [`check_symbolic`], on this thread's stack.
fn check_symbolic_here(program: &Program, options: &SymbolicOptions) -> SymbolicReport {
    let started = Instant::now();
    let enc = match encode_for(program, options.solver) {
        Ok(e) => e,
        Err(err) => {
            return SymbolicReport {
                depth_checked: 0,
                elapsed: started.elapsed(),
                outcome: SymbolicOutcome::Error {
                    message: err.message,
                    span: err.span,
                    trace: Vec::new(),
                },
                smt: None,
            };
        }
    };
    let mut session = match Session::start(options.solver, options.timeout, options.dump_smt) {
        Ok(s) => s,
        Err(message) => {
            return SymbolicReport {
                depth_checked: 0,
                elapsed: started.elapsed(),
                outcome: SymbolicOutcome::Error { message, span: None, trace: Vec::new() },
                smt: None,
            };
        }
    };

    let finish =
        |depth_checked: usize, outcome: SymbolicOutcome, session: &Session| SymbolicReport {
            depth_checked,
            elapsed: started.elapsed(),
            outcome,
            smt: session.transcript().map(str::to_owned),
        };

    let mut base_script = Source::from(enc.preamble.clone());

    // Verify every bound constant evaluates cleanly and stays inside its declared type before
    // checking assumptions or steps (exit 150 on failure, matching `spock_engine`).
    if !enc.const_checks.is_empty() {
        match crate::prove::check_const_checks(&enc, options.solver, &mut session) {
            Ok(crate::prove::ConstCheckResult::AllOk) => {}
            Ok(crate::prove::ConstCheckResult::Failed { message, span }) => {
                return finish(
                    0,
                    SymbolicOutcome::Error { message, span: Some(span), trace: Vec::new() },
                    &session,
                );
            }
            Ok(crate::prove::ConstCheckResult::Unknown { reason, .. }) => {
                return finish(0, SymbolicOutcome::Unknown { depth: 0, reason }, &session);
            }
            Err(message) => {
                return finish(
                    0,
                    SymbolicOutcome::Error { message, span: None, trace: Vec::new() },
                    &session,
                );
            }
        }
    }

    // Handle model assumptions first:
    // - For abstract models (unbound types or constants), assumptions are hypotheses (RFD0009):
    //   assert them and reject only if contradictory (unsatisfiable).
    // - For concrete bound models, check validity by refuting `(not A)`.
    if enc.has_abstract_model() {
        for (name, smt) in &enc.assumptions {
            writeln!(base_script, "(assert {smt})");
            match run_query(&enc, options.solver, &mut session, &base_script, "", false) {
                Ok((CheckSat::Sat, _)) => {}
                Ok((CheckSat::Unsat, _)) => {
                    return finish(
                        0,
                        SymbolicOutcome::AssumptionViolated { name: name.clone() },
                        &session,
                    );
                }
                Ok((CheckSat::Unknown(reason), _)) => {
                    return finish(0, SymbolicOutcome::Unknown { depth: 0, reason }, &session);
                }
                Err(message) => {
                    return finish(
                        0,
                        SymbolicOutcome::Error { message, span: None, trace: Vec::new() },
                        &session,
                    );
                }
            }
        }
    } else {
        for (name, smt) in &enc.assumptions {
            match run_query(
                &enc,
                options.solver,
                &mut session,
                &base_script,
                &format!("(assert (not {smt}))\n"),
                false,
            ) {
                Ok((CheckSat::Unsat, _)) => {
                    writeln!(base_script, "(assert {smt})");
                }
                Ok((CheckSat::Sat, _)) => {
                    return finish(
                        0,
                        SymbolicOutcome::AssumptionViolated { name: name.clone() },
                        &session,
                    );
                }
                Ok((CheckSat::Unknown(reason), _)) => {
                    return finish(0, SymbolicOutcome::Unknown { depth: 0, reason }, &session);
                }
                Err(message) => {
                    return finish(
                        0,
                        SymbolicOutcome::Error { message, span: None, trace: Vec::new() },
                        &session,
                    );
                }
            }
        }
    }

    // If `init` has no branches, no state is reachable.
    if enc.init_branches.is_empty() {
        return finish(options.depth, SymbolicOutcome::Ok, &session);
    }

    let state_ty = enc.state_ty.index();

    // Unroll step 0 (`s_0` from `init`).
    let (init_step_skolems, init_choose_defs) =
        append_step(&enc, &mut base_script, &enc.init_branches, None, 0);
    let mut step_branch_args: Vec<StepBranchArgs> = vec![init_step_skolems];

    match check_branch_choose_defined(
        &enc,
        options.solver,
        &mut session,
        &base_script,
        &init_choose_defs,
        0,
        &step_branch_args,
    ) {
        Ok(None) => {}
        Ok(Some(outcome)) => return finish(0, outcome, &session),
        Err(message) => {
            return finish(
                0,
                SymbolicOutcome::Error { message, span: None, trace: Vec::new() },
                &session,
            );
        }
    }

    match check_branches_eval_checks(
        &enc,
        options.solver,
        &mut session,
        &base_script,
        &enc.init_branches,
        None,
        0,
        &step_branch_args,
    ) {
        Ok(None) => {}
        Ok(Some(outcome)) => return finish(0, outcome, &session),
        Err(message) => {
            return finish(
                0,
                SymbolicOutcome::Error { message, span: None, trace: Vec::new() },
                &session,
            );
        }
    }

    // Check depth 0 (State types, invariants, initial_props).
    match check_depth(
        &enc,
        options.solver,
        &mut session,
        &base_script,
        state_ty,
        0,
        &step_branch_args,
        true,
    ) {
        Ok(None) => {}
        Ok(Some(outcome)) => return finish(0, outcome, &session),
        Err(message) => {
            return finish(
                0,
                SymbolicOutcome::Error { message, span: None, trace: Vec::new() },
                &session,
            );
        }
    }

    // Check evaluation well-definedness of state constraints on `s_0`, then enforce them before
    // exploring successors (matches `spock_engine`).
    match check_constraints_eval_checks(
        &enc,
        options.solver,
        &mut session,
        &base_script,
        0,
        &step_branch_args,
    ) {
        Ok(None) => {}
        Ok(Some(outcome)) => return finish(0, outcome, &session),
        Err(message) => {
            return finish(
                0,
                SymbolicOutcome::Error { message, span: None, trace: Vec::new() },
                &session,
            );
        }
    }
    append_state_constraints(&enc, &mut base_script, 0);

    // Verify `next` branch partial operations on `s_0` (matches `spock check` expanding `s_0`).
    match check_branches_eval_checks(
        &enc,
        options.solver,
        &mut session,
        &base_script,
        &enc.next_branches,
        Some("s_0"),
        0,
        &step_branch_args,
    ) {
        Ok(None) => {}
        Ok(Some(outcome)) => return finish(0, outcome, &session),
        Err(message) => {
            return finish(
                0,
                SymbolicOutcome::Error { message, span: None, trace: Vec::new() },
                &session,
            );
        }
    }

    // Unroll steps 1..=depth.
    for d in 1..=options.depth {
        if enc.next_branches.is_empty() {
            return finish(options.depth, SymbolicOutcome::Ok, &session);
        }
        let prev = format!("s_{}", d - 1);
        let (args, step_choose_defs) =
            append_step(&enc, &mut base_script, &enc.next_branches, Some(&prev), d);
        step_branch_args.push(args);

        match check_branch_choose_defined(
            &enc,
            options.solver,
            &mut session,
            &base_script,
            &step_choose_defs,
            d,
            &step_branch_args,
        ) {
            Ok(None) => {}
            Ok(Some(outcome)) => return finish(d, outcome, &session),
            Err(message) => {
                return finish(
                    d - 1,
                    SymbolicOutcome::Error { message, span: None, trace: Vec::new() },
                    &session,
                );
            }
        }

        match check_depth(
            &enc,
            options.solver,
            &mut session,
            &base_script,
            state_ty,
            d,
            &step_branch_args,
            false,
        ) {
            Ok(None) => {}
            Ok(Some(outcome)) => return finish(d, outcome, &session),
            Err(message) => {
                return finish(
                    d - 1,
                    SymbolicOutcome::Error { message, span: None, trace: Vec::new() },
                    &session,
                );
            }
        }

        // Check evaluation well-definedness of state & step constraints on `(s_{d-1}, s_d)`, then
        // enforce them before exploring depth `d + 1`.
        match check_constraints_eval_checks(
            &enc,
            options.solver,
            &mut session,
            &base_script,
            d,
            &step_branch_args,
        ) {
            Ok(None) => {}
            Ok(Some(outcome)) => return finish(d, outcome, &session),
            Err(message) => {
                return finish(
                    d,
                    SymbolicOutcome::Error { message, span: None, trace: Vec::new() },
                    &session,
                );
            }
        }
        append_state_constraints(&enc, &mut base_script, d);
        append_step_constraints(&enc, &mut base_script, d);

        let cur = format!("s_{d}");
        match check_branches_eval_checks(
            &enc,
            options.solver,
            &mut session,
            &base_script,
            &enc.next_branches,
            Some(&cur),
            d,
            &step_branch_args,
        ) {
            Ok(None) => {}
            Ok(Some(outcome)) => return finish(d, outcome, &session),
            Err(message) => {
                return finish(
                    d,
                    SymbolicOutcome::Error { message, span: None, trace: Vec::new() },
                    &session,
                );
            }
        }
    }

    finish(options.depth, SymbolicOutcome::Ok, &session)
}

const MAX_ABSTRACT_CROSSCHECK_CARD: usize = 8;
const UNBOUNDED_SMALL_CHECK_CARD: usize = 4;

fn run_query(
    enc: &Encoded<'_>,
    _solver: Solver,
    session: &mut Session,
    base_script: &str,
    extra: &str,
    minimize_sat: bool,
) -> Result<(CheckSat, Option<usize>), String> {
    session.reset()?;
    session.send(base_script)?;
    session.send(extra)?;
    let sat = session.check_sat()?;
    if sat == CheckSat::Sat && minimize_sat && !enc.abstract_sorts.is_empty() {
        // P2-H: decode abstract counterexamples from the smallest finite cardinality `1..=8`
        // that satisfies the query, so every universal set/map has an explicit, exact universe.
        for card in 1..=MAX_ABSTRACT_CROSSCHECK_CARD {
            let inst_base = enc.instantiate_abstract(base_script, card);
            session.reset()?;
            session.send(&inst_base)?;
            session.send(extra)?;
            if session.check_sat()? == CheckSat::Sat {
                return Ok((CheckSat::Sat, Some(card)));
            }
        }
        // Fallback: restore the original un-instantiated `Sat` model if the bug needs > 8 atoms.
        session.reset()?;
        session.send(base_script)?;
        session.send(extra)?;
        let _ = session.check_sat()?;
        return Ok((CheckSat::Sat, None));
    }
    if sat == CheckSat::Unsat && !enc.abstract_sorts.is_empty() {
        // Defense-in-depth against Z3 wrong-`unsat` bugs on `declare-sort` + arrays: check
        // finite cardinalities up to the sound Herbrand bound `B` (capped at 8). When `B` is
        // unbounded or exceeds 8 and no small model is `Sat`, degrade to `Unknown`.
        let bound = enc.abstract_crosscheck_bound(&format!("{base_script}\n{extra}"));
        let limit = match bound {
            Some(b) => b.min(MAX_ABSTRACT_CROSSCHECK_CARD),
            None => UNBOUNDED_SMALL_CHECK_CARD,
        };
        let mut saw_unknown: Option<String> = None;
        for card in 1..=limit {
            let inst_base = enc.instantiate_abstract(base_script, card);
            session.reset()?;
            session.send(&inst_base)?;
            session.send(extra)?;
            match session.check_sat()? {
                CheckSat::Sat => return Ok((CheckSat::Sat, Some(card))),
                CheckSat::Unsat => {}
                CheckSat::Unknown(r) => {
                    if saw_unknown.is_none() {
                        saw_unknown = Some(format!("abstract cross-check (size {card}): {r}"));
                    }
                }
            }
        }
        if let Some(reason) = saw_unknown {
            return Ok((CheckSat::Unknown(reason), None));
        }
        match bound {
            Some(b) if b > MAX_ABSTRACT_CROSSCHECK_CARD => {
                return Ok((
                    CheckSat::Unknown(format!(
                        "Z3 unsat on abstract sort exceeds finite cross-check bound ({b} > {MAX_ABSTRACT_CROSSCHECK_CARD})"
                    )),
                    None,
                ));
            }
            None => {
                return Ok((
                    CheckSat::Unknown(
                        "Z3 unsat on abstract sort has no finite cross-check bound".to_owned(),
                    ),
                    None,
                ));
            }
            Some(_) => {}
        }
    }
    Ok((sat, None))
}

fn append_state_constraints(enc: &Encoded<'_>, script: &mut Source, d: usize) {
    if enc.constraints.is_empty() {
        return;
    }
    let s_d = format!("s_{d}");
    for (ci, c) in enc.constraints.iter().enumerate() {
        let mut smt = replace_ident(&c.smt, "s_cur", &s_d);
        for sk in &c.skolems {
            let sk_d = format!("{}_c{d}_{ci}", sk.name);
            sk.declare_as(&sk_d, script);
            smt = replace_ident(&smt, &sk.name, &sk_d);
        }
        for ax in &c.axioms {
            let mut a = replace_ident(ax, "s_cur", &s_d);
            for sk in &c.skolems {
                a = replace_ident(&a, &sk.name, &format!("{}_c{d}_{ci}", sk.name));
            }
            writeln!(script, "(assert {a})");
        }
        writeln!(script, "(assert {smt})");
    }
}

fn check_constraints_eval_checks(
    enc: &Encoded<'_>,
    solver: Solver,
    session: &mut Session,
    base_script: &str,
    d: usize,
    step_branch_args: &[StepBranchArgs],
) -> Result<Option<SymbolicOutcome>, String> {
    let s_d = format!("s_{d}");
    for (ci, c) in enc.constraints.iter().enumerate() {
        if c.eval_checks.is_empty() && c.choose_defined.is_empty() {
            continue;
        }
        let mut prefix = Source::default();
        for sk in &c.skolems {
            let sk_d = format!("{}_ce{d}_{ci}", sk.name);
            sk.declare_as(&sk_d, &mut prefix);
        }
        for ax in &c.axioms {
            let mut a = replace_ident(ax, "s_cur", &s_d);
            for sk in &c.skolems {
                a = replace_ident(&a, &sk.name, &format!("{}_ce{d}_{ci}", sk.name));
            }
            writeln!(prefix, "(assert {a})");
        }
        let pred_span = enc.program.fns.iter().find(|f| f.name == c.name).map(|f| f.span);
        if !c.choose_defined.is_empty() {
            let defs: Vec<String> = c
                .choose_defined
                .iter()
                .map(|cd| {
                    let mut r = replace_ident(cd, "s_cur", &s_d);
                    for sk in &c.skolems {
                        r = replace_ident(&r, &sk.name, &format!("{}_ce{d}_{ci}", sk.name));
                    }
                    r
                })
                .collect();
            let def_cmd = format!("{prefix}(assert (not {}))\n", smt_and(&defs));
            match run_query(enc, solver, session, base_script, &def_cmd, true)? {
                (CheckSat::Unsat, _) => {}
                (CheckSat::Sat, card) => {
                    let trace =
                        decode_trace(enc, session, d, step_branch_args, card).unwrap_or_default();
                    return Ok(Some(SymbolicOutcome::Error {
                        message: format!(
                            "in constraint {}: choose found no element for which its condition holds",
                            c.name
                        ),
                        span: pred_span,
                        trace,
                    }));
                }
                (CheckSat::Unknown(reason), _) => {
                    return Ok(Some(SymbolicOutcome::Unknown { depth: d, reason }));
                }
            }
        }
        for ev in &c.eval_checks {
            if let Some(simple) = &ev.simple_smt {
                let mut sr = replace_ident(simple, "s_cur", &s_d);
                for sk in &c.skolems {
                    sr = replace_ident(&sr, &sk.name, &format!("{}_ce{d}_{ci}", sk.name));
                }
                let fast_cmd = format!("{prefix}(assert (not {sr}))\n");
                if let Ok((CheckSat::Unsat, _)) =
                    run_query(enc, solver, session, base_script, &fast_cmd, false)
                {
                    continue;
                }
            }
            let mut r = replace_ident(&ev.smt, "s_cur", &s_d);
            for sk in &c.skolems {
                r = replace_ident(&r, &sk.name, &format!("{}_ce{d}_{ci}", sk.name));
            }
            let ev_cmd = format!("{prefix}(assert (not {r}))\n");
            match run_query(enc, solver, session, base_script, &ev_cmd, !ev.uncertain_order)? {
                (CheckSat::Unsat, _) => {}
                (CheckSat::Sat, card) => {
                    if ev.uncertain_order {
                        return Ok(Some(SymbolicOutcome::Unknown {
                            depth: d,
                            reason: format!("evaluation order: {}", ev.reason),
                        }));
                    }
                    let trace =
                        decode_trace(enc, session, d, step_branch_args, card).unwrap_or_default();
                    return Ok(Some(SymbolicOutcome::Error {
                        message: format!("in constraint {}: {}", c.name, ev.reason),
                        span: ev.span.or(pred_span),
                        trace,
                    }));
                }
                (CheckSat::Unknown(r), _) => {
                    return Ok(Some(SymbolicOutcome::Unknown { depth: d, reason: r }));
                }
            }
        }
    }
    if d >= 1 {
        let s_prev = format!("s_{}", d - 1);
        for (ci, sc) in enc.step_constraints.iter().enumerate() {
            if sc.eval_checks.is_empty() && sc.choose_defined.is_empty() {
                continue;
            }
            let mut prefix = Source::default();
            for sk in &sc.skolems {
                let sk_d = format!("{}_sce{d}_{ci}", sk.name);
                sk.declare_as(&sk_d, &mut prefix);
            }
            for ax in &sc.axioms {
                let mut a = replace_ident(ax, "s_cur", &s_prev);
                a = replace_ident(&a, "s_next", &s_d);
                for sk in &sc.skolems {
                    a = replace_ident(&a, &sk.name, &format!("{}_sce{d}_{ci}", sk.name));
                }
                writeln!(prefix, "(assert {a})");
            }
            let pred_span = enc.program.fns.iter().find(|f| f.name == sc.name).map(|f| f.span);
            if !sc.choose_defined.is_empty() {
                let defs: Vec<String> = sc
                    .choose_defined
                    .iter()
                    .map(|cd| {
                        let mut r = replace_ident(cd, "s_cur", &s_prev);
                        r = replace_ident(&r, "s_next", &s_d);
                        for sk in &sc.skolems {
                            r = replace_ident(&r, &sk.name, &format!("{}_sce{d}_{ci}", sk.name));
                        }
                        r
                    })
                    .collect();
                let def_cmd = format!("{prefix}(assert (not {}))\n", smt_and(&defs));
                match run_query(enc, solver, session, base_script, &def_cmd, true)? {
                    (CheckSat::Unsat, _) => {}
                    (CheckSat::Sat, card) => {
                        let trace = decode_trace(enc, session, d, step_branch_args, card)
                            .unwrap_or_default();
                        return Ok(Some(SymbolicOutcome::Error {
                            message: format!(
                                "in step constraint {}: choose found no element for which its condition holds",
                                sc.name
                            ),
                            span: pred_span,
                            trace,
                        }));
                    }
                    (CheckSat::Unknown(reason), _) => {
                        return Ok(Some(SymbolicOutcome::Unknown { depth: d, reason }));
                    }
                }
            }
            for ev in &sc.eval_checks {
                if let Some(simple) = &ev.simple_smt {
                    let mut sr = replace_ident(simple, "s_cur", &s_prev);
                    sr = replace_ident(&sr, "s_next", &s_d);
                    for sk in &sc.skolems {
                        sr = replace_ident(&sr, &sk.name, &format!("{}_sce{d}_{ci}", sk.name));
                    }
                    let fast_cmd = format!("{prefix}(assert (not {sr}))\n");
                    if let Ok((CheckSat::Unsat, _)) =
                        run_query(enc, solver, session, base_script, &fast_cmd, false)
                    {
                        continue;
                    }
                }
                let mut r = replace_ident(&ev.smt, "s_cur", &s_prev);
                r = replace_ident(&r, "s_next", &s_d);
                for sk in &sc.skolems {
                    r = replace_ident(&r, &sk.name, &format!("{}_sce{d}_{ci}", sk.name));
                }
                let ev_cmd = format!("{prefix}(assert (not {r}))\n");
                match run_query(enc, solver, session, base_script, &ev_cmd, !ev.uncertain_order)? {
                    (CheckSat::Unsat, _) => {}
                    (CheckSat::Sat, card) => {
                        if ev.uncertain_order {
                            return Ok(Some(SymbolicOutcome::Unknown {
                                depth: d,
                                reason: format!("evaluation order: {}", ev.reason),
                            }));
                        }
                        let trace = decode_trace(enc, session, d, step_branch_args, card)
                            .unwrap_or_default();
                        return Ok(Some(SymbolicOutcome::Error {
                            message: format!("in step constraint {}: {}", sc.name, ev.reason),
                            span: ev.span.or(pred_span),
                            trace,
                        }));
                    }
                    (CheckSat::Unknown(r), _) => {
                        return Ok(Some(SymbolicOutcome::Unknown { depth: d, reason: r }));
                    }
                }
            }
        }
    }
    Ok(None)
}

fn append_step_constraints(enc: &Encoded<'_>, script: &mut Source, d: usize) {
    if enc.step_constraints.is_empty() {
        return;
    }
    let s_prev = format!("s_{}", d - 1);
    let s_d = format!("s_{d}");
    for (ci, sc) in enc.step_constraints.iter().enumerate() {
        let mut smt = replace_ident(&sc.smt, "s_cur", &s_prev);
        smt = replace_ident(&smt, "s_next", &s_d);
        for sk in &sc.skolems {
            let sk_d = format!("{}_sc{d}_{ci}", sk.name);
            sk.declare_as(&sk_d, script);
            smt = replace_ident(&smt, &sk.name, &sk_d);
        }
        for ax in &sc.axioms {
            let mut a = replace_ident(ax, "s_cur", &s_prev);
            a = replace_ident(&a, "s_next", &s_d);
            for sk in &sc.skolems {
                a = replace_ident(&a, &sk.name, &format!("{}_sc{d}_{ci}", sk.name));
            }
            writeln!(script, "(assert {a})");
        }
        writeln!(script, "(assert {smt})");
    }
}

/// Declares `s_{d}` and `act_{d}` and asserts that `(s_{d-1} -> s_{d})` is one of `branches`.
/// Returns, per branch, the renamed argument `(name, ty, smt_expr)` for decoding, plus any
/// `choose` witness-existence obligations guarded by `(= act_{d} bi)`.
fn append_step(
    enc: &Encoded<'_>,
    script: &mut Source,
    branches: &[Branch],
    prev_state: Option<&str>,
    d: usize,
) -> (StepBranchArgs, Vec<String>) {
    writeln!(script, "(declare-const s_{d} {})", enc.state_sort);
    writeln!(script, "(declare-const act_{d} Int)");
    let mut disj = Vec::with_capacity(branches.len());
    let mut per_branch_args = Vec::with_capacity(branches.len());
    let mut choose_defs = Vec::new();

    for (bi, b) in branches.iter().enumerate() {
        let tag = format!("d{d}_b{bi}");
        let rename_all = |mut s: String| -> String {
            if let Some(prev) = prev_state {
                s = replace_ident(&s, "s_cur", prev);
            }
            for sk in &b.skolems {
                s = replace_ident(&s, &sk.name, &format!("{}_{tag}", sk.name));
            }
            s
        };
        for sk in &b.skolems {
            sk.declare_as(&format!("{}_{tag}", sk.name), script);
        }
        let mut parts = vec![format!("(= act_{d} {bi})")];
        for ax in &b.axioms {
            parts.push(rename_all(ax.clone()));
        }
        let guard = rename_all(b.guard.clone());
        if guard != "true" {
            parts.push(guard);
        }
        let next = rename_all(b.next.clone());
        let renamed_fields: Option<Vec<String>> =
            b.next_fields.as_ref().map(|fs| fs.iter().map(|f| rename_all(f.clone())).collect());
        parts.push(enc.branch_state_eq(&format!("s_{d}"), &next, renamed_fields.as_deref()));
        disj.push(smt_and(&parts));

        if !b.choose_defined.is_empty() {
            let renamed_defs: Vec<String> =
                b.choose_defined.iter().map(|c| rename_all(c.clone())).collect();
            choose_defs.push(format!("(=> (= act_{d} {bi}) {})", smt_and(&renamed_defs)));
        }

        let renamed_args =
            b.args.iter().map(|(n, ty, expr)| (n.clone(), *ty, rename_all(expr.clone()))).collect();
        per_branch_args.push(renamed_args);
    }

    writeln!(script, "(assert {})", smt_or(&disj));
    (per_branch_args, choose_defs)
}

fn check_branch_choose_defined(
    enc: &Encoded<'_>,
    solver: Solver,
    session: &mut Session,
    base_script: &str,
    choose_defs: &[String],
    d: usize,
    step_branch_args: &[StepBranchArgs],
) -> Result<Option<SymbolicOutcome>, String> {
    if choose_defs.is_empty() {
        return Ok(None);
    }
    let extra = format!("(assert (not {}))\n", smt_and(choose_defs));
    match run_query(enc, solver, session, base_script, &extra, true)? {
        (CheckSat::Unsat, _) => Ok(None),
        (CheckSat::Sat, card) => {
            let trace = if d > 0 {
                decode_trace(enc, session, d - 1, step_branch_args, card).unwrap_or_default()
            } else {
                Vec::new()
            };
            Ok(Some(SymbolicOutcome::Error {
                message: "choose found no element for which its condition holds".to_owned(),
                span: None,
                trace,
            }))
        }
        (CheckSat::Unknown(reason), _) => Ok(Some(SymbolicOutcome::Unknown { depth: d, reason })),
    }
}

#[allow(clippy::too_many_arguments)]
fn check_branches_eval_checks(
    enc: &Encoded<'_>,
    solver: Solver,
    session: &mut Session,
    base_script: &str,
    branches: &[Branch],
    state_var: Option<&str>,
    d: usize,
    step_branch_args: &[StepBranchArgs],
) -> Result<Option<SymbolicOutcome>, String> {
    for (bi, b) in branches.iter().enumerate() {
        if b.eval_checks.is_empty() {
            continue;
        }
        let mut prefix = Source::default();
        let mut renames: Vec<(String, String)> = Vec::with_capacity(b.skolems.len());
        for sk in &b.skolems {
            let new_name = format!("{}_ev{d}_{bi}", sk.name);
            sk.declare_as(&new_name, &mut prefix);
            renames.push((sk.name.clone(), new_name));
        }
        let rename_all = |mut s: String| -> String {
            if let Some(sv) = state_var {
                s = replace_ident(&s, "s_cur", sv);
            }
            for (old, new) in &renames {
                s = replace_ident(&s, old, new);
            }
            s
        };
        for ax in &b.axioms {
            writeln!(prefix, "(assert {})", rename_all(ax.clone()));
        }
        for ev in &b.eval_checks {
            if let Some(simple) = &ev.simple_smt {
                let fast_cmd = format!("{prefix}(assert (not {}))\n", rename_all(simple.clone()));
                if let Ok((CheckSat::Unsat, _)) =
                    run_query(enc, solver, session, base_script, &fast_cmd, false)
                {
                    continue;
                }
            }
            let cmd = format!("{prefix}(assert (not {}))\n", rename_all(ev.smt.clone()));
            let need_model = !ev.uncertain_order && state_var.is_some();
            match run_query(enc, solver, session, base_script, &cmd, need_model)? {
                (CheckSat::Unsat, _) => {}
                (CheckSat::Sat, card) => {
                    if ev.uncertain_order {
                        return Ok(Some(SymbolicOutcome::Unknown {
                            depth: d,
                            reason: format!("evaluation order: {}", ev.reason),
                        }));
                    }
                    let act = &enc.program.actions[b.action.index()];
                    let trace = if state_var.is_some() {
                        decode_trace(enc, session, d, step_branch_args, card).unwrap_or_default()
                    } else {
                        Vec::new()
                    };
                    return Ok(Some(SymbolicOutcome::Error {
                        message: format!("in action {}: {}", act.name, ev.reason),
                        span: ev.span.or(Some(act.span)),
                        trace,
                    }));
                }
                (CheckSat::Unknown(r), _) => {
                    return Ok(Some(SymbolicOutcome::Unknown { depth: d, reason: r }));
                }
            }
        }
    }
    Ok(None)
}

#[allow(clippy::too_many_arguments)]
fn check_depth(
    enc: &Encoded<'_>,
    solver: Solver,
    session: &mut Session,
    base_script: &str,
    state_ty: usize,
    d: usize,
    step_branch_args: &[StepBranchArgs],
    is_init: bool,
) -> Result<Option<SymbolicOutcome>, String> {
    let s_d = format!("s_{d}");

    // 1. Check state range types (`TypeOK`) first (RFD0001 order).
    if enc.state_typeok {
        match run_query(
            enc,
            solver,
            session,
            base_script,
            &format!("(assert (not (typeok_{state_ty} {s_d})))\n"),
            true,
        )? {
            (CheckSat::Unsat, _) => {}
            (CheckSat::Sat, card) => {
                let trace =
                    decode_trace(enc, session, d, step_branch_args, card).unwrap_or_default();
                return Ok(Some(SymbolicOutcome::InvariantViolated {
                    name: "State types".to_owned(),
                    trace,
                }));
            }
            (CheckSat::Unknown(reason), _) => {
                return Ok(Some(SymbolicOutcome::Unknown { depth: d, reason }));
            }
        }
    }

    // 2. Check invariants (and `inductive` predicates not already listed) in declaration order.
    for inv in enc.invariants.iter().chain(&enc.inductive_invariants) {
        if let Some(outcome) =
            check_state_pred(enc, solver, session, base_script, inv, d, step_branch_args, false)?
        {
            return Ok(Some(outcome));
        }
    }

    // 3. On depth 0, check initial properties.
    if is_init {
        for prop in &enc.initial_props {
            if let Some(outcome) = check_state_pred(
                enc,
                solver,
                session,
                base_script,
                prop,
                d,
                step_branch_args,
                true,
            )? {
                return Ok(Some(outcome));
            }
        }
    }

    // 4. On depth >= 1, check step properties (skipping stutters `s_{d-1} == s_d`).
    if d >= 1 {
        let s_prev = format!("s_{}", d - 1);
        for sp in &enc.step_properties {
            let mut cmd = Source::default();
            let mut smt = replace_ident(&sp.smt, "s_cur", &s_prev);
            smt = replace_ident(&smt, "s_next", &s_d);
            for sk in &sp.skolems {
                let sk_d = format!("{}_sp{d}", sk.name);
                sk.declare_as(&sk_d, &mut cmd);
                smt = replace_ident(&smt, &sk.name, &sk_d);
            }
            for ax in &sp.axioms {
                let mut a = replace_ident(ax, "s_cur", &s_prev);
                a = replace_ident(&a, "s_next", &s_d);
                for sk in &sp.skolems {
                    a = replace_ident(&a, &sk.name, &format!("{}_sp{d}", sk.name));
                }
                writeln!(cmd, "(assert {a})");
            }
            writeln!(cmd, "(assert (not (= {s_prev} {s_d})))");
            if !sp.choose_defined.is_empty() {
                let mut ch_terms = Vec::with_capacity(sp.choose_defined.len());
                for ch in &sp.choose_defined {
                    let mut c = replace_ident(ch, "s_cur", &s_prev);
                    c = replace_ident(&c, "s_next", &s_d);
                    for sk in &sp.skolems {
                        c = replace_ident(&c, &sk.name, &format!("{}_sp{d}", sk.name));
                    }
                    ch_terms.push(c);
                }
                let ch_cmd = format!("{cmd}(assert (not {}))\n", crate::encode::smt_and(&ch_terms));
                match run_query(enc, solver, session, base_script, &ch_cmd, true)? {
                    (CheckSat::Unsat, _) => {}
                    (CheckSat::Sat, card) => {
                        let span =
                            enc.program.fns.iter().find(|f| f.name == sp.name).map(|f| f.span);
                        let trace = decode_trace(enc, session, d, step_branch_args, card)
                            .unwrap_or_default();
                        return Ok(Some(SymbolicOutcome::Error {
                            message: format!(
                                "in step property {}: choose found no element for which its condition holds",
                                sp.name
                            ),
                            span,
                            trace,
                        }));
                    }
                    (CheckSat::Unknown(r), _) => {
                        return Ok(Some(SymbolicOutcome::Unknown { depth: d, reason: r }));
                    }
                }
            }
            for ev in &sp.eval_checks {
                if let Some(simple) = &ev.simple_smt {
                    let mut sc = replace_ident(simple, "s_cur", &s_prev);
                    sc = replace_ident(&sc, "s_next", &s_d);
                    for sk in &sp.skolems {
                        sc = replace_ident(&sc, &sk.name, &format!("{}_sp{d}", sk.name));
                    }
                    let fast_cmd = format!("{cmd}(assert (not {sc}))\n");
                    if let Ok((CheckSat::Unsat, _)) =
                        run_query(enc, solver, session, base_script, &fast_cmd, false)
                    {
                        continue;
                    }
                }
                let mut c = replace_ident(&ev.smt, "s_cur", &s_prev);
                c = replace_ident(&c, "s_next", &s_d);
                for sk in &sp.skolems {
                    c = replace_ident(&c, &sk.name, &format!("{}_sp{d}", sk.name));
                }
                let ev_cmd = format!("{cmd}(assert (not {c}))\n");
                match run_query(enc, solver, session, base_script, &ev_cmd, !ev.uncertain_order)? {
                    (CheckSat::Unsat, _) => {}
                    (CheckSat::Sat, card) => {
                        if ev.uncertain_order {
                            return Ok(Some(SymbolicOutcome::Unknown {
                                depth: d,
                                reason: format!("evaluation order: {}", ev.reason),
                            }));
                        }
                        let span = ev.span.or_else(|| {
                            enc.program.fns.iter().find(|f| f.name == sp.name).map(|f| f.span)
                        });
                        let trace = decode_trace(enc, session, d, step_branch_args, card)
                            .unwrap_or_default();
                        return Ok(Some(SymbolicOutcome::Error {
                            message: format!("in step property {}: {}", sp.name, ev.reason),
                            span,
                            trace,
                        }));
                    }
                    (CheckSat::Unknown(r), _) => {
                        return Ok(Some(SymbolicOutcome::Unknown { depth: d, reason: r }));
                    }
                }
            }
            writeln!(cmd, "(assert (not {smt}))");
            match run_query(enc, solver, session, base_script, &cmd, true)? {
                (CheckSat::Unsat, _) => {}
                (CheckSat::Sat, card) => {
                    let trace =
                        decode_trace(enc, session, d, step_branch_args, card).unwrap_or_default();
                    return Ok(Some(SymbolicOutcome::PropertyViolated {
                        name: sp.name.clone(),
                        trace,
                    }));
                }
                (CheckSat::Unknown(reason), _) => {
                    return Ok(Some(SymbolicOutcome::Unknown { depth: d, reason }));
                }
            }
        }
    }

    Ok(None)
}

#[allow(clippy::too_many_arguments)]
fn check_state_pred(
    enc: &Encoded<'_>,
    solver: Solver,
    session: &mut Session,
    base_script: &str,
    pred: &NamedPred,
    d: usize,
    step_branch_args: &[StepBranchArgs],
    as_property: bool,
) -> Result<Option<SymbolicOutcome>, String> {
    let s_d = format!("s_{d}");
    let mut prefix = Source::default();
    let mut smt = replace_ident(&pred.smt, "s_cur", &s_d);
    for sk in &pred.skolems {
        let sk_d = format!("{}_p{d}", sk.name);
        sk.declare_as(&sk_d, &mut prefix);
        smt = replace_ident(&smt, &sk.name, &sk_d);
    }
    for ax in &pred.axioms {
        let mut a = replace_ident(ax, "s_cur", &s_d);
        for sk in &pred.skolems {
            a = replace_ident(&a, &sk.name, &format!("{}_p{d}", sk.name));
        }
        writeln!(prefix, "(assert {a})");
    }
    let pred_kind = if as_property { "property" } else { "invariant" };
    let pred_span = enc.program.fns.iter().find(|f| f.name == pred.name).map(|f| f.span);
    if !pred.choose_defined.is_empty() {
        let defs: Vec<String> = pred
            .choose_defined
            .iter()
            .map(|c| {
                let mut r = replace_ident(c, "s_cur", &s_d);
                for sk in &pred.skolems {
                    r = replace_ident(&r, &sk.name, &format!("{}_p{d}", sk.name));
                }
                r
            })
            .collect();
        let def_cmd = format!("{prefix}(assert (not {}))\n", smt_and(&defs));
        match run_query(enc, solver, session, base_script, &def_cmd, true)? {
            (CheckSat::Unsat, _) => {}
            (CheckSat::Sat, card) => {
                let trace =
                    decode_trace(enc, session, d, step_branch_args, card).unwrap_or_default();
                return Ok(Some(SymbolicOutcome::Error {
                    message: format!(
                        "in {pred_kind} {}: choose found no element for which its condition holds",
                        pred.name
                    ),
                    span: pred_span,
                    trace,
                }));
            }
            (CheckSat::Unknown(reason), _) => {
                return Ok(Some(SymbolicOutcome::Unknown { depth: d, reason }));
            }
        }
    }
    for ev in &pred.eval_checks {
        if let Some(simple) = &ev.simple_smt {
            let mut sr = replace_ident(simple, "s_cur", &s_d);
            for sk in &pred.skolems {
                sr = replace_ident(&sr, &sk.name, &format!("{}_p{d}", sk.name));
            }
            let fast_cmd = format!("{prefix}(assert (not {sr}))\n");
            if let Ok((CheckSat::Unsat, _)) =
                run_query(enc, solver, session, base_script, &fast_cmd, false)
            {
                continue;
            }
        }
        let mut r = replace_ident(&ev.smt, "s_cur", &s_d);
        for sk in &pred.skolems {
            r = replace_ident(&r, &sk.name, &format!("{}_p{d}", sk.name));
        }
        let ev_cmd = format!("{prefix}(assert (not {r}))\n");
        match run_query(enc, solver, session, base_script, &ev_cmd, !ev.uncertain_order)? {
            (CheckSat::Unsat, _) => {}
            (CheckSat::Sat, card) => {
                if ev.uncertain_order {
                    return Ok(Some(SymbolicOutcome::Unknown {
                        depth: d,
                        reason: format!("evaluation order: {}", ev.reason),
                    }));
                }
                let trace =
                    decode_trace(enc, session, d, step_branch_args, card).unwrap_or_default();
                return Ok(Some(SymbolicOutcome::Error {
                    message: format!("in {pred_kind} {}: {}", pred.name, ev.reason),
                    span: ev.span.or(pred_span),
                    trace,
                }));
            }
            (CheckSat::Unknown(r), _) => {
                return Ok(Some(SymbolicOutcome::Unknown { depth: d, reason: r }));
            }
        }
    }
    let cmd = format!("{prefix}(assert (not {smt}))\n");
    match run_query(enc, solver, session, base_script, &cmd, true)? {
        (CheckSat::Unsat, _) => Ok(None),
        (CheckSat::Sat, card) => {
            let trace = decode_trace(enc, session, d, step_branch_args, card).unwrap_or_default();
            let outcome = if as_property {
                SymbolicOutcome::PropertyViolated { name: pred.name.clone(), trace }
            } else {
                SymbolicOutcome::InvariantViolated { name: pred.name.clone(), trace }
            };
            Ok(Some(outcome))
        }
        (CheckSat::Unknown(reason), _) => Ok(Some(SymbolicOutcome::Unknown { depth: d, reason })),
    }
}

fn decode_trace(
    enc: &Encoded<'_>,
    session: &mut Session,
    d: usize,
    step_branch_args: &[StepBranchArgs],
    abstract_card: Option<usize>,
) -> Result<Vec<DecodedState>, String> {
    let mut trace = Vec::with_capacity(d + 1);
    for (step, branch_args) in step_branch_args.iter().enumerate().take(d + 1) {
        let s_var = format!("s_{step}");
        if step == 0 {
            trace.push(decode_state_with_card(enc, session, &s_var, None, &[], abstract_card)?);
        } else {
            let bi = decode_int(session, &format!("act_{step}"))? as usize;
            let action = enc.next_branches.get(bi).map(|b| b.action);
            let args = branch_args.get(bi).map(Vec::as_slice).unwrap_or(&[]);
            trace.push(decode_state_with_card(enc, session, &s_var, action, args, abstract_card)?);
        }
    }
    Ok(trace)
}

/// Options for [`triage_cti_reachability`] and [`triage_failure_ctis`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TriageOptions {
    pub solver: Solver,
    /// Maximum number of steps from `init` to search for a CTI's pre-state.
    pub max_depth: usize,
    /// Per-depth solver timeout.
    pub timeout: Duration,
}

impl Default for TriageOptions {
    fn default() -> Self {
        TriageOptions { solver: Solver::Z3, max_depth: 6, timeout: Duration::from_secs(2) }
    }
}

/// Checks whether a CTI pre-state `pre` is reachable from `init` within `options.max_depth`
/// steps of `program`, respecting all model `assumptions`, `constraints`, and `step_constraints`.
///
/// Note: for models with abstract sorts or constants, prefer [`triage_failure_ctis`] which also
/// verifies that the CTI's failing step and property violation occur in the **same** model
/// instance as the reaching trace (preventing cross-instance false positives).
pub fn triage_cti_reachability(
    program: &Program,
    pre: &DecodedState,
    options: &TriageOptions,
) -> Option<CtiReachability> {
    crate::stack::on_big_stack(|| triage_cti_reachability_here(program, pre, options))
}

/// [`triage_cti_reachability`], on this thread's stack.
fn triage_cti_reachability_here(
    program: &Program,
    pre: &DecodedState,
    options: &TriageOptions,
) -> Option<CtiReachability> {
    let enc = encode_for(program, options.solver).ok()?;
    let mut session = Session::start(options.solver, options.timeout, false).ok()?;
    triage_single_cti(&enc, &mut session, pre, None, None, None, options, None, &|_| {})
}

/// Runs bounded CTI reachability triage on every failure in `report` that carries a decoded
/// `pre` state, returning one `Option<CtiReachability>` per failure in order.
///
/// Soundness guarantees:
/// - Instantiates abstract sorts to cover every atom appearing in `pre` and `post` (including
///   action arguments).
/// - Asserts `assumptions`, `state_constraints`, and `step_constraints` at every depth `0..=d`.
/// - For step obligations (`Preserve`, `StepProperty`), jointly asserts that the CTI's failing
///   step `s_d -> s_post == post` AND the negated target property hold in the **same** model
///   instance (same sort cardinalities and same abstract constant values), so `Reachable` is a
///   constructive proof of a genuine bug in a single valid model instance.
/// - Reuses a single encoding and solver session across failures with a bounded total wall-clock
///   budget (`max(options.timeout * 2, 3s)`) so multi-failure models do not suffer large
///   slowdowns.
pub fn triage_failure_ctis(
    program: &Program,
    report: &crate::prove::ProveReport,
    options: &TriageOptions,
) -> Vec<Option<CtiReachability>> {
    triage_failure_ctis_with_progress(program, report, options, &Silent)
}

/// [`triage_failure_ctis`], reporting live progress to `observer`: the number of failures to
/// triage, then for each failure in order its start, every depth searched and its verdict (see
/// [`crate::TriageEvent`]). Every event is delivered before this returns.
pub fn triage_failure_ctis_with_progress(
    program: &Program,
    report: &crate::prove::ProveReport,
    options: &TriageOptions,
    observer: &dyn TriageObserver,
) -> Vec<Option<CtiReachability>> {
    crate::stack::on_big_stack(|| triage_failure_ctis_here(program, report, options, observer))
}

/// [`triage_failure_ctis_with_progress`], on this thread's stack.
fn triage_failure_ctis_here(
    program: &Program,
    report: &crate::prove::ProveReport,
    options: &TriageOptions,
    observer: &dyn TriageObserver,
) -> Vec<Option<CtiReachability>> {
    let crate::prove::ProveOutcome::Failed { failures } = &report.outcome else {
        return Vec::new();
    };
    if options.max_depth == 0 {
        return vec![None; failures.len()];
    }
    let Ok(enc) = encode_for(program, options.solver) else {
        return vec![None; failures.len()];
    };
    let per_query = options.timeout.min(Duration::from_millis(750));
    let Ok(mut session) = Session::start(options.solver, per_query, false) else {
        return vec![None; failures.len()];
    };
    let total_budget = options.timeout.saturating_mul(2).max(Duration::from_secs(3));
    let deadline = Instant::now() + total_budget;
    let bounded_opts =
        TriageOptions { solver: options.solver, max_depth: options.max_depth, timeout: per_query };
    observer.observe(TriageEvent::Planned { failures: failures.len() });
    failures
        .iter()
        .enumerate()
        .map(|(index, failure)| {
            observer.observe(TriageEvent::CtiStarted {
                failure: index,
                kind: failure.kind,
                label: failure.label.clone(),
            });
            let on_depth = |depth| {
                observer.observe(TriageEvent::DepthStarted {
                    failure: index,
                    depth,
                    max_depth: bounded_opts.max_depth,
                });
            };
            let result =
                triage_failure(&enc, &mut session, failure, &bounded_opts, deadline, &on_depth);
            observer.observe(TriageEvent::CtiFinished {
                failure: index,
                verdict: TriageVerdict::of(result.as_ref()),
            });
            result
        })
        .collect()
}

/// Triages one failure's CTI, or returns `None` when it has no pre-state to search for, its
/// kind cannot be triaged, or the budget has run out.
fn triage_failure(
    enc: &Encoded<'_>,
    session: &mut Session,
    failure: &crate::prove::Failure,
    options: &TriageOptions,
    deadline: Instant,
    on_depth: &dyn Fn(usize),
) -> Option<CtiReachability> {
    if Instant::now() >= deadline {
        return None;
    }
    let pre = failure.cti.pre.as_ref()?;
    let state_pred = || {
        enc.invariants
            .iter()
            .chain(&enc.inductive)
            .chain(&enc.inductive_invariants)
            .find(|p| p.name == failure.target)
    };
    // For step obligations, require a decoded post-state and the failing target predicate so we
    // never report "real bug" across incompatible abstract instances.
    let (post, action, target) = match failure.kind {
        ObligationKind::StepInductive => {
            let post = failure.cti.post.as_ref()?;
            (Some(post), failure.action, TriageTarget::StatePred(state_pred()?))
        }
        ObligationKind::StepProperty => {
            let post = failure.cti.post.as_ref()?;
            let target_pred = enc.step_properties.iter().find(|p| p.name == failure.target)?;
            (Some(post), failure.action, TriageTarget::StepPred(target_pred))
        }
        ObligationKind::StepType => {
            let post = failure.cti.post.as_ref()?;
            (Some(post), failure.action, TriageTarget::StateTypeOk)
        }
        ObligationKind::SafetyInvariant => (None, None, TriageTarget::StatePred(state_pred()?)),
        ObligationKind::Vacuity
        | ObligationKind::InitType
        | ObligationKind::InitInductive
        | ObligationKind::InitProperty
        | ObligationKind::WellDefined => return None,
    };
    triage_single_cti(
        enc,
        session,
        pre,
        post,
        action,
        Some(target),
        options,
        Some(deadline),
        on_depth,
    )
}

enum TriageTarget<'a> {
    StatePred(&'a crate::encode::NamedPred),
    StepPred(&'a crate::encode::NamedPred),
    StateTypeOk,
}

#[allow(clippy::too_many_arguments)]
fn triage_single_cti(
    enc: &Encoded<'_>,
    session: &mut Session,
    pre: &DecodedState,
    post: Option<&DecodedState>,
    failing_action: Option<spock_ir::ActionId>,
    target: Option<TriageTarget<'_>>,
    options: &TriageOptions,
    deadline: Option<Instant>,
    on_depth: &dyn Fn(usize),
) -> Option<CtiReachability> {
    if enc.init_branches.is_empty() {
        return Some(CtiReachability::Unreachable { depth: options.max_depth });
    }
    let program = enc.program;
    let TypeDefKind::Struct(state_fields) = &program.types[program.state.index()].kind else {
        return None;
    };
    if pre.fields.len() != state_fields.len() {
        return None;
    }
    if let Some(p) = post
        && p.fields.len() != state_fields.len()
    {
        return None;
    }

    // For abstract models, instantiate abstract sorts to the smallest cardinality containing
    // every atom index that occurs anywhere in `pre` or `post` (fields AND step arguments).
    let abstract_card = if enc.abstract_sorts.is_empty() {
        None
    } else {
        let mut max_atom: Option<u32> = None;
        for val in pre.fields.iter().chain(&pre.args) {
            collect_max_abstract_atom(val, &enc.abstract_sorts, &mut max_atom);
        }
        if let Some(p) = post {
            for val in p.fields.iter().chain(&p.args) {
                collect_max_abstract_atom(val, &enc.abstract_sorts, &mut max_atom);
            }
        }
        let card = max_atom.map_or(1, |m| (m as usize) + 1);
        if card > 8 {
            return None;
        }
        Some(card)
    };

    let mut pre_field_smts = Vec::with_capacity(state_fields.len());
    for (field, val) in state_fields.iter().zip(&pre.fields) {
        pre_field_smts.push(encode_value_smt(enc, field.ty, val)?);
    }
    let post_field_smts = match post {
        Some(p) => {
            let mut smts = Vec::with_capacity(state_fields.len());
            for (field, val) in state_fields.iter().zip(&p.fields) {
                smts.push(encode_value_smt(enc, field.ty, val)?);
            }
            Some(smts)
        }
        None => None,
    };

    let mut base_script = Source::from(match abstract_card {
        Some(card) => enc.instantiate_abstract(&enc.preamble, card),
        None => enc.preamble.clone(),
    });
    for (_, smt) in &enc.assumptions {
        writeln!(base_script, "(assert {smt})");
    }

    let state_ty_idx =
        enc.program.tys.iter().position(|t| *t == spock_ir::Type::Def(enc.program.state))?;

    let (init_skolems, _) = append_step(enc, &mut base_script, &enc.init_branches, None, 0);
    if enc.state_typeok {
        writeln!(base_script, "(assert (typeok_{state_ty_idx} s_0))");
    }
    let mut step_branch_args: Vec<StepBranchArgs> = vec![init_skolems];

    // Branches allowed for the CTI's failing transition `s_d -> s_post`.
    let post_branches: Vec<crate::encode::Branch> = match failing_action {
        Some(act) => enc.next_branches.iter().filter(|b| b.action == act).cloned().collect(),
        None => enc.next_branches.clone(),
    };
    if post.is_some() && post_branches.is_empty() {
        return None;
    }

    for d in 0..=options.max_depth {
        if deadline.is_some_and(|dl| Instant::now() >= dl) {
            return None;
        }
        on_depth(d);
        if d > 0 {
            if enc.next_branches.is_empty() {
                return Some(CtiReachability::Unreachable { depth: options.max_depth });
            }
            // Extending past `s_{d-1}` requires `s_{d-1}` (and the step into it, if `d > 1`) to
            // satisfy constraints so exploration actually continues from `s_{d-1}`.
            if d > 1 {
                append_step_constraints(enc, &mut base_script, d - 1);
            }
            append_state_constraints(enc, &mut base_script, d - 1);
            let prev = format!("s_{}", d - 1);
            let (skolems, _) =
                append_step(enc, &mut base_script, &enc.next_branches, Some(&prev), d);
            if enc.state_typeok {
                writeln!(base_script, "(assert (typeok_{state_ty_idx} s_{d}))");
            }
            step_branch_args.push(skolems);
        }

        let mut query_tail = Source::default();
        let mut pre_eqs = Vec::with_capacity(pre_field_smts.len());
        for (fi, val_smt) in pre_field_smts.iter().enumerate() {
            pre_eqs.push(format!("(= (T_{}_f{fi} s_{d}) {val_smt})", program.state.0));
        }
        writeln!(query_tail, "(assert {})", smt_and(&pre_eqs));

        let s_d = format!("s_{d}");
        if let Some(post_smts) = &post_field_smts {
            // Taking the CTI's failing step `s_d -> s_post` requires `s_d` (and the step into it,
            // if `d > 0`) to be explored; `s_post` itself is checked even if it violates
            // constraints, per RFD0001. When `post` is `None` (`SafetyInvariant`), `s_d` itself is
            // the checked violating state, so neither constraint is asserted on `s_d`.
            if d > 0 {
                append_step_constraints(enc, &mut query_tail, d);
            }
            append_state_constraints(enc, &mut query_tail, d);
            let post_step = d + 1;
            let _ = append_step(enc, &mut query_tail, &post_branches, Some(&s_d), post_step);
            let checking_typeok = matches!(target, Some(TriageTarget::StateTypeOk));
            if enc.state_typeok && !checking_typeok {
                writeln!(query_tail, "(assert (typeok_{state_ty_idx} s_{post_step}))");
            }
            let mut post_eqs = Vec::with_capacity(post_smts.len());
            for (fi, val_smt) in post_smts.iter().enumerate() {
                post_eqs.push(format!("(= (T_{}_f{fi} s_{post_step}) {val_smt})", program.state.0));
            }
            writeln!(query_tail, "(assert {})", smt_and(&post_eqs));
            let s_post = format!("s_{post_step}");
            match target {
                Some(TriageTarget::StepPred(pred)) => {
                    let smt =
                        replace_ident(&replace_ident(&pred.smt, "s_cur", &s_d), "s_next", &s_post);
                    writeln!(query_tail, "(assert (and (not (= {s_d} {s_post})) (not {smt})))");
                }
                Some(TriageTarget::StatePred(pred)) => {
                    let smt = replace_ident(&pred.smt, "s_cur", &s_post);
                    writeln!(query_tail, "(assert (not {smt}))");
                }
                Some(TriageTarget::StateTypeOk) if enc.state_typeok => {
                    writeln!(query_tail, "(assert (not (typeok_{state_ty_idx} {s_post})))");
                }
                Some(TriageTarget::StateTypeOk) | None => {}
            }
        } else if let Some(TriageTarget::StatePred(pred)) = target {
            let smt = replace_ident(&pred.smt, "s_cur", &s_d);
            writeln!(query_tail, "(assert (not {smt}))");
        }

        let check = session
            .reset()
            .and_then(|()| session.send(&base_script))
            .and_then(|()| session.send(&query_tail))
            .and_then(|()| session.check_sat());
        match check {
            Ok(CheckSat::Sat) => {
                let witness =
                    decode_trace(enc, session, d, &step_branch_args, abstract_card).ok()?;
                return Some(CtiReachability::Reachable { witness });
            }
            Ok(CheckSat::Unsat) => {}
            Ok(CheckSat::Unknown(_)) | Err(_) => {
                // Do not report `Unreachable` (with "strengthen inductive") when the solver
                // was inconclusive at depth `d`: a witness may exist at depth `d`.
                return None;
            }
        }
    }

    Some(CtiReachability::Unreachable { depth: options.max_depth })
}

fn collect_max_abstract_atom(
    val: &spock_ir::Value,
    abstract_sorts: &[usize],
    max_atom: &mut Option<u32>,
) {
    use spock_ir::Value;
    match val {
        Value::Bool(_)
        | Value::Int(_)
        | Value::BitVec(_)
        | Value::Float(_)
        | Value::Rational(_)
        | Value::Char(_)
        | Value::String(_) => {}
        Value::Atom(tid, idx) => {
            if abstract_sorts.contains(&tid.index()) {
                *max_atom = Some(max_atom.map_or(*idx, |cur| cur.max(*idx)));
            }
        }
        Value::Struct(_, fields)
        | Value::Ctor(_, _, fields)
        | Value::Tuple(fields)
        | Value::Set(fields)
        | Value::Seq(fields) => {
            for f in fields {
                collect_max_abstract_atom(f, abstract_sorts, max_atom);
            }
        }
        Value::Map(entries) => {
            for (k, v) in entries {
                collect_max_abstract_atom(k, abstract_sorts, max_atom);
                collect_max_abstract_atom(v, abstract_sorts, max_atom);
            }
        }
    }
}

fn encode_value_smt(enc: &Encoded<'_>, ty: spock_ir::Ty, val: &spock_ir::Value) -> Option<String> {
    use spock_ir::{Type, TypeDefKind, Value};
    match (val, &enc.program.tys[ty.index()]) {
        (Value::Bool(b), Type::Bool) => Some(if *b { "true" } else { "false" }.to_owned()),
        (Value::Int(n), Type::Int | Type::Range { .. }) => Some(crate::encode::smt_int(*n)),
        (Value::Int(n), Type::Nat) if *n >= 0 => Some(crate::encode::smt_int(*n)),
        (Value::Atom(tid, idx), Type::Def(expected)) if tid == expected => {
            Some(format!("T_{}_a{idx}", tid.0))
        }
        (Value::Struct(tid, vals), Type::Def(expected)) if tid == expected => {
            let TypeDefKind::Struct(fields) = &enc.program.types[tid.index()].kind else {
                return None;
            };
            if vals.len() != fields.len() {
                return None;
            }
            if fields.is_empty() {
                return Some(format!("mk_T_{}", tid.0));
            }
            let mut parts = Vec::with_capacity(fields.len());
            for (f, v) in fields.iter().zip(vals) {
                parts.push(encode_value_smt(enc, f.ty, v)?);
            }
            Some(format!("(mk_T_{} {})", tid.0, parts.join(" ")))
        }
        (Value::Ctor(tid, ci, vals), Type::Def(expected)) if tid == expected => {
            let TypeDefKind::Variant(ctors) = &enc.program.types[tid.index()].kind else {
                return None;
            };
            let ctor = ctors.get(*ci as usize)?;
            if vals.len() != ctor.fields.len() {
                return None;
            }
            if ctor.fields.is_empty() {
                return Some(format!("T_{}_c{ci}", tid.0));
            }
            let mut parts = Vec::with_capacity(ctor.fields.len());
            for (f, v) in ctor.fields.iter().zip(vals) {
                parts.push(encode_value_smt(enc, f.ty, v)?);
            }
            Some(format!("(T_{}_c{ci} {})", tid.0, parts.join(" ")))
        }
        (Value::Tuple(vals), Type::Tuple(elem_tys)) if vals.len() == elem_tys.len() => {
            let ct = enc.canonical_tys[ty.index()].0;
            if vals.is_empty() {
                return Some(format!("mk_Tup_{ct}"));
            }
            let mut parts = Vec::with_capacity(vals.len());
            for (&ety, v) in elem_tys.iter().zip(vals) {
                parts.push(encode_value_smt(enc, ety, v)?);
            }
            Some(format!("(mk_Tup_{ct} {})", parts.join(" ")))
        }
        (Value::Set(items), Type::Set(elem_ty)) => {
            let sort = enc.sort(ty);
            let mut acc = format!("((as const {sort}) false)");
            for item in items {
                let s = encode_value_smt(enc, *elem_ty, item)?;
                acc = format!("(store {acc} {s} true)");
            }
            Some(acc)
        }
        (Value::Map(entries), Type::Map(kty, vty)) => {
            let sort = enc.sort(ty);
            let cv = enc.canonical_tys[vty.index()].0;
            let mut acc = format!("((as const {sort}) OptNone_{cv})");
            for (k, v) in entries {
                let ks = encode_value_smt(enc, *kty, k)?;
                let vs = encode_value_smt(enc, *vty, v)?;
                acc = format!("(store {acc} {ks} (OptSome_{cv} {vs}))");
            }
            Some(acc)
        }
        (Value::Seq(items), Type::Seq(elem_ty)) => {
            let elem_sort = enc.sort(*elem_ty);
            if items.is_empty() {
                return Some(format!("(as seq.empty (Seq {elem_sort}))"));
            }
            let mut units = Vec::with_capacity(items.len());
            for item in items {
                let s = encode_value_smt(enc, *elem_ty, item)?;
                units.push(format!("(seq.unit {s})"));
            }
            if units.len() == 1
                && let Some(unit) = units.pop()
            {
                Some(unit)
            } else {
                Some(format!("(seq.++ {})", units.join(" ")))
            }
        }
        _ => None,
    }
}
