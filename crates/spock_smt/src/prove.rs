//! Automatic inductive invariant proofs via SMT (RFD0009, Slice 2–3).
//!
//! Splits initiation (`Init => Ind`), consecution (`Ind /\ Next => Ind'`, per `(action, conjunct)`),
//! safety (`Ind => Invariants`), and step properties (`Ind /\ Next => StepProperties`) into
//! independent small SMT-LIB2 queries executed in parallel with `rayon`, decoding any `sat`
//! response into a concrete two-state counterexample to induction (CTI).

use crate::source::Source;
use std::{
    path::PathBuf,
    time::{Duration, Instant},
};

use rayon::prelude::*;
use serde::{Deserialize, Serialize};
use spock_ir::{ActionId, Program, Span};

use crate::{
    abort::{AbortReason, AbortState, CancelToken},
    cache::VcCache,
    clock::Started,
    decode::{DecodedState, decode_state_with_card},
    encode::{
        Branch, EncodeMode, Encoded, ForallVarBinder, ForallVarProp, GuaranteesProp, NamedPred,
        Skolem, encode_for_mode,
    },
    evidence::ObligationKind,
    progress::{
        ObligationId, ObligationOutcome, ObligationPlan, ObligationScope, ProofSource,
        ProveObserver, ProvePhase, ProveProgress, Silent,
    },
    sexp::{Sexp, parse_one},
    solver::{CheckSat, Session, Solver},
};

/// Options for [`prove`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProveOptions {
    pub solver: Solver,
    /// Per-obligation solver timeout.
    pub timeout: Duration,
    /// Maximum parallel solver workers (0 = automatic, see [`Solver::default_proof_workers`]).
    pub workers: usize,
    /// Check satisfiability of the assumptions and the existence of an initial state.
    pub check_vacuity: bool,
    /// Record SMT-LIB2 transcripts for debugging (`--dump-smt`).
    pub dump_smt: bool,
    /// Disable the on-disk per-VC proof cache (`--no-cache`).
    pub no_cache: bool,
    /// Override the base cache directory (`--cache-dir`; VCs live under `<dir>/smt`).
    pub cache_dir: Option<PathBuf>,
    /// Whole-proof wall-clock deadline. Once it passes, queued obligations stop starting,
    /// running solver queries are cut short, and the outcome is [`ProveOutcome::Aborted`] with
    /// [`AbortReason::DeadlineExceeded`]. `None` means no whole-proof limit: [`Self::timeout`]
    /// still bounds each obligation on its own.
    ///
    /// Not serialized: a deadline is a process-local instant, so a deserialized `ProveOptions`
    /// has no deadline.
    #[serde(skip)]
    pub deadline: Option<Instant>,
    /// Whole-proof cancellation handle. Cancelling any clone of this token stops the proof the
    /// same way, with [`AbortReason::Cancelled`]. `None` means the proof cannot be cancelled.
    #[serde(skip)]
    pub cancel: Option<CancelToken>,
}

impl Default for ProveOptions {
    fn default() -> Self {
        ProveOptions {
            solver: Solver::default_from_env(),
            timeout: Duration::from_secs(10),
            workers: 0,
            check_vacuity: true,
            dump_smt: false,
            no_cache: false,
            cache_dir: None,
            deadline: None,
            cancel: None,
        }
    }
}

/// A concrete counterexample to induction (or to initiation / safety implication).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Cti {
    /// Pre-state (satisfying `Ind`), None for initiation obligations.
    pub pre: Option<DecodedState>,
    /// Post-state (or initial state for initiation), with action + args when a step ran.
    pub post: Option<DecodedState>,
    /// Explanation when `pre` and/or `post` could not be decoded into 64-bit Spock values.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub decode_error: Option<String>,
}

/// A failed proof obligation with its decoded counterexample.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Failure {
    pub kind: ObligationKind,
    /// Human-readable obligation label, e.g. `State::rm_prepare preserves State::inv#2`.
    pub label: String,
    pub action: Option<ActionId>,
    pub target: String,
    /// Exact clause or subexpression, if more precise than the named target.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub target_span: Option<Span>,
    pub cti: Cti,
    pub smt: Option<String>,
}

/// An obligation the solver could not decide (`unknown` or timeout).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct UnknownObligation {
    pub kind: ObligationKind,
    pub label: String,
    pub reason: String,
    pub smt: Option<String>,
}

/// Summary outcome of [`prove`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum ProveOutcome {
    /// Every obligation was proved and the requested vacuity checks passed.
    Proved,
    /// One or more obligations failed (`sat`) with concrete counterexamples.
    Failed { failures: Vec<Failure> },
    /// No obligation failed, but one or more returned `unknown` or timed out.
    Unknown { unknowns: Vec<UnknownObligation> },
    /// The proof stopped early because the whole-proof [`ProveOptions::deadline`] passed or the
    /// [`ProveOptions::cancel`] token was cancelled. The report's counts cover the obligations
    /// that finished; queued obligations that never started are not counted as unknown.
    Aborted { reason: AbortReason },
    /// Encoding or solver error.
    Error { message: String, span: Option<Span> },
}

impl ProveOutcome {
    /// Exit code matching RFD0009 (0 proved, 10 vacuous proof, 12 invariant or
    /// inductive step failed, 13 step property failed, 15 unknown or aborted, 150 error).
    pub fn exit_code(&self) -> i32 {
        match self {
            ProveOutcome::Proved => 0,
            ProveOutcome::Failed { failures } => {
                if failures.iter().all(|f| f.kind == ObligationKind::Vacuity) {
                    10
                } else if failures.iter().all(|f| {
                    matches!(
                        f.kind,
                        ObligationKind::StepProperty
                            | ObligationKind::InitProperty
                            | ObligationKind::Vacuity
                    )
                }) {
                    13
                } else {
                    12
                }
            }
            ProveOutcome::Unknown { .. } | ProveOutcome::Aborted { .. } => 15,
            ProveOutcome::Error { .. } => 150,
        }
    }
}

/// Full report of [`prove`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProveReport {
    pub obligations: usize,
    pub proved: usize,
    pub failed: usize,
    pub unknown: usize,
    /// All unknown obligations (preserved even when `outcome` is `Failed`).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub unknowns: Vec<UnknownObligation>,
    /// Map fields automatically proved total on their key types and added to `TypeOK`.
    pub proved_total_maps: Vec<String>,
    pub elapsed: Duration,
    pub outcome: ProveOutcome,
}

enum VcResult {
    Proved(ProofSource),
    Failed(Failure),
    Unknown(UnknownObligation),
    Aborted(AbortReason),
    Error(String),
}

impl VcResult {
    /// The verdict this result reports as an obligation's live progress.
    fn progress_outcome(&self) -> ObligationOutcome {
        match self {
            VcResult::Proved(source) => ObligationOutcome::Proved(*source),
            VcResult::Failed(_) => ObligationOutcome::Failed,
            VcResult::Unknown(u) => ObligationOutcome::Unknown { reason: u.reason.clone() },
            VcResult::Aborted(reason) => ObligationOutcome::Aborted { reason: *reason },
            VcResult::Error(message) => ObligationOutcome::Error { message: message.clone() },
        }
    }
}

struct VcTask {
    kind: ObligationKind,
    label: String,
    action: Option<ActionId>,
    target: String,
    target_span: Option<Span>,
    /// Optional stronger queries (short-circuit-free and/or without `wd(Ind)(s_cur)` hypotheses)
    /// tried in order first; if any is `Unsat`, `body` is guaranteed `Unsat`.
    fast_bodies: Vec<String>,
    /// Assertions and declarations specific to this obligation (after `preamble` + assumptions).
    body: String,
    /// Whether `s_cur` is declared (pre-state) and `s_next` is declared (post-state).
    has_pre: bool,
    has_post: bool,
    /// A step's arguments, or the free input symbols of a universal function
    /// obligation (no action, pre-state or post-state).
    step_args: Vec<(String, spock_ir::Ty, String)>,
    /// True when this obligation is an evaluation check inside an unordered short-circuiting
    /// quantifier/choose. A `Sat` counterexample degrades to `Unknown` ("evaluation order").
    uncertain_order: bool,
}

/// Proves the safety invariants, step properties, and initial properties of `program`'s model
/// by induction using an external SMT solver.
pub fn prove(program: &Program, options: &ProveOptions) -> ProveReport {
    prove_with_progress(program, options, &Silent)
}

/// [`prove`], reporting live progress to `observer`: phases, the obligation plan once it is
/// built, and each obligation's start and outcome (see [`crate::ProveEvent`]). The report is the
/// one [`prove`] returns, and every event is delivered before this returns.
pub fn prove_with_progress(
    program: &Program,
    options: &ProveOptions,
    observer: &dyn ProveObserver,
) -> ProveReport {
    crate::stack::on_big_stack(|| {
        let progress = ProveProgress::new(observer);
        let abort = AbortState::new(options.deadline, options.cancel.clone());
        // Contracts are observable even on unused functions. Field projection
        // and EPR only consider what the model reaches, so build the VCs on
        // the original program before either optimization can drop a check.
        if program.has_contracts() {
            return prove_smt_body(program, options, &progress, Started::now(), &abort);
        }
        let flat = spock_ir::sroa::flatten_opaque_fields(program);
        let active = flat.as_ref().map_or(program, |f| &f.program);
        let mut report = prove_here(active, options, &progress, &abort);
        if let Some(f) = &flat
            && let ProveOutcome::Failed { failures } = &mut report.outcome
        {
            for failure in failures {
                if let Some(pre) = &mut failure.cti.pre {
                    pre.fields = f.unflatten.unflatten_fields(&pre.fields);
                }
                if let Some(post) = &mut failure.cti.post {
                    post.fields = f.unflatten.unflatten_fields(&post.fields);
                }
            }
        }
        report
    })
}

/// [`prove_with_progress`], on this thread's stack.
fn prove_here(
    program: &Program,
    options: &ProveOptions,
    progress: &ProveProgress,
    abort: &AbortState,
) -> ProveReport {
    let started = Started::now();
    if let Some(reason) = abort.reason() {
        return aborted_report(0, 0, Vec::new(), started, reason);
    }

    // 0. Fast path: pure-Rust in-process EPR + CDCL + RUP prover (microseconds, zero external
    //    solver). Falls back seamlessly to SMT-LIB2 for out-of-fragment specs or CTI decoding.
    if !options.dump_smt {
        progress.phase(ProvePhase::Epr);
    }
    let coi_for_epr =
        if !options.dump_smt { spock_ir::coi::project_dead_fields(program) } else { None };
    let epr_program = coi_for_epr.as_ref().map_or(program, |c| &c.program);
    if !options.dump_smt
        && let crate::epr::EprStatus::Proved { obligations, proved_total_maps } =
            crate::epr::try_prove(epr_program, options.check_vacuity)
        // Projection can drop the last type obligation. Check the original
        // before concluding that there is nothing to prove.
        && (obligations > 0 || coi_for_epr.is_none())
    {
        if let Some(reason) = abort.reason() {
            return aborted_report(obligations, 0, proved_total_maps, started, reason);
        }
        progress.epr_proved(obligations);
        return ProveReport {
            obligations,
            proved: obligations,
            failed: 0,
            unknown: 0,
            unknowns: Vec::new(),
            proved_total_maps,
            elapsed: started.elapsed(),
            outcome: ProveOutcome::Proved,
        };
    }

    // 0.25. When COI projected dead fields (such as unused `#field` ghost fields), try proving
    //       the projected program directly so Z3/cvc5 never encodes dead ghost state. If the
    //       proof succeeds, COI bisimulation guarantees validity on the full program; on CTI or
    //       Unknown, fall through to the unprojected program so decoded traces show all fields.
    if let Some(coi) = &coi_for_epr {
        let silent = ProveProgress::new(&Silent);
        let projected_report = prove_smt_body(&coi.program, options, &silent, started, abort);
        if projected_report.obligations > 0 && projected_report.outcome == ProveOutcome::Proved {
            return projected_report;
        }
        if matches!(projected_report.outcome, ProveOutcome::Aborted { .. }) {
            return projected_report;
        }
    }

    prove_smt_body(program, options, progress, started, abort)
}

/// The report of a proof stopped by its whole-proof deadline or cancellation token.
fn aborted_report(
    obligations: usize,
    proved: usize,
    proved_total_maps: Vec<String>,
    started: Started,
    reason: AbortReason,
) -> ProveReport {
    ProveReport {
        obligations,
        proved,
        failed: 0,
        unknown: 0,
        unknowns: Vec::new(),
        proved_total_maps,
        elapsed: started.elapsed(),
        outcome: ProveOutcome::Aborted { reason },
    }
}

fn prove_smt_body(
    program: &Program,
    options: &ProveOptions,
    progress: &ProveProgress,
    started: Started,
    abort: &AbortState,
) -> ProveReport {
    if let Some(reason) = abort.reason() {
        return aborted_report(0, 0, Vec::new(), started, reason);
    }
    progress.phase(ProvePhase::Encoding);
    let enc = match encode_for_mode(program, options.solver, EncodeMode::Prove) {
        Ok(enc) => enc,
        Err(err) => {
            return ProveReport {
                obligations: 0,
                proved: 0,
                failed: 0,
                unknown: 0,
                unknowns: Vec::new(),
                proved_total_maps: Vec::new(),
                elapsed: started.elapsed(),
                outcome: ProveOutcome::Error { message: err.message, span: err.span },
            };
        }
    };

    // 0.5. Verify every bound constant evaluates cleanly and stays inside its declared type
    //      (exit 150 on failure, matching `spock_engine`).
    if !enc.const_checks.is_empty() {
        progress.phase(ProvePhase::ConstantChecks);
        match Session::start(options.solver, options.timeout, options.dump_smt) {
            Ok(mut session) => {
                session.set_abort(abort);
                match check_const_checks(&enc, options.solver, &mut session) {
                Ok(ConstCheckResult::AllOk) => {}
                Ok(ConstCheckResult::Failed { message, span, contract }) => {
                    if let Some(reason) = abort.reason() {
                        return aborted_report(0, 0, Vec::new(), started, reason);
                    }
                    if let Some(contract) = contract {
                        return ProveReport {
                            obligations: 1,
                            proved: 0,
                            failed: 1,
                            unknown: 0,
                            unknowns: Vec::new(),
                            proved_total_maps: Vec::new(),
                            elapsed: started.elapsed(),
                            outcome: ProveOutcome::Failed {
                                failures: vec![Failure {
                                    kind: ObligationKind::WellDefined,
                                    label: message,
                                    action: None,
                                    target: contract.label(program),
                                    target_span: Some(span),
                                    cti: Cti { pre: None, post: None, decode_error: None },
                                    smt: session.transcript().map(str::to_owned),
                                }],
                            },
                        };
                    }
                    return ProveReport {
                        obligations: 0,
                        proved: 0,
                        failed: 0,
                        unknown: 0,
                        unknowns: Vec::new(),
                        proved_total_maps: Vec::new(),
                        elapsed: started.elapsed(),
                        outcome: ProveOutcome::Error { message, span: Some(span) },
                    };
                }
                Ok(ConstCheckResult::Unknown { name, reason }) => {
                    if let Some(abort_reason) = abort.reason() {
                        return aborted_report(0, 0, Vec::new(), started, abort_reason);
                    }
                    let u = UnknownObligation {
                        kind: ObligationKind::WellDefined,
                        label: format!("constant `{name}` check"),
                        reason,
                        smt: None,
                    };
                    return ProveReport {
                        obligations: 1,
                        proved: 0,
                        failed: 0,
                        unknown: 1,
                        unknowns: vec![u.clone()],
                        proved_total_maps: Vec::new(),
                        elapsed: started.elapsed(),
                        outcome: ProveOutcome::Unknown { unknowns: vec![u] },
                    };
                }
                Err(message) => {
                    if let Some(reason) = abort.reason() {
                        return aborted_report(0, 0, Vec::new(), started, reason);
                    }
                    return ProveReport {
                        obligations: 0,
                        proved: 0,
                        failed: 0,
                        unknown: 0,
                        unknowns: Vec::new(),
                        proved_total_maps: Vec::new(),
                        elapsed: started.elapsed(),
                        outcome: ProveOutcome::Error { message, span: None },
                    };
                }
                }
            }
            Err(message) => {
                if let Some(reason) = abort.reason() {
                    return aborted_report(0, 0, Vec::new(), started, reason);
                }
                return ProveReport {
                    obligations: 0,
                    proved: 0,
                    failed: 0,
                    unknown: 0,
                    unknowns: Vec::new(),
                    proved_total_maps: Vec::new(),
                    elapsed: started.elapsed(),
                    outcome: ProveOutcome::Error { message, span: None },
                };
            }
        }
    }

    // 1. Optional vacuity check on assumptions.
    if options.check_vacuity && !enc.assumptions.is_empty() {
        progress.phase(ProvePhase::Vacuity);
        match check_assumptions_sat(&enc, options, abort) {
            Ok(CheckSat::Sat) => {
                if let Some(reason) = abort.reason() {
                    return aborted_report(0, 0, Vec::new(), started, reason);
                }
            }
            Ok(CheckSat::Unsat) => {
                return ProveReport {
                    obligations: 1,
                    proved: 0,
                    failed: 1,
                    unknown: 0,
                    unknowns: Vec::new(),
                    proved_total_maps: Vec::new(),
                    elapsed: started.elapsed(),
                    outcome: ProveOutcome::Failed {
                        failures: vec![Failure {
                            kind: ObligationKind::Vacuity,
                            label: "assumptions are contradictory (vacuous proof)".to_owned(),
                            action: None,
                            target: "assumptions".to_owned(),
                            target_span: None,
                            cti: Cti { pre: None, post: None, decode_error: None },
                            smt: None,
                        }],
                    },
                };
            }
            Ok(CheckSat::Unknown(reason)) => {
                if let Some(abort_reason) = abort.reason() {
                    return aborted_report(0, 0, Vec::new(), started, abort_reason);
                }
                let u = UnknownObligation {
                    kind: ObligationKind::Vacuity,
                    label: "assumptions satisfiability check".to_owned(),
                    reason,
                    smt: None,
                };
                return ProveReport {
                    obligations: 1,
                    proved: 0,
                    failed: 0,
                    unknown: 1,
                    unknowns: vec![u.clone()],
                    proved_total_maps: Vec::new(),
                    elapsed: started.elapsed(),
                    outcome: ProveOutcome::Unknown { unknowns: vec![u] },
                };
            }
            Err(message) => {
                if let Some(reason) = abort.reason() {
                    return aborted_report(0, 0, Vec::new(), started, reason);
                }
                return ProveReport {
                    obligations: 0,
                    proved: 0,
                    failed: 0,
                    unknown: 0,
                    unknowns: Vec::new(),
                    proved_total_maps: Vec::new(),
                    elapsed: started.elapsed(),
                    outcome: ProveOutcome::Error { message, span: None },
                };
            }
        }
    }

    let assumptions = assumptions_smt(&enc);
    let vc_cache = (!options.dump_smt && !options.no_cache)
        .then(|| {
            progress.phase(ProvePhase::CacheLoad);
            VcCache::open_with(
                options.no_cache,
                options.cache_dir.as_deref(),
                options.solver,
                !enc.abstract_sorts.is_empty(),
                &enc.preamble,
                &assumptions,
            )
        })
        .flatten();

    // 2. Automatically prove total-map domain invariants for `State` map fields (soundness:
    //    only kept if Z3 proves both `Init => dom_f` and `TypeOK /\ dom_f /\ Next => dom_f'`).
    if !enc.total_map_candidates.is_empty() {
        progress.phase(ProvePhase::TotalMaps);
    }
    let (proved_dom_fns, proved_total_maps) =
        match prove_total_maps(&enc, &assumptions, vc_cache.as_ref(), options, abort) {
            Ok(res) => res,
            Err(message) => {
                commit_cache(vc_cache.as_ref(), progress);
                if let Some(reason) = abort.reason() {
                    return aborted_report(0, 0, Vec::new(), started, reason);
                }
                return ProveReport {
                    obligations: 0,
                    proved: 0,
                    failed: 0,
                    unknown: 0,
                    unknowns: Vec::new(),
                    proved_total_maps: Vec::new(),
                    elapsed: started.elapsed(),
                    outcome: ProveOutcome::Error { message, span: None },
                };
            }
        };

    // 2.5. Pre-check environment initial satisfiability for safety `guarantees` properties.
    let guarantees_statuses =
        match check_guarantees_env_statuses(&enc, &assumptions, options, abort) {
            Ok(st) => st,
            Err(message) => {
                commit_cache(vc_cache.as_ref(), progress);
                if let Some(reason) = abort.reason() {
                    return aborted_report(0, 0, Vec::new(), started, reason);
                }
                return ProveReport {
                obligations: 0,
                proved: 0,
                failed: 0,
                unknown: 0,
                unknowns: Vec::new(),
                proved_total_maps,
                elapsed: started.elapsed(),
                outcome: ProveOutcome::Error { message, span: None },
            };
        }
    };
    if let Some(reason) = abort.reason() {
        commit_cache(vc_cache.as_ref(), progress);
        return aborted_report(0, 0, Vec::new(), started, reason);
    }
    let mut pre_unknowns = Vec::new();
    for (g, st) in enc.guarantees_props.iter().zip(&guarantees_statuses) {
        if let GuaranteesEnvStatus::Unknown(reason) = st {
            pre_unknowns.push(UnknownObligation {
                kind: ObligationKind::InitProperty,
                label: format!("{} environment initial satisfiability", g.name),
                reason: reason.clone(),
                smt: None,
            });
        }
    }

    // 3. Build all proof obligations (with static frame/identity pruning).
    progress.phase(ProvePhase::Planning);
    let (tasks, statically_proved) = build_tasks(&enc, &proved_dom_fns, &guarantees_statuses);
    // Guarded initializers need an existential witness in addition to the
    // universal initiation VCs. An unconditional branch already witnesses
    // existence. Never turn a model with no obligations into a proof.
    let witness = options.check_vacuity
        && (!tasks.is_empty() || statically_proved > 0)
        && !enc.init_branches.iter().any(|b| b.guard == "true" && b.axioms.is_empty());
    let contract_witnesses = enc
        .function_contracts
        .iter()
        .filter(|(_, contract)| {
            options.check_vacuity && (contract.smt != "true" || !contract.axioms.is_empty())
        })
        .collect::<Vec<_>>();
    let queued = tasks.len() + usize::from(witness) + contract_witnesses.len();
    let total = queued + statically_proved + pre_unknowns.len();
    progress.planned(ObligationPlan { statically_proved, queued });

    // 4. Execute remaining obligations in parallel.
    let mut results = match solve_tasks(
        &enc,
        &assumptions,
        vc_cache.as_ref(),
        &tasks,
        options,
        progress,
        abort,
    ) {
        Ok(results) => results,
        Err(message) => {
            return ProveReport {
                obligations: total,
                proved: statically_proved,
                failed: 0,
                unknown: pre_unknowns.len(),
                unknowns: pre_unknowns,
                proved_total_maps,
                elapsed: started.elapsed(),
                outcome: ProveOutcome::Error { message, span: None },
            };
        }
    };

    // Existence is a separate query. The universal postcondition by
    // itself would be trivially true over an empty argument domain. A proof
    // aborted while the planned obligations ran never starts these.
    if abort.reason().is_none() {
        if !contract_witnesses.is_empty() {
            // Reuse the process across independent queries (one reset per
            // function), especially for projects with many refined types.
            let mut session = Session::start(options.solver, options.timeout, options.dump_smt);
            if let Ok(s) = session.as_mut() {
                s.set_abort(abort);
            }
            for (fid, contract) in contract_witnesses {
                if abort.reason().is_some() {
                    break;
                }
                let mut query = contract_prefix(contract);
                writeln!(query, "(assert {})", contract.smt);
                let label =
                    format!("{} admits arguments satisfying its preconditions", contract.name);
                let scope = progress.start(
                    ObligationId::new(results.len()),
                    ObligationKind::Vacuity,
                    &label,
                );
                let sat = session
                    .as_mut()
                    .map_err(|e| e.clone())
                    .and_then(|s| check_witness(s, &enc, &assumptions, &query));
                let result = abort_if_requested(
                    abort,
                    witness_result(
                        sat,
                        &label,
                        Some((&contract.name, enc.program.fns[fid.index()].span)),
                    ),
                );
                scope.finish(result.progress_outcome());
                results.push(result);
            }
        }
        if witness && abort.reason().is_none() {
            // Report this separately and after ordinary VCs so a disabled branch
            // never hides an earlier well-definedness failure.
            let label = "initial state satisfiability under the model assumptions";
            let scope =
                progress.start(ObligationId::new(results.len()), ObligationKind::Vacuity, label);
            let result = abort_if_requested(
                abort,
                witness_result(check_init_sat(&enc, &assumptions, options, abort), label, None),
            );
            scope.finish(result.progress_outcome());
            results.push(result);
        }
    }
    commit_cache(vc_cache.as_ref(), progress);

    let mut proved = statically_proved;
    let mut failures = Vec::new();
    let mut unknowns = pre_unknowns;
    let mut aborted: Option<AbortReason> = None;
    for res in results {
        match res {
            VcResult::Proved(_) => proved += 1,
            VcResult::Failed(f) => failures.push(f),
            VcResult::Unknown(u) => unknowns.push(u),
            VcResult::Aborted(reason) => aborted = aborted.or(Some(reason)),
            VcResult::Error(message) => {
                return ProveReport {
                    obligations: total,
                    proved,
                    failed: failures.len(),
                    unknown: unknowns.len(),
                    unknowns,
                    proved_total_maps,
                    elapsed: started.elapsed(),
                    outcome: ProveOutcome::Error { message, span: None },
                };
            }
        }
    }

    let failed = failures.len();
    let unknown = unknowns.len();
    let outcome = if !failures.is_empty() {
        ProveOutcome::Failed { failures }
    } else if let Some(reason) = aborted {
        ProveOutcome::Aborted { reason }
    } else if !unknowns.is_empty() {
        ProveOutcome::Unknown { unknowns: unknowns.clone() }
    } else {
        ProveOutcome::Proved
    };

    ProveReport {
        obligations: total,
        proved,
        failed,
        unknown,
        unknowns,
        proved_total_maps,
        elapsed: started.elapsed(),
        outcome,
    }
}

/// Runs every planned obligation in parallel, reusing one warm solver session per worker thread
/// (non-incremental `(reset)` per VC) and answering unchanged proved VCs from the BLAKE3 cache
/// without spawning a solver. Results are in plan order; `Err` means the worker pool could not
/// start.
/// Reclassifies a `VcResult` as [`VcResult::Aborted`] when the whole proof was aborted while
/// this obligation ran: a `Unknown("timeout")` caused by the whole-proof deadline or
/// cancellation is a typed abort, not an inconclusive obligation.
fn abort_if_requested(abort: &AbortState, result: VcResult) -> VcResult {
    let Some(reason) = abort.reason() else {
        return result;
    };
    match &result {
        // The native solver and the external watchdog both report an interrupted query as a
        // timeout; a query cut short by the whole-proof budget is a typed abort instead.
        VcResult::Unknown(u) if u.reason == "timeout" || u.reason == reason.to_string() => {
            VcResult::Aborted(reason)
        }
        VcResult::Error(_) => VcResult::Aborted(reason),
        _ => result,
    }
}

fn solve_tasks(
    enc: &Encoded<'_>,
    assumptions: &str,
    vc_cache: Option<&VcCache>,
    tasks: &[VcTask],
    options: &ProveOptions,
    progress: &ProveProgress,
    abort: &AbortState,
) -> Result<Vec<VcResult>, String> {
    let solve = |slot: &mut Option<Session>, (index, task): (usize, &VcTask)| {
        let scope = progress.start(ObligationId::new(index), task.kind, &task.label);
        let res = if let Some(reason) = abort.reason() {
            VcResult::Aborted(reason)
        } else if options.dump_smt {
            run_task_fresh(enc, assumptions, task, options, &scope, abort)
        } else {
            run_task_pooled(enc, assumptions, vc_cache, slot, task, options, &scope, abort)
        };
        scope.finish(res.progress_outcome());
        res
    };
    if cfg!(target_family = "wasm") {
        progress.phase(ProvePhase::Solving);
        let mut slot = None;
        return Ok(tasks.iter().enumerate().map(|item| solve(&mut slot, item)).collect());
    }
    // Every obligation is encoded and decoded on a worker, so the workers get the big stack
    // too (P1-AA); `num_threads(0)` is rayon's default count.
    let workers = if options.workers == 0 {
        options.solver.default_proof_workers(enc.program, 0)
    } else {
        options.workers
    };
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(workers)
        .stack_size(crate::stack::STACK_BYTES)
        .build()
        .map_err(|e| e.to_string())?;
    Ok(pool.install(|| {
        progress.phase(ProvePhase::Solving);
        tasks.par_iter().enumerate().map_init(|| None, solve).collect()
    }))
}

/// Persists this run's cache hits and newly proved VCs, if the cache is open.
fn commit_cache(vc_cache: Option<&VcCache>, progress: &ProveProgress) {
    if let Some(cache) = vc_cache {
        progress.phase(ProvePhase::CacheCommit);
        cache.commit();
    }
}

fn assumptions_smt(enc: &Encoded<'_>) -> String {
    let mut out = Source::default();
    for (_, a) in &enc.assumptions {
        writeln!(out, "(assert {a})");
    }
    out.into_string()
}

fn check_assumptions_sat(
    enc: &Encoded<'_>,
    options: &ProveOptions,
    abort: &AbortState,
) -> Result<CheckSat, String> {
    let mut session = Session::start(options.solver, options.timeout, options.dump_smt)?;
    session.set_abort(abort);
    let res = session
        .send(&enc.preamble)
        .and_then(|()| session.send(&assumptions_smt(enc)))
        .and_then(|()| session.check_sat());
    attach_transcript_on_err(res, &session)
}

fn witness_result(
    sat: Result<CheckSat, String>,
    label: &str,
    function: Option<(&str, Span)>,
) -> VcResult {
    let kind = ObligationKind::Vacuity;
    match sat {
        Ok(CheckSat::Sat) => VcResult::Proved(ProofSource::Solver),
        Ok(CheckSat::Unsat) => VcResult::Failed(Failure {
            kind,
            label: match function {
                Some((name, _)) => format!(
                    "{name} has no well-typed arguments satisfying its preconditions under the model assumptions (vacuous proof)"
                ),
                None => label.to_owned(),
            },
            action: None,
            target: function.map_or("init", |(name, _)| name).to_owned(),
            target_span: function.map(|(_, span)| span),
            cti: Cti { pre: None, post: None, decode_error: None },
            smt: None,
        }),
        Ok(CheckSat::Unknown(reason)) => VcResult::Unknown(UnknownObligation {
            kind,
            label: label.to_owned(),
            reason,
            smt: None,
        }),
        Err(message) => VcResult::Error(message),
    }
}

fn check_witness(
    session: &mut Session,
    enc: &Encoded<'_>,
    assumptions: &str,
    query: &str,
) -> Result<CheckSat, String> {
    // cvc5's default instantiation can refute a bad map but returns
    // incomplete when asked to construct one for a quantified witness.
    // Enable model-based quantifier instantiation only for these witnesses.
    let mbqi = session.solver() == Solver::Cvc5 && query.contains("(forall ");
    let sat = session
        .reset()
        .and_then(|()| if mbqi { session.send("(set-option :mbqi true)\n") } else { Ok(()) })
        .and_then(|()| session.send(&enc.preamble))
        .and_then(|()| session.send(assumptions))
        .and_then(|()| session.send(query))
        .and_then(|()| session.check_sat());
    let checked = crosscheck_abstract_unsat(enc, session, assumptions, query, sat, false);
    Ok(attach_transcript_on_err(checked, session)?.0)
}

/// Existential over branches and abstract parameters. The state is a total
/// expression once its well-definedness obligations have been discharged.
/// Do not assert the invariant here: it is a conclusion of initiation.
fn check_init_sat(
    enc: &Encoded<'_>,
    assumptions: &str,
    options: &ProveOptions,
    abort: &AbortState,
) -> Result<CheckSat, String> {
    let mut session = Session::start(options.solver, options.timeout, options.dump_smt)?;
    session.set_abort(abort);
    let mut result = CheckSat::Unsat;
    for branch in &enc.init_branches {
        if let Some(reason) = abort.reason() {
            return Ok(CheckSat::Unknown(reason.to_string()));
        }
        if branch.guard == "false" {
            continue;
        }
        match check_witness(&mut session, enc, assumptions, &branch_guard(branch))? {
            CheckSat::Sat => return Ok(CheckSat::Sat),
            CheckSat::Unsat => {}
            unknown @ CheckSat::Unknown(_) => result = unknown,
        }
    }
    Ok(result)
}

/// Proves which `State` map fields are inductively total on their key type.
fn prove_total_maps(
    enc: &Encoded<'_>,
    assumptions: &str,
    cache: Option<&VcCache>,
    options: &ProveOptions,
    abort: &AbortState,
) -> Result<(Vec<String>, Vec<String>), String> {
    if enc.total_map_candidates.is_empty() {
        return Ok((Vec::new(), Vec::new()));
    }
    let mut active: Vec<(usize, String, String)> = enc
        .total_map_candidates
        .iter()
        .map(|(fi, name, fn_name)| (*fi, fn_name.clone(), name.clone()))
        .collect();
    let state_def_id = enc.program.state.0 as usize;
    let num_fields = state_field_count(enc.program);
    let branch_writes: Vec<Option<u64>> = enc
        .next_branches
        .iter()
        .map(|b| written_fields(&b.next, state_def_id, num_fields))
        .collect();
    let state_ty = enc.state_ty.index();
    let typeok = |s: &str| {
        if enc.state_typeok { format!("(typeok_{state_ty} {s})") } else { "true".to_owned() }
    };

    // Quick fixpoint: keep only candidates preserved by both `init` and all `next` branches.
    // Lazily spawns one warm solver process with `(reset)` only on the first cache miss.
    let tot_timeout = if options.timeout.is_zero() {
        Duration::from_secs(2)
    } else {
        options.timeout.min(Duration::from_secs(2))
    };
    let mut session: Option<Session> = None;

    let mut check_unsat = |q: &str| -> Result<bool, String> {
        if abort.reason().is_some() {
            return Ok(false);
        }
        let key = cache.map(|c| c.key(q));
        if let (Some(c), Some(k)) = (cache, key)
            && c.is_proved(k)
        {
            return Ok(true);
        }
        if session.is_none() {
            let mut s = Session::start(options.solver, tot_timeout, options.dump_smt)?;
            s.set_abort(abort);
            session = Some(s);
        }
        let s = session.as_mut().expect("session initialized");
        s.reset()?;
        let sat = s
            .send(&enc.preamble)
            .and_then(|()| s.send(assumptions))
            .and_then(|()| s.send(q))
            .and_then(|()| s.check_sat());
        let (sat, _) = attach_transcript_on_err(
            crosscheck_abstract_unsat(enc, s, assumptions, q, sat, false),
            s,
        )?;
        if sat == CheckSat::Unsat {
            if let (Some(c), Some(k)) = (cache, key) {
                c.record_proved(k);
            }
            Ok(true)
        } else {
            Ok(false)
        }
    };

    loop {
        if abort.reason().is_some() {
            break;
        }
        let mut keep = Vec::with_capacity(active.len());
        let mut dropped = false;
        for (field_idx, fn_name, field_name) in &active {
            if abort.reason().is_some() {
                break;
            }
            // 1. Check `Init => fn_name(s_next)` for every init branch.
            let mut ok = true;
            for b in &enc.init_branches {
                let mut q = Source::default();
                for sk in &b.skolems {
                    sk.declare(&mut q);
                }
                for ax in &b.axioms {
                    writeln!(q, "(assert {ax})");
                }
                writeln!(q, "(assert {})", b.guard);
                writeln!(q, "(declare-const s_next {})", enc.state_sort);
                writeln!(
                    q,
                    "(assert {})",
                    enc.branch_state_eq("s_next", &b.next, b.next_fields.as_deref())
                );
                writeln!(q, "(assert (not ({fn_name} s_next)))");
                if !check_unsat(&q)? {
                    ok = false;
                    break;
                }
            }
            if !ok {
                dropped = true;
                continue;
            }
            // 2. Check `TypeOK(s_cur) /\ all active(s_cur) /\ Next => fn_name(s_next)`,
            //    skipping branches that leave `field_idx` syntactically unchanged.
            for (b, writes) in enc.next_branches.iter().zip(&branch_writes) {
                if let Some(w) = writes
                    && *field_idx < 64
                    && (w & (1u64 << *field_idx)) == 0
                {
                    continue;
                }
                let mut q = Source::default();
                writeln!(q, "(declare-const s_cur {})", enc.state_sort);
                if enc.state_typeok {
                    writeln!(q, "(assert {})", typeok("s_cur"));
                }
                for (_, afn, _) in &active {
                    writeln!(q, "(assert ({afn} s_cur))");
                }
                for sk in &b.skolems {
                    sk.declare(&mut q);
                }
                for ax in &b.axioms {
                    writeln!(q, "(assert {ax})");
                }
                writeln!(q, "(assert {})", b.guard);
                writeln!(q, "(declare-const s_next {})", enc.state_sort);
                writeln!(
                    q,
                    "(assert {})",
                    enc.branch_state_eq("s_next", &b.next, b.next_fields.as_deref())
                );
                writeln!(q, "(assert (not ({fn_name} s_next)))");
                if !check_unsat(&q)? {
                    ok = false;
                    break;
                }
            }
            if ok {
                keep.push((*field_idx, fn_name.clone(), field_name.clone()));
            } else {
                dropped = true;
            }
        }
        active = keep;
        if !dropped || active.is_empty() {
            break;
        }
    }

    let fns = active.iter().map(|(_, f, _)| f.clone()).collect();
    let mut names = Vec::new();
    for (_, _, n) in active {
        if !names.contains(&n) {
            names.push(n);
        }
    }
    Ok((fns, names))
}

fn wd_fast_bodies(
    no_wd_prefix: Option<&str>,
    full_prefix: &str,
    goal: &str,
    simple_goal: Option<&str>,
) -> Vec<String> {
    let mut out = Vec::new();
    match (no_wd_prefix, simple_goal) {
        (Some(p), Some(s)) => {
            out.push(format!("{p}(assert (not {s}))\n"));
            out.push(format!("{p}(assert (not {goal}))\n"));
        }
        (Some(p), None) => {
            out.push(format!("{p}(assert (not {goal}))\n"));
        }
        (None, Some(s)) => {
            out.push(format!("{full_prefix}(assert (not {s}))\n"));
        }
        (None, None) => {}
    }
    out
}

/// Only the program preamble and model assumptions precede this prefix.
/// In particular, no state invariant restricts a pure function's arguments.
fn contract_prefix(contract: &NamedPred) -> Source {
    let mut prefix = Source::default();
    for sk in &contract.skolems {
        sk.declare(&mut prefix);
    }
    for ax in &contract.axioms {
        writeln!(prefix, "(assert {ax})");
    }
    prefix
}

fn build_contract_tasks(f: &spock_ir::Function, contract: &NamedPred, tasks: &mut Vec<VcTask>) {
    let prefix = contract_prefix(contract);
    // The first skolems are the (ordered) parameter symbols. Local witnesses
    // introduced by the body do not belong in the reported counterexample.
    let args = f.locals[..f.params as usize]
        .iter()
        .zip(&contract.skolems)
        .map(|(local, symbol)| (local.name.clone(), local.ty, symbol.name.clone()))
        .collect::<Vec<_>>();
    let mut push = |reason: &str, goal: &str, uncertain_order, target_span| {
        tasks.push(VcTask {
            kind: ObligationKind::WellDefined,
            label: format!("function {} / {reason}", contract.name),
            target: reason.to_owned(),
            target_span,
            action: None,
            fast_bodies: Vec::new(),
            body: format!("{prefix}(assert (not {goal}))\n"),
            has_pre: false,
            has_post: false,
            step_args: args.clone(),
            uncertain_order,
        });
    };
    for goal in &contract.choose_defined {
        push("choose witness", goal, false, Some(f.span));
    }
    for ev in &contract.eval_checks {
        push(&ev.reason, &ev.smt, ev.uncertain_order, ev.span);
    }
}

fn build_tasks(
    enc: &Encoded<'_>,
    proved_dom_fns: &[String],
    guarantees_statuses: &[GuaranteesEnvStatus],
) -> (Vec<VcTask>, usize) {
    let mut tasks = Vec::new();
    for (fid, contract) in &enc.function_contracts {
        build_contract_tasks(&enc.program.fns[fid.index()], contract, &mut tasks);
    }
    let mut statically_proved = 0usize;
    let state_def_id = enc.program.state.0 as usize;
    let num_fields = state_field_count(enc.program);
    let state_ty = enc.state_ty.index();
    let typeok_call = |var: &str| format!("(typeok_{state_ty} {var})");
    let ind_reads: Vec<Option<u64>> =
        enc.inductive.iter().map(|ind| read_fields(ind, state_def_id, num_fields)).collect();
    let proved_dom_set: rustc_hash::FxHashSet<&str> =
        proved_dom_fns.iter().map(String::as_str).collect();
    let ev_proved_total = |ev: &crate::encode::EvalCheck| {
        ev.map_dom_fn.as_deref().is_some_and(|d| proved_dom_set.contains(d))
    };

    // Pre-state assumptions for consecution and implication: `TypeOK(s_cur) /\ doms(s_cur) /\ Ind(s_cur)`.
    // `pre_block_with_wd` additionally assumes `wd(Ind)(s_cur)` and is used only for the
    // inductive `wd(Ind)(s_next)` and separate `wd(Inv)(s_cur)` tasks so heavy short-circuit
    // quantifiers do not pollute unrelated `TypeOK`/invariant/refinement queries.
    let mut pre_block = Source::default();
    writeln!(pre_block, "(declare-const s_cur {})", enc.state_sort);
    if enc.state_typeok {
        writeln!(pre_block, "(assert {})", typeok_call("s_cur"));
    }
    for d in proved_dom_fns {
        writeln!(pre_block, "(assert ({d} s_cur))");
    }
    let mut pre_wd_asserts = Source::default();
    for ind in &enc.inductive {
        for sk in &ind.skolems {
            sk.declare(&mut pre_block);
        }
        for ax in &ind.axioms {
            writeln!(pre_block, "(assert {ax})");
        }
        for ev in &ind.eval_checks {
            if !ev.uncertain_order && !ev_proved_total(ev) {
                writeln!(pre_wd_asserts, "(assert {})", ev.smt);
            }
        }
        for ch in &ind.choose_defined {
            writeln!(pre_wd_asserts, "(assert {ch})");
        }
        writeln!(pre_block, "(assert {})", ind.smt);
    }
    let pre_block_with_wd = format!("{pre_block}{pre_wd_asserts}");

    // Rename `s_cur` -> `s_next` in state predicates when asserting the negated post-state goal.
    let at_next = |pred: &NamedPred| -> (
        Vec<Skolem>,
        Vec<String>,
        String,
        Vec<String>,
        Vec<crate::encode::EvalCheck>,
    ) {
        let rename = |s: &str| replace_ident(s, "s_cur", "s_next");
        let skolems = pred
            .skolems
            .iter()
            .map(|sk| Skolem {
                name: format!("{}_post", sk.name),
                args: sk.args.clone(),
                ret: sk.ret.clone(),
            })
            .collect::<Vec<_>>();
        let mut smt = rename(&pred.smt);
        let mut axioms: Vec<String> = pred.axioms.iter().map(|a| rename(a)).collect();
        let mut choose_defined: Vec<String> =
            pred.choose_defined.iter().map(|c| rename(c)).collect();
        let mut eval_checks: Vec<crate::encode::EvalCheck> = pred
            .eval_checks
            .iter()
            .map(|ev| crate::encode::EvalCheck {
                contract: ev.contract,
                reason: ev.reason.clone(),
                smt: rename(&ev.smt),
                simple_smt: ev.simple_smt.as_deref().map(rename),
                span: ev.span,
                uncertain_order: ev.uncertain_order,
                map_dom_fn: ev.map_dom_fn.clone(),
            })
            .collect();
        for sk in &pred.skolems {
            let new = format!("{}_post", sk.name);
            smt = replace_ident(&smt, &sk.name, &new);
            for ax in &mut axioms {
                *ax = replace_ident(ax, &sk.name, &new);
            }
            for ch in &mut choose_defined {
                *ch = replace_ident(ch, &sk.name, &new);
            }
            for ev in &mut eval_checks {
                ev.smt = replace_ident(&ev.smt, &sk.name, &new);
                if let Some(s) = &mut ev.simple_smt {
                    *s = replace_ident(s, &sk.name, &new);
                }
            }
        }
        (skolems, axioms, smt, choose_defined, eval_checks)
    };

    // 1. Initiation: for each `init` branch, check choose witnesses, TypeOK, each inductive
    //    conjunct, and initial_props.
    for (bi, b) in enc.init_branches.iter().enumerate() {
        let branch_name = format!("{}#{}", enc.program.actions[b.action.index()].name, bi + 1);
        let init_prefix = branch_smt(enc, b, false);

        if !b.choose_defined.is_empty() || !b.eval_checks.is_empty() {
            let mut eval_prefix = Source::default();
            for sk in &b.skolems {
                sk.declare(&mut eval_prefix);
            }
            for ax in &b.axioms {
                writeln!(eval_prefix, "(assert {ax})");
            }
            if !b.choose_defined.is_empty() {
                let mut body = eval_prefix.clone();
                writeln!(body, "(assert (not {}))", crate::encode::smt_and(&b.choose_defined));
                tasks.push(VcTask {
                    kind: ObligationKind::WellDefined,
                    label: format!("{branch_name} satisfies choose witness"),
                    action: Some(b.action),
                    target: "choose witness".to_owned(),
                    target_span: None,
                    fast_bodies: Vec::new(),
                    body: body.into_string(),
                    has_pre: false,
                    has_post: false,
                    step_args: b.args.clone(),
                    uncertain_order: false,
                });
            }
            for ev in &b.eval_checks {
                if ev_proved_total(ev) {
                    statically_proved += 1;
                    continue;
                }
                let fast_bodies =
                    wd_fast_bodies(None, &eval_prefix, &ev.smt, ev.simple_smt.as_deref());
                let mut body = eval_prefix.clone();
                writeln!(body, "(assert (not {}))", ev.smt);
                tasks.push(VcTask {
                    kind: ObligationKind::WellDefined,
                    label: format!("{branch_name} evaluation well-defined: {}", ev.reason),
                    action: Some(b.action),
                    target: ev.reason.clone(),
                    target_span: ev.span,
                    fast_bodies,
                    body: body.into_string(),
                    has_pre: false,
                    has_post: false,
                    step_args: b.args.clone(),
                    uncertain_order: ev.uncertain_order,
                });
            }
        }

        if enc.state_typeok {
            let mut body = Source::from(init_prefix.clone());
            writeln!(body, "(assert (not {}))", typeok_call("s_next"));
            tasks.push(VcTask {
                kind: ObligationKind::InitType,
                label: format!("{branch_name} satisfies State types"),
                action: Some(b.action),
                target: "State types".to_owned(),
                target_span: None,
                fast_bodies: Vec::new(),
                body: body.into_string(),
                has_pre: false,
                has_post: true,
                step_args: b.args.clone(),
                uncertain_order: false,
            });
        }
        for ind in &enc.inductive {
            let (sk, ax, post_smt, post_choose, post_evals) = at_next(ind);
            let mut prefix = Source::from(init_prefix.clone());
            for s in &sk {
                s.declare(&mut prefix);
            }
            for a in ax {
                writeln!(prefix, "(assert {a})");
            }
            if !post_choose.is_empty() {
                let mut body = prefix.clone();
                writeln!(body, "(assert (not {}))", crate::encode::smt_and(&post_choose));
                tasks.push(VcTask {
                    kind: ObligationKind::WellDefined,
                    label: format!("{branch_name} / {} satisfies choose witness", ind.name),
                    action: Some(b.action),
                    target: ind.name.clone(),
                    target_span: None,
                    fast_bodies: Vec::new(),
                    body: body.into_string(),
                    has_pre: false,
                    has_post: true,
                    step_args: b.args.clone(),
                    uncertain_order: false,
                });
            }
            for ev in &post_evals {
                if ev_proved_total(ev) {
                    statically_proved += 1;
                    continue;
                }
                let fast_bodies = wd_fast_bodies(None, &prefix, &ev.smt, ev.simple_smt.as_deref());
                let mut body = prefix.clone();
                writeln!(body, "(assert (not {}))", ev.smt);
                tasks.push(VcTask {
                    kind: ObligationKind::WellDefined,
                    label: format!(
                        "{branch_name} / {} evaluation well-defined: {}",
                        ind.name, ev.reason
                    ),
                    action: Some(b.action),
                    target: ev.target(&ind.name),
                    target_span: ev.span,
                    fast_bodies,
                    body: body.into_string(),
                    has_pre: false,
                    has_post: true,
                    step_args: b.args.clone(),
                    uncertain_order: ev.uncertain_order,
                });
            }
            let mut body = prefix;
            writeln!(body, "(assert (not {post_smt}))");
            tasks.push(VcTask {
                kind: ObligationKind::InitInductive,
                label: format!("{branch_name} establishes {}", ind.name),
                action: Some(b.action),
                target: ind.name.clone(),
                target_span: None,
                fast_bodies: Vec::new(),
                body: body.into_string(),
                has_pre: false,
                has_post: true,
                step_args: b.args.clone(),
                uncertain_order: false,
            });
        }
        for prop in &enc.initial_props {
            let (sk, ax, post_smt, post_choose, post_evals) = at_next(prop);
            let mut prefix = Source::from(init_prefix.clone());
            for s in &sk {
                s.declare(&mut prefix);
            }
            for a in ax {
                writeln!(prefix, "(assert {a})");
            }
            if !post_choose.is_empty() {
                let mut body = prefix.clone();
                writeln!(body, "(assert (not {}))", crate::encode::smt_and(&post_choose));
                tasks.push(VcTask {
                    kind: ObligationKind::WellDefined,
                    label: format!("{branch_name} / {} satisfies choose witness", prop.name),
                    action: Some(b.action),
                    target: prop.name.clone(),
                    target_span: None,
                    fast_bodies: Vec::new(),
                    body: body.into_string(),
                    has_pre: false,
                    has_post: true,
                    step_args: b.args.clone(),
                    uncertain_order: false,
                });
            }
            for ev in &post_evals {
                if ev_proved_total(ev) {
                    statically_proved += 1;
                    continue;
                }
                let fast_bodies = wd_fast_bodies(None, &prefix, &ev.smt, ev.simple_smt.as_deref());
                let mut body = prefix.clone();
                writeln!(body, "(assert (not {}))", ev.smt);
                tasks.push(VcTask {
                    kind: ObligationKind::WellDefined,
                    label: format!(
                        "{branch_name} / {} evaluation well-defined: {}",
                        prop.name, ev.reason
                    ),
                    action: Some(b.action),
                    target: ev.target(&prop.name),
                    target_span: ev.span,
                    fast_bodies,
                    body: body.into_string(),
                    has_pre: false,
                    has_post: true,
                    step_args: b.args.clone(),
                    uncertain_order: ev.uncertain_order,
                });
            }
            let mut body = prefix;
            writeln!(body, "(assert (not {post_smt}))");
            tasks.push(VcTask {
                kind: ObligationKind::InitProperty,
                label: format!("{branch_name} satisfies {}", prop.name),
                action: Some(b.action),
                target: prop.name.clone(),
                target_span: None,
                fast_bodies: Vec::new(),
                body: body.into_string(),
                has_pre: false,
                has_post: true,
                step_args: b.args.clone(),
                uncertain_order: false,
            });
        }
    }

    // 2. Consecution: for each `next` branch, check choose witnesses, per-field TypeOK, each
    //    inductive conjunct, and step_properties, statically pruning obligations untouched by the
    //    branch's write set.
    let has_pre_wd = !pre_wd_asserts.is_empty();
    for b in &enc.next_branches {
        let act_name = &enc.program.actions[b.action.index()].name;
        let writes = written_fields(&b.next, state_def_id, num_fields);
        let is_stutter = writes == Some(0);
        let branch_str = branch_smt(enc, b, true);
        let step_prefix = format!("{pre_block}{branch_str}");
        let step_prefix_with_wd = if has_pre_wd {
            format!("{pre_block_with_wd}{branch_str}")
        } else {
            step_prefix.clone()
        };

        if !b.choose_defined.is_empty() || !b.eval_checks.is_empty() {
            let mut eval_prefix_no_wd = pre_block.clone();
            let mut eval_prefix = Source::from(pre_block_with_wd.clone());
            for sk in &b.skolems {
                sk.declare(&mut eval_prefix_no_wd);
                sk.declare(&mut eval_prefix);
            }
            for ax in &b.axioms {
                writeln!(eval_prefix_no_wd, "(assert {ax})");
                writeln!(eval_prefix, "(assert {ax})");
            }
            if !b.choose_defined.is_empty() {
                let goal = crate::encode::smt_and(&b.choose_defined);
                let fast_bodies = wd_fast_bodies(
                    has_pre_wd.then_some(eval_prefix_no_wd.as_str()),
                    &eval_prefix,
                    &goal,
                    None,
                );
                let mut body = eval_prefix.clone();
                writeln!(body, "(assert (not {goal}))");
                tasks.push(VcTask {
                    kind: ObligationKind::WellDefined,
                    label: format!("{act_name} satisfies choose witness"),
                    action: Some(b.action),
                    target: "choose witness".to_owned(),
                    target_span: None,
                    fast_bodies,
                    body: body.into_string(),
                    has_pre: true,
                    has_post: false,
                    step_args: b.args.clone(),
                    uncertain_order: false,
                });
            }
            for ev in &b.eval_checks {
                if ev_proved_total(ev) {
                    statically_proved += 1;
                    continue;
                }
                let fast_bodies = wd_fast_bodies(
                    has_pre_wd.then_some(eval_prefix_no_wd.as_str()),
                    &eval_prefix,
                    &ev.smt,
                    ev.simple_smt.as_deref(),
                );
                let mut body = eval_prefix.clone();
                writeln!(body, "(assert (not {}))", ev.smt);
                tasks.push(VcTask {
                    kind: ObligationKind::WellDefined,
                    label: format!("{act_name} evaluation well-defined: {}", ev.reason),
                    action: Some(b.action),
                    target: ev.reason.clone(),
                    target_span: ev.span,
                    fast_bodies,
                    body: body.into_string(),
                    has_pre: true,
                    has_post: false,
                    step_args: b.args.clone(),
                    uncertain_order: ev.uncertain_order,
                });
            }
        }

        if enc.state_typeok {
            if !enc.state_field_typeoks.is_empty() {
                for &(fi, ref _fname, ref typeok_fn) in &enc.state_field_typeoks {
                    if is_stutter || writes.is_some_and(|w| (w & (1u64 << fi)) == 0) {
                        statically_proved += 1;
                        continue;
                    }
                    let mut body = Source::from(step_prefix.clone());
                    writeln!(body, "(assert (not ({typeok_fn} (T_{state_def_id}_f{fi} s_next))))");
                    tasks.push(VcTask {
                        kind: ObligationKind::StepType,
                        label: format!("{act_name} preserves State types"),
                        action: Some(b.action),
                        target: "State types".to_owned(),
                        target_span: None,
                        fast_bodies: Vec::new(),
                        body: body.into_string(),
                        has_pre: true,
                        has_post: true,
                        step_args: b.args.clone(),
                        uncertain_order: false,
                    });
                }
            } else if is_stutter {
                statically_proved += 1;
            } else {
                let mut body = Source::from(step_prefix.clone());
                writeln!(body, "(assert (not {}))", typeok_call("s_next"));
                tasks.push(VcTask {
                    kind: ObligationKind::StepType,
                    label: format!("{act_name} preserves State types"),
                    action: Some(b.action),
                    target: "State types".to_owned(),
                    target_span: None,
                    fast_bodies: Vec::new(),
                    body: body.into_string(),
                    has_pre: true,
                    has_post: true,
                    step_args: b.args.clone(),
                    uncertain_order: false,
                });
            }
        }
        for (ind, reads) in enc.inductive.iter().zip(&ind_reads) {
            if is_stutter || matches!((writes, *reads), (Some(w), Some(r)) if (w & r) == 0) {
                statically_proved += 1;
                continue;
            }
            let (sk, ax, post_smt, post_choose, post_evals) = at_next(ind);
            let mut prefix = Source::from(step_prefix.clone());
            let mut wd_prefix = Source::from(step_prefix_with_wd.clone());
            for s in &sk {
                s.declare(&mut prefix);
                s.declare(&mut wd_prefix);
            }
            for a in ax {
                writeln!(prefix, "(assert {a})");
                writeln!(wd_prefix, "(assert {a})");
            }
            if !post_choose.is_empty() {
                let goal = crate::encode::smt_and(&post_choose);
                let fast_bodies =
                    wd_fast_bodies(has_pre_wd.then_some(prefix.as_str()), &wd_prefix, &goal, None);
                let mut body = wd_prefix.clone();
                writeln!(body, "(assert (not {goal}))");
                tasks.push(VcTask {
                    kind: ObligationKind::WellDefined,
                    label: format!("{act_name} / {} satisfies choose witness", ind.name),
                    action: Some(b.action),
                    target: ind.name.clone(),
                    target_span: None,
                    fast_bodies,
                    body: body.into_string(),
                    has_pre: true,
                    has_post: true,
                    step_args: b.args.clone(),
                    uncertain_order: false,
                });
            }
            for ev in &post_evals {
                if ev_proved_total(ev) {
                    statically_proved += 1;
                    continue;
                }
                let fast_bodies = wd_fast_bodies(
                    has_pre_wd.then_some(prefix.as_str()),
                    &wd_prefix,
                    &ev.smt,
                    ev.simple_smt.as_deref(),
                );
                let mut body = wd_prefix.clone();
                writeln!(body, "(assert (not {}))", ev.smt);
                tasks.push(VcTask {
                    kind: ObligationKind::WellDefined,
                    label: format!(
                        "{act_name} / {} evaluation well-defined: {}",
                        ind.name, ev.reason
                    ),
                    action: Some(b.action),
                    target: ev.target(&ind.name),
                    target_span: ev.span,
                    fast_bodies,
                    body: body.into_string(),
                    has_pre: true,
                    has_post: true,
                    step_args: b.args.clone(),
                    uncertain_order: ev.uncertain_order,
                });
            }
            let mut body = prefix;
            writeln!(body, "(assert (not {post_smt}))");
            tasks.push(VcTask {
                kind: ObligationKind::StepInductive,
                label: format!("{act_name} preserves {}", ind.name),
                action: Some(b.action),
                target: ind.name.clone(),
                target_span: None,
                fast_bodies: Vec::new(),
                body: body.into_string(),
                has_pre: true,
                has_post: true,
                step_args: b.args.clone(),
                uncertain_order: false,
            });
        }
        for sp in &enc.step_properties {
            if is_stutter {
                statically_proved += 1;
                continue;
            }
            let mut body = Source::from(step_prefix.clone());
            for sk in &sp.skolems {
                sk.declare(&mut body);
            }
            for a in &sp.axioms {
                writeln!(body, "(assert {a})");
            }
            // Stuttering steps (`s_cur == s_next`) satisfy every step property `[][P]_vars`.
            writeln!(body, "(assert (not (= s_cur s_next)))");
            writeln!(body, "(assert (not {}))", sp.smt);
            tasks.push(VcTask {
                kind: ObligationKind::StepProperty,
                label: format!("{act_name} satisfies {}", sp.name),
                action: Some(b.action),
                target: sp.name.clone(),
                target_span: None,
                fast_bodies: Vec::new(),
                body: body.into_string(),
                has_pre: true,
                has_post: true,
                step_args: b.args.clone(),
                uncertain_order: false,
            });
        }
    }

    // 3. Implication: `Ind(s_cur) => Inv(s_cur)` for every invariant not already identical to Ind.
    let ind_from_invariants = enc.program.model.inductive.is_empty();
    for inv in &enc.invariants {
        if (ind_from_invariants
            && enc
                .program
                .model
                .invariants
                .iter()
                .any(|&fid| enc.program.fns[fid.index()].name == inv.name))
            || (inv.skolems.is_empty()
                && inv.axioms.is_empty()
                && enc.inductive.iter().any(|ind| {
                    ind.skolems.is_empty() && ind.axioms.is_empty() && ind.smt == inv.smt
                }))
        {
            statically_proved += 1;
            continue;
        }
        let mut body = pre_block.clone();
        for sk in &inv.skolems {
            sk.declare(&mut body);
        }
        for a in &inv.axioms {
            writeln!(body, "(assert {a})");
        }
        writeln!(body, "(assert (not {}))", inv.smt);
        tasks.push(VcTask {
            kind: ObligationKind::SafetyInvariant,
            label: format!("inductive implies {}", inv.name),
            action: None,
            target: inv.name.clone(),
            target_span: None,
            fast_bodies: Vec::new(),
            body: body.into_string(),
            has_pre: true,
            has_post: false,
            step_args: Vec::new(),
            uncertain_order: false,
        });
    }

    // 4. Non-inductive predicate evaluation well-definedness:
    //    - `enc.inductive` well-definedness is proved inductively at initiation & consecution
    //      above (and assumed in `pre_block`, matching `spock check` where a state that errors
    //      evaluating an invariant cannot satisfy it).
    //    - Separate `invariants` are checked under `Ind(s_cur) /\ wd(Ind)(s_cur)` here.
    //    - `step_properties` are checked under each `next` branch.
    for inv in &enc.invariants {
        if (inv.eval_checks.is_empty() && inv.choose_defined.is_empty())
            || (ind_from_invariants
                && enc
                    .program
                    .model
                    .invariants
                    .iter()
                    .any(|&fid| enc.program.fns[fid.index()].name == inv.name))
            || (inv.skolems.is_empty()
                && inv.axioms.is_empty()
                && enc.inductive.iter().any(|ind| {
                    // Equal return values do not imply equal evaluation
                    // obligations. Only reuse the same function's checks.
                    ind.name == inv.name
                        && ind.skolems.is_empty()
                        && ind.axioms.is_empty()
                        && ind.smt == inv.smt
                }))
        {
            continue;
        }
        let mut prefix_no_wd = pre_block.clone();
        let mut prefix = Source::from(pre_block_with_wd.clone());
        for sk in &inv.skolems {
            sk.declare(&mut prefix_no_wd);
            sk.declare(&mut prefix);
        }
        for a in &inv.axioms {
            writeln!(prefix_no_wd, "(assert {a})");
            writeln!(prefix, "(assert {a})");
        }
        if !inv.choose_defined.is_empty() {
            let goal = crate::encode::smt_and(&inv.choose_defined);
            let fast_bodies =
                wd_fast_bodies(has_pre_wd.then_some(prefix_no_wd.as_str()), &prefix, &goal, None);
            let mut body = prefix.clone();
            writeln!(body, "(assert (not {goal}))");
            tasks.push(VcTask {
                kind: ObligationKind::WellDefined,
                label: format!("{} satisfies choose witness", inv.name),
                action: None,
                target: inv.name.clone(),
                target_span: None,
                fast_bodies,
                body: body.into_string(),
                has_pre: true,
                has_post: false,
                step_args: Vec::new(),
                uncertain_order: false,
            });
        }
        for ev in &inv.eval_checks {
            if ev_proved_total(ev) {
                statically_proved += 1;
                continue;
            }
            let fast_bodies = wd_fast_bodies(
                has_pre_wd.then_some(prefix_no_wd.as_str()),
                &prefix,
                &ev.smt,
                ev.simple_smt.as_deref(),
            );
            let mut body = prefix.clone();
            writeln!(body, "(assert (not {}))", ev.smt);
            tasks.push(VcTask {
                kind: ObligationKind::WellDefined,
                label: format!("{} evaluation well-defined: {}", inv.name, ev.reason),
                action: None,
                target: ev.target(&inv.name),
                target_span: ev.span,
                fast_bodies,
                body: body.into_string(),
                has_pre: true,
                has_post: false,
                step_args: Vec::new(),
                uncertain_order: ev.uncertain_order,
            });
        }
    }
    for sp in &enc.step_properties {
        if sp.eval_checks.is_empty() && sp.choose_defined.is_empty() {
            continue;
        }
        for b in &enc.next_branches {
            let act_name = &enc.program.actions[b.action.index()].name;
            let branch_str = branch_smt(enc, b, true);
            let mut prefix_no_wd = Source::from(format!("{pre_block}{branch_str}"));
            let mut prefix = Source::from(format!("{pre_block_with_wd}{branch_str}"));
            for sk in &sp.skolems {
                sk.declare(&mut prefix_no_wd);
                sk.declare(&mut prefix);
            }
            for a in &sp.axioms {
                writeln!(prefix_no_wd, "(assert {a})");
                writeln!(prefix, "(assert {a})");
            }
            writeln!(prefix_no_wd, "(assert (not (= s_cur s_next)))");
            writeln!(prefix, "(assert (not (= s_cur s_next)))");
            if !sp.choose_defined.is_empty() {
                let goal = crate::encode::smt_and(&sp.choose_defined);
                let fast_bodies = wd_fast_bodies(
                    has_pre_wd.then_some(prefix_no_wd.as_str()),
                    &prefix,
                    &goal,
                    None,
                );
                let mut body = prefix.clone();
                writeln!(body, "(assert (not {goal}))");
                tasks.push(VcTask {
                    kind: ObligationKind::WellDefined,
                    label: format!("{act_name} / {} satisfies choose witness", sp.name),
                    action: Some(b.action),
                    target: sp.name.clone(),
                    target_span: None,
                    fast_bodies,
                    body: body.into_string(),
                    has_pre: true,
                    has_post: true,
                    step_args: b.args.clone(),
                    uncertain_order: false,
                });
            }
            for ev in &sp.eval_checks {
                if ev_proved_total(ev) {
                    statically_proved += 1;
                    continue;
                }
                let fast_bodies = wd_fast_bodies(
                    has_pre_wd.then_some(prefix_no_wd.as_str()),
                    &prefix,
                    &ev.smt,
                    ev.simple_smt.as_deref(),
                );
                let mut body = prefix.clone();
                writeln!(body, "(assert (not {}))", ev.smt);
                tasks.push(VcTask {
                    kind: ObligationKind::WellDefined,
                    label: format!(
                        "{act_name} / {} evaluation well-defined: {}",
                        sp.name, ev.reason
                    ),
                    action: Some(b.action),
                    target: ev.target(&sp.name),
                    target_span: ev.span,
                    fast_bodies,
                    body: body.into_string(),
                    has_pre: true,
                    has_post: true,
                    step_args: b.args.clone(),
                    uncertain_order: ev.uncertain_order,
                });
            }
        }
    }
    for c in &enc.constraints {
        if c.eval_checks.is_empty() && c.choose_defined.is_empty() {
            continue;
        }
        let mut prefix_no_wd = pre_block.clone();
        let mut prefix = Source::from(pre_block_with_wd.clone());
        for sk in &c.skolems {
            sk.declare(&mut prefix_no_wd);
            sk.declare(&mut prefix);
        }
        for a in &c.axioms {
            writeln!(prefix_no_wd, "(assert {a})");
            writeln!(prefix, "(assert {a})");
        }
        if !c.choose_defined.is_empty() {
            let goal = crate::encode::smt_and(&c.choose_defined);
            let fast_bodies =
                wd_fast_bodies(has_pre_wd.then_some(prefix_no_wd.as_str()), &prefix, &goal, None);
            let mut body = prefix.clone();
            writeln!(body, "(assert (not {goal}))");
            tasks.push(VcTask {
                kind: ObligationKind::WellDefined,
                label: format!("{} satisfies choose witness", c.name),
                action: None,
                target: c.name.clone(),
                target_span: None,
                fast_bodies,
                body: body.into_string(),
                has_pre: true,
                has_post: false,
                step_args: Vec::new(),
                uncertain_order: false,
            });
        }
        for ev in &c.eval_checks {
            if ev_proved_total(ev) {
                statically_proved += 1;
                continue;
            }
            let fast_bodies = wd_fast_bodies(
                has_pre_wd.then_some(prefix_no_wd.as_str()),
                &prefix,
                &ev.smt,
                ev.simple_smt.as_deref(),
            );
            let mut body = prefix.clone();
            writeln!(body, "(assert (not {}))", ev.smt);
            tasks.push(VcTask {
                kind: ObligationKind::WellDefined,
                label: format!("{} evaluation well-defined: {}", c.name, ev.reason),
                action: None,
                target: ev.target(&c.name),
                target_span: ev.span,
                fast_bodies,
                body: body.into_string(),
                has_pre: true,
                has_post: false,
                step_args: Vec::new(),
                uncertain_order: ev.uncertain_order,
            });
        }
    }
    for sc in &enc.step_constraints {
        if sc.eval_checks.is_empty() && sc.choose_defined.is_empty() {
            continue;
        }
        for b in &enc.next_branches {
            let act_name = &enc.program.actions[b.action.index()].name;
            let branch_str = branch_smt(enc, b, true);
            let mut prefix_no_wd = Source::from(format!("{pre_block}{branch_str}"));
            let mut prefix = Source::from(format!("{pre_block_with_wd}{branch_str}"));
            for sk in &sc.skolems {
                sk.declare(&mut prefix_no_wd);
                sk.declare(&mut prefix);
            }
            for a in &sc.axioms {
                writeln!(prefix_no_wd, "(assert {a})");
                writeln!(prefix, "(assert {a})");
            }
            if !sc.choose_defined.is_empty() {
                let goal = crate::encode::smt_and(&sc.choose_defined);
                let fast_bodies = wd_fast_bodies(
                    has_pre_wd.then_some(prefix_no_wd.as_str()),
                    &prefix,
                    &goal,
                    None,
                );
                let mut body = prefix.clone();
                writeln!(body, "(assert (not {goal}))");
                tasks.push(VcTask {
                    kind: ObligationKind::WellDefined,
                    label: format!("{act_name} / {} satisfies choose witness", sc.name),
                    action: Some(b.action),
                    target: sc.name.clone(),
                    target_span: None,
                    fast_bodies,
                    body: body.into_string(),
                    has_pre: true,
                    has_post: true,
                    step_args: b.args.clone(),
                    uncertain_order: false,
                });
            }
            for ev in &sc.eval_checks {
                if ev_proved_total(ev) {
                    statically_proved += 1;
                    continue;
                }
                let fast_bodies = wd_fast_bodies(
                    has_pre_wd.then_some(prefix_no_wd.as_str()),
                    &prefix,
                    &ev.smt,
                    ev.simple_smt.as_deref(),
                );
                let mut body = prefix.clone();
                writeln!(body, "(assert (not {}))", ev.smt);
                tasks.push(VcTask {
                    kind: ObligationKind::WellDefined,
                    label: format!(
                        "{act_name} / {} evaluation well-defined: {}",
                        sc.name, ev.reason
                    ),
                    action: Some(b.action),
                    target: ev.target(&sc.name),
                    target_span: ev.span,
                    fast_bodies,
                    body: body.into_string(),
                    has_pre: true,
                    has_post: true,
                    step_args: b.args.clone(),
                    uncertain_order: ev.uncertain_order,
                });
            }
        }
    }

    // 5. Safety `guarantees(F, G)` obligations (initiation + inductive 1-bit `env_ok` latch).
    for (g, status) in enc.guarantees_props.iter().zip(guarantees_statuses) {
        match status {
            GuaranteesEnvStatus::Vacuous => {
                statically_proved += 1;
            }
            GuaranteesEnvStatus::Unknown(_) => {}
            GuaranteesEnvStatus::Satisfiable { env_init_reachable } => {
                build_guarantees_tasks(
                    enc,
                    g,
                    *env_init_reachable,
                    &pre_block,
                    &pre_block_with_wd,
                    has_pre_wd,
                    state_def_id,
                    num_fields,
                    &ev_proved_total,
                    &at_next,
                    &mut tasks,
                    &mut statically_proved,
                );
            }
        }
    }

    // 6. Safety `forall_var` obligations (universally quantified over `x, x'` with full `typeok`).
    for fv in &enc.forall_var_props {
        build_forall_var_tasks(
            enc,
            fv,
            &pre_block,
            &pre_block_with_wd,
            has_pre_wd,
            &ev_proved_total,
            &mut tasks,
            &mut statically_proved,
        );
    }

    (tasks, statically_proved)
}

#[derive(Clone)]
enum GuaranteesEnvStatus {
    Vacuous,
    Satisfiable { env_init_reachable: bool },
    Unknown(String),
}

fn check_guarantees_env_statuses(
    enc: &Encoded<'_>,
    assumptions: &str,
    options: &ProveOptions,
    abort: &AbortState,
) -> Result<Vec<GuaranteesEnvStatus>, String> {
    if enc.guarantees_props.is_empty() {
        return Ok(Vec::new());
    }
    let state_ty = enc.state_ty.index();
    let mut session = Session::start(options.solver, options.timeout, options.dump_smt)?;
    session.set_abort(abort);
    let mut out = Vec::with_capacity(enc.guarantees_props.len());
    for g in &enc.guarantees_props {
        if let Some(reason) = abort.reason() {
            out.resize(
                enc.guarantees_props.len(),
                GuaranteesEnvStatus::Unknown(reason.to_string()),
            );
            break;
        }
        let mut q = Source::default();
        writeln!(q, "(declare-const s_cur {})", enc.state_sort);
        if enc.state_typeok {
            writeln!(q, "(assert (typeok_{state_ty} s_cur))");
        }
        for sk in &g.env_init.skolems {
            sk.declare(&mut q);
        }
        for ax in &g.env_init.axioms {
            writeln!(q, "(assert {ax})");
        }
        writeln!(q, "(assert {})", g.env_init.smt);
        session.reset()?;
        let sat = session
            .send(&enc.preamble)
            .and_then(|()| session.send(assumptions))
            .and_then(|()| session.send(&q))
            .and_then(|()| session.check_sat());
        let (sat, _) = attach_transcript_on_err(
            crosscheck_abstract_unsat(enc, &mut session, assumptions, &q, sat, false),
            &session,
        )?;
        match sat {
            CheckSat::Unsat => out.push(GuaranteesEnvStatus::Vacuous),
            CheckSat::Unknown(reason) => out.push(GuaranteesEnvStatus::Unknown(reason)),
            CheckSat::Sat => {
                // Check whether any model initial state satisfies `env_init` (`env_ok_0 = true`).
                // If no initial state satisfies `env_init`, `env_ok` is inductively always `false`,
                // so step consecution holds vacuously (initiation `Init => sys_init` is still required).
                let mut env_init_reachable = false;
                for b in &enc.init_branches {
                    let init_prefix = branch_smt(enc, b, false);
                    let mut rq = Source::from(init_prefix);
                    let mut smt = replace_ident(&g.env_init.smt, "s_cur", "s_next");
                    for sk in &g.env_init.skolems {
                        let sk_n = format!("{}_gechk", sk.name);
                        sk.declare_as(&sk_n, &mut rq);
                        smt = replace_ident(&smt, &sk.name, &sk_n);
                    }
                    for ax in &g.env_init.axioms {
                        let mut a = replace_ident(ax, "s_cur", "s_next");
                        for sk in &g.env_init.skolems {
                            a = replace_ident(&a, &sk.name, &format!("{}_gechk", sk.name));
                        }
                        writeln!(rq, "(assert {a})");
                    }
                    writeln!(rq, "(assert {smt})");
                    session.reset()?;
                    let bsat = session
                        .send(&enc.preamble)
                        .and_then(|()| session.send(assumptions))
                        .and_then(|()| session.send(&rq))
                        .and_then(|()| session.check_sat());
                    let (bsat, _) = attach_transcript_on_err(
                        crosscheck_abstract_unsat(enc, &mut session, assumptions, &rq, bsat, false),
                        &session,
                    )?;
                    if bsat != CheckSat::Unsat {
                        env_init_reachable = true;
                        break;
                    }
                }
                out.push(GuaranteesEnvStatus::Satisfiable { env_init_reachable });
            }
        }
    }
    Ok(out)
}

#[allow(clippy::too_many_arguments, clippy::type_complexity)]
fn build_guarantees_tasks(
    enc: &Encoded<'_>,
    g: &GuaranteesProp,
    env_init_reachable: bool,
    pre_block: &Source,
    pre_block_with_wd: &str,
    has_pre_wd: bool,
    state_def_id: usize,
    num_fields: usize,
    ev_proved_total: &impl Fn(&crate::encode::EvalCheck) -> bool,
    at_next: &impl Fn(
        &NamedPred,
    )
        -> (Vec<Skolem>, Vec<String>, String, Vec<String>, Vec<crate::encode::EvalCheck>),
    tasks: &mut Vec<VcTask>,
    statically_proved: &mut usize,
) {
    // 1. Initiation: `Init(s_next) => sys_init(s_next)` for every `init` branch.
    for (bi, b) in enc.init_branches.iter().enumerate() {
        let branch_name = format!("{}#{}", enc.program.actions[b.action.index()].name, bi + 1);
        if g.sys_init.smt == "true"
            && g.sys_init.choose_defined.is_empty()
            && g.sys_init.eval_checks.is_empty()
        {
            *statically_proved += 1;
            continue;
        }
        let init_prefix = branch_smt(enc, b, false);
        let (sk, ax, post_smt, post_choose, post_evals) = at_next(&g.sys_init);
        let mut prefix = Source::from(init_prefix);
        for s in &sk {
            s.declare(&mut prefix);
        }
        for a in ax {
            writeln!(prefix, "(assert {a})");
        }
        if !post_choose.is_empty() {
            let mut body = prefix.clone();
            writeln!(body, "(assert (not {}))", crate::encode::smt_and(&post_choose));
            tasks.push(VcTask {
                kind: ObligationKind::WellDefined,
                label: format!("{branch_name} / {} satisfies choose witness", g.name),
                action: Some(b.action),
                target: g.name.clone(),
                target_span: None,
                fast_bodies: Vec::new(),
                body: body.into_string(),
                has_pre: false,
                has_post: true,
                step_args: b.args.clone(),
                uncertain_order: false,
            });
        }
        for ev in &post_evals {
            if ev_proved_total(ev) {
                *statically_proved += 1;
                continue;
            }
            let fast_bodies = wd_fast_bodies(None, &prefix, &ev.smt, ev.simple_smt.as_deref());
            let mut body = prefix.clone();
            writeln!(body, "(assert (not {}))", ev.smt);
            tasks.push(VcTask {
                kind: ObligationKind::WellDefined,
                label: format!("{branch_name} / {} evaluation well-defined: {}", g.name, ev.reason),
                action: Some(b.action),
                target: ev.target(&g.name),
                target_span: ev.span,
                fast_bodies,
                body: body.into_string(),
                has_pre: false,
                has_post: true,
                step_args: b.args.clone(),
                uncertain_order: ev.uncertain_order,
            });
        }
        let mut body = prefix;
        writeln!(body, "(assert (not {post_smt}))");
        tasks.push(VcTask {
            kind: ObligationKind::InitProperty,
            label: format!("{branch_name} satisfies {} (initial)", g.name),
            action: Some(b.action),
            target: g.name.clone(),
            target_span: None,
            fast_bodies: Vec::new(),
            body: body.into_string(),
            has_pre: false,
            has_post: true,
            step_args: b.args.clone(),
            uncertain_order: false,
        });
    }

    // 2. Inductive step with 1-bit `env_ok` latch:
    //    `Ind(s_cur) /\ (env_ok => env_inv(s_cur) /\ sys_inv(s_cur)) /\ env_ok /\ Next /\ s_cur != s_next => sys_step(s_cur, s_next)`.
    if !env_init_reachable
        || (g.sys_step.smt == "true"
            && g.sys_step.choose_defined.is_empty()
            && g.sys_step.eval_checks.is_empty())
    {
        *statically_proved += 1;
        return;
    }

    let rename_sk = |pred: &NamedPred, raw: &str, suffix: &str| {
        let mut s = raw.to_owned();
        for sk in &pred.skolems {
            s = replace_ident(&s, &sk.name, &format!("{}{suffix}", sk.name));
        }
        s
    };

    for b in &enc.next_branches {
        let act_name = &enc.program.actions[b.action.index()].name;
        let writes = written_fields(&b.next, state_def_id, num_fields);
        if writes == Some(0) {
            *statically_proved += 1;
            continue;
        }
        let branch_str = branch_smt(enc, b, true);
        let mut latch_decls = Source::default();
        writeln!(latch_decls, "(declare-const env_ok Bool)");
        for sk in &g.env_inv.skolems {
            sk.declare_as(&format!("{}_gei", sk.name), &mut latch_decls);
        }
        for ax in &g.env_inv.axioms {
            writeln!(latch_decls, "(assert {})", rename_sk(&g.env_inv, ax, "_gei"));
        }
        for sk in &g.sys_inv.skolems {
            sk.declare_as(&format!("{}_gsi", sk.name), &mut latch_decls);
        }
        for ax in &g.sys_inv.axioms {
            writeln!(latch_decls, "(assert {})", rename_sk(&g.sys_inv, ax, "_gsi"));
        }
        let env_inv_smt = rename_sk(&g.env_inv, &g.env_inv.smt, "_gei");
        let sys_inv_smt = rename_sk(&g.sys_inv, &g.sys_inv.smt, "_gsi");
        let latch_hyps = crate::encode::smt_and(&[env_inv_smt, sys_inv_smt]);
        if latch_hyps != "true" {
            writeln!(latch_decls, "(assert (=> env_ok {latch_hyps}))");
        }
        writeln!(latch_decls, "(assert env_ok)");
        writeln!(latch_decls, "(assert (not (= s_cur s_next)))");
        for sk in &g.sys_step.skolems {
            sk.declare_as(&format!("{}_gss", sk.name), &mut latch_decls);
        }
        for ax in &g.sys_step.axioms {
            writeln!(latch_decls, "(assert {})", rename_sk(&g.sys_step, ax, "_gss"));
        }

        let prefix_no_wd = format!("{pre_block}{branch_str}{latch_decls}");
        let prefix_wd = if has_pre_wd {
            format!("{pre_block_with_wd}{branch_str}{latch_decls}")
        } else {
            prefix_no_wd.clone()
        };

        if !g.sys_step.choose_defined.is_empty() {
            let defs: Vec<String> = g
                .sys_step
                .choose_defined
                .iter()
                .map(|c| rename_sk(&g.sys_step, c, "_gss"))
                .collect();
            let goal = crate::encode::smt_and(&defs);
            let fast_bodies = wd_fast_bodies(
                has_pre_wd.then_some(prefix_no_wd.as_str()),
                &prefix_wd,
                &goal,
                None,
            );
            let body = format!("{prefix_wd}(assert (not {goal}))\n");
            tasks.push(VcTask {
                kind: ObligationKind::WellDefined,
                label: format!("{act_name} / {} satisfies choose witness", g.name),
                action: Some(b.action),
                target: g.name.clone(),
                target_span: None,
                fast_bodies,
                body,
                has_pre: true,
                has_post: true,
                step_args: b.args.clone(),
                uncertain_order: false,
            });
        }
        for ev in &g.sys_step.eval_checks {
            if ev_proved_total(ev) {
                *statically_proved += 1;
                continue;
            }
            let goal = rename_sk(&g.sys_step, &ev.smt, "_gss");
            let simple = ev.simple_smt.as_ref().map(|s| rename_sk(&g.sys_step, s, "_gss"));
            let fast_bodies = wd_fast_bodies(
                has_pre_wd.then_some(prefix_no_wd.as_str()),
                &prefix_wd,
                &goal,
                simple.as_deref(),
            );
            let body = format!("{prefix_wd}(assert (not {goal}))\n");
            tasks.push(VcTask {
                kind: ObligationKind::WellDefined,
                label: format!("{act_name} / {} evaluation well-defined: {}", g.name, ev.reason),
                action: Some(b.action),
                target: ev.target(&g.name),
                target_span: ev.span,
                fast_bodies,
                body,
                has_pre: true,
                has_post: true,
                step_args: b.args.clone(),
                uncertain_order: ev.uncertain_order,
            });
        }

        let goal = rename_sk(&g.sys_step, &g.sys_step.smt, "_gss");
        let body = format!("{prefix_no_wd}(assert (not {goal}))\n");
        tasks.push(VcTask {
            kind: ObligationKind::StepProperty,
            label: format!("{act_name} satisfies {}", g.name),
            action: Some(b.action),
            target: g.name.clone(),
            target_span: None,
            fast_bodies: Vec::new(),
            body,
            has_pre: true,
            has_post: true,
            step_args: b.args.clone(),
            uncertain_order: false,
        });
    }
}

fn emit_forall_binders(binders: &[ForallVarBinder], include_post: bool, out: &mut Source) {
    for (bi, b) in binders.iter().enumerate() {
        let mut dom = b.domain_pred.clone();
        for sk in &b.skolems {
            let sk_n = format!("{}_fvb{bi}", sk.name);
            sk.declare_as(&sk_n, out);
            dom = replace_ident(&dom, &sk.name, &sk_n);
        }
        for ax in &b.axioms {
            let mut a = ax.clone();
            for sk in &b.skolems {
                a = replace_ident(&a, &sk.name, &format!("{}_fvb{bi}", sk.name));
            }
            writeln!(out, "(assert {a})");
        }
        writeln!(out, "(declare-const {} {})", b.pre_var, b.sort);
        if dom != "true" {
            writeln!(out, "(assert {})", replace_ident(&dom, "__fv", &b.pre_var));
        }
        if include_post && !b.rigid {
            writeln!(out, "(declare-const {} {})", b.post_var, b.sort);
            if dom != "true" {
                writeln!(out, "(assert {})", replace_ident(&dom, "__fv", &b.post_var));
            }
        }
    }
}

fn rename_fv_pred(
    pred: &NamedPred,
    raw: &str,
    cur_var: &str,
    next_var: Option<&str>,
    swap_pre_to_post: bool,
    binders: &[ForallVarBinder],
    sk_suffix: &str,
) -> String {
    let mut s = replace_ident(raw, "s_cur", cur_var);
    if let Some(nv) = next_var {
        s = replace_ident(&s, "s_next", nv);
    }
    if swap_pre_to_post {
        for b in binders {
            if !b.rigid {
                s = replace_ident(&s, &b.pre_var, &b.post_var);
            }
        }
    }
    for sk in &pred.skolems {
        s = replace_ident(&s, &sk.name, &format!("{}{sk_suffix}", sk.name));
    }
    s
}

#[allow(clippy::too_many_arguments)]
fn build_forall_var_tasks(
    enc: &Encoded<'_>,
    fv: &ForallVarProp,
    pre_block: &Source,
    pre_block_with_wd: &str,
    has_pre_wd: bool,
    ev_proved_total: &impl Fn(&crate::encode::EvalCheck) -> bool,
    tasks: &mut Vec<VcTask>,
    statically_proved: &mut usize,
) {
    // 0. Binder domain well-definedness (for `Domain::Set(..)` with partial ops / `choose`).
    for (bi, b) in fv.binders.iter().enumerate() {
        if b.choose_defined.is_empty() && b.eval_checks.is_empty() {
            continue;
        }
        let mut prefix = Source::default();
        for sk in &b.skolems {
            sk.declare_as(&format!("{}_fvbwd{bi}", sk.name), &mut prefix);
        }
        for ax in &b.axioms {
            let mut a = ax.clone();
            for sk in &b.skolems {
                a = replace_ident(&a, &sk.name, &format!("{}_fvbwd{bi}", sk.name));
            }
            writeln!(prefix, "(assert {a})");
        }
        writeln!(prefix, "(declare-const __fv {})", b.sort);
        let rename = |raw: &str| {
            let mut s = raw.to_owned();
            for sk in &b.skolems {
                s = replace_ident(&s, &sk.name, &format!("{}_fvbwd{bi}", sk.name));
            }
            s
        };
        if !b.choose_defined.is_empty() {
            let defs: Vec<String> = b.choose_defined.iter().map(|c| rename(c)).collect();
            let mut body = prefix.clone();
            writeln!(body, "(assert (not {}))", crate::encode::smt_and(&defs));
            tasks.push(VcTask {
                kind: ObligationKind::WellDefined,
                label: format!("{} (binder `{}`) satisfies choose witness", fv.name, b.name),
                action: None,
                target: fv.name.clone(),
                target_span: None,
                fast_bodies: Vec::new(),
                body: body.into_string(),
                has_pre: false,
                has_post: false,
                step_args: Vec::new(),
                uncertain_order: false,
            });
        }
        for ev in &b.eval_checks {
            let goal = rename(&ev.smt);
            let mut body = prefix.clone();
            writeln!(body, "(assert (not {goal}))");
            tasks.push(VcTask {
                kind: ObligationKind::WellDefined,
                label: format!(
                    "{} (binder `{}`) evaluation well-defined: {}",
                    fv.name, b.name, ev.reason
                ),
                action: None,
                target: ev.target(&fv.name),
                target_span: ev.span,
                fast_bodies: Vec::new(),
                body: body.into_string(),
                has_pre: false,
                has_post: false,
                step_args: Vec::new(),
                uncertain_order: ev.uncertain_order,
            });
        }
    }

    // 1. Initiation: `Init(s_next) /\ x in T => init_preds(s_next, x) /\ inv_preds(s_next, x)`.
    for (bi, b) in enc.init_branches.iter().enumerate() {
        let branch_name = format!("{}#{}", enc.program.actions[b.action.index()].name, bi + 1);
        let init_prefix = branch_smt(enc, b, false);
        for pred in fv.init_preds.iter().chain(&fv.inv_preds) {
            let mut prefix = Source::from(init_prefix.clone());
            emit_forall_binders(&fv.binders, false, &mut prefix);
            for sk in &pred.skolems {
                sk.declare_as(&format!("{}_fvi", sk.name), &mut prefix);
            }
            for ax in &pred.axioms {
                writeln!(
                    prefix,
                    "(assert {})",
                    rename_fv_pred(pred, ax, "s_next", None, false, &fv.binders, "_fvi")
                );
            }
            if !pred.choose_defined.is_empty() {
                let defs: Vec<String> = pred
                    .choose_defined
                    .iter()
                    .map(|c| rename_fv_pred(pred, c, "s_next", None, false, &fv.binders, "_fvi"))
                    .collect();
                let mut body = prefix.clone();
                writeln!(body, "(assert (not {}))", crate::encode::smt_and(&defs));
                tasks.push(VcTask {
                    kind: ObligationKind::WellDefined,
                    label: format!("{branch_name} / {} satisfies choose witness", fv.name),
                    action: Some(b.action),
                    target: fv.name.clone(),
                    target_span: None,
                    fast_bodies: Vec::new(),
                    body: body.into_string(),
                    has_pre: false,
                    has_post: true,
                    step_args: b.args.clone(),
                    uncertain_order: false,
                });
            }
            for ev in &pred.eval_checks {
                if ev_proved_total(ev) {
                    *statically_proved += 1;
                    continue;
                }
                let goal =
                    rename_fv_pred(pred, &ev.smt, "s_next", None, false, &fv.binders, "_fvi");
                let simple = ev
                    .simple_smt
                    .as_ref()
                    .map(|s| rename_fv_pred(pred, s, "s_next", None, false, &fv.binders, "_fvi"));
                let fast_bodies = wd_fast_bodies(None, &prefix, &goal, simple.as_deref());
                let mut body = prefix.clone();
                writeln!(body, "(assert (not {goal}))");
                tasks.push(VcTask {
                    kind: ObligationKind::WellDefined,
                    label: format!(
                        "{branch_name} / {} evaluation well-defined: {}",
                        fv.name, ev.reason
                    ),
                    action: Some(b.action),
                    target: ev.target(&fv.name),
                    target_span: ev.span,
                    fast_bodies,
                    body: body.into_string(),
                    has_pre: false,
                    has_post: true,
                    step_args: b.args.clone(),
                    uncertain_order: ev.uncertain_order,
                });
            }
            let goal = rename_fv_pred(pred, &pred.smt, "s_next", None, false, &fv.binders, "_fvi");
            let mut body = prefix;
            writeln!(body, "(assert (not {goal}))");
            tasks.push(VcTask {
                kind: ObligationKind::InitProperty,
                label: format!("{branch_name} satisfies {}", fv.name),
                action: Some(b.action),
                target: fv.name.clone(),
                target_span: None,
                fast_bodies: Vec::new(),
                body: body.into_string(),
                has_pre: false,
                has_post: true,
                step_args: b.args.clone(),
                uncertain_order: false,
            });
        }
    }

    // Helper: emit hypotheses `inv_preds(s_cur, pre_vars)` (or `post_vars` when `use_post`).
    let emit_inv_hyps = |out: &mut Source, use_post: bool, tag: &str| {
        for (ii, inv) in fv.inv_preds.iter().enumerate() {
            let sfx = format!("_{tag}{ii}");
            for sk in &inv.skolems {
                sk.declare_as(&format!("{}{sfx}", sk.name), out);
            }
            for ax in &inv.axioms {
                writeln!(
                    out,
                    "(assert {})",
                    rename_fv_pred(inv, ax, "s_cur", None, use_post, &fv.binders, &sfx)
                );
            }
            writeln!(
                out,
                "(assert {})",
                rename_fv_pred(inv, &inv.smt, "s_cur", None, use_post, &fv.binders, &sfx)
            );
        }
    };

    // 2. Consecution of `inv_preds` and `step_preds` per `next` branch.
    for b in &enc.next_branches {
        let act_name = &enc.program.actions[b.action.index()].name;
        let branch_str = branch_smt(enc, b, true);

        // 2a. `Ind(s_cur) /\ inv_preds(s_cur, x) /\ Next(s_cur, s_next) /\ x in T => inv(s_next, x)`.
        for inv in &fv.inv_preds {
            let mut fv_decls = Source::default();
            emit_forall_binders(&fv.binders, false, &mut fv_decls);
            emit_inv_hyps(&mut fv_decls, false, "fvh");
            for sk in &inv.skolems {
                sk.declare_as(&format!("{}_fvp", sk.name), &mut fv_decls);
            }
            for ax in &inv.axioms {
                writeln!(
                    fv_decls,
                    "(assert {})",
                    rename_fv_pred(inv, ax, "s_next", None, false, &fv.binders, "_fvp")
                );
            }
            let prefix_no_wd = format!("{pre_block}{branch_str}{fv_decls}");
            let prefix_wd = if has_pre_wd {
                format!("{pre_block_with_wd}{branch_str}{fv_decls}")
            } else {
                prefix_no_wd.clone()
            };
            if !inv.choose_defined.is_empty() {
                let defs: Vec<String> = inv
                    .choose_defined
                    .iter()
                    .map(|c| rename_fv_pred(inv, c, "s_next", None, false, &fv.binders, "_fvp"))
                    .collect();
                let goal = crate::encode::smt_and(&defs);
                let fast_bodies = wd_fast_bodies(
                    has_pre_wd.then_some(prefix_no_wd.as_str()),
                    &prefix_wd,
                    &goal,
                    None,
                );
                let body = format!("{prefix_wd}(assert (not {goal}))\n");
                tasks.push(VcTask {
                    kind: ObligationKind::WellDefined,
                    label: format!("{act_name} / {} satisfies choose witness", fv.name),
                    action: Some(b.action),
                    target: fv.name.clone(),
                    target_span: None,
                    fast_bodies,
                    body,
                    has_pre: true,
                    has_post: true,
                    step_args: b.args.clone(),
                    uncertain_order: false,
                });
            }
            for ev in &inv.eval_checks {
                if ev_proved_total(ev) {
                    *statically_proved += 1;
                    continue;
                }
                let goal = rename_fv_pred(inv, &ev.smt, "s_next", None, false, &fv.binders, "_fvp");
                let simple = ev
                    .simple_smt
                    .as_ref()
                    .map(|s| rename_fv_pred(inv, s, "s_next", None, false, &fv.binders, "_fvp"));
                let fast_bodies = wd_fast_bodies(
                    has_pre_wd.then_some(prefix_no_wd.as_str()),
                    &prefix_wd,
                    &goal,
                    simple.as_deref(),
                );
                let body = format!("{prefix_wd}(assert (not {goal}))\n");
                tasks.push(VcTask {
                    kind: ObligationKind::WellDefined,
                    label: format!(
                        "{act_name} / {} evaluation well-defined: {}",
                        fv.name, ev.reason
                    ),
                    action: Some(b.action),
                    target: ev.target(&fv.name),
                    target_span: ev.span,
                    fast_bodies,
                    body,
                    has_pre: true,
                    has_post: true,
                    step_args: b.args.clone(),
                    uncertain_order: ev.uncertain_order,
                });
            }
            let goal = rename_fv_pred(inv, &inv.smt, "s_next", None, false, &fv.binders, "_fvp");
            let body = format!("{prefix_no_wd}(assert (not {goal}))\n");
            tasks.push(VcTask {
                kind: ObligationKind::StepProperty,
                label: format!("{act_name} preserves {}", fv.name),
                action: Some(b.action),
                target: fv.name.clone(),
                target_span: None,
                fast_bodies: Vec::new(),
                body,
                has_pre: true,
                has_post: true,
                step_args: b.args.clone(),
                uncertain_order: false,
            });
        }

        // 2b. `Ind(s_cur) /\ inv_preds(s_cur, x) /\ Next /\ not(s=s' /\ x=x') => step_pred`.
        for sp in &fv.step_preds {
            let mut fv_decls = Source::default();
            emit_forall_binders(&fv.binders, true, &mut fv_decls);
            emit_inv_hyps(&mut fv_decls, false, "fvsh");
            let mut stut_eqs = vec!["(= s_cur s_next)".to_owned()];
            for bnd in &fv.binders {
                if !bnd.rigid {
                    stut_eqs.push(format!("(= {} {})", bnd.pre_var, bnd.post_var));
                }
            }
            writeln!(fv_decls, "(assert (not {}))", crate::encode::smt_and(&stut_eqs));
            for sk in &sp.skolems {
                sk.declare_as(&format!("{}_fvs", sk.name), &mut fv_decls);
            }
            for ax in &sp.axioms {
                writeln!(
                    fv_decls,
                    "(assert {})",
                    rename_fv_pred(sp, ax, "s_cur", Some("s_next"), false, &fv.binders, "_fvs")
                );
            }
            let prefix_no_wd = format!("{pre_block}{branch_str}{fv_decls}");
            let prefix_wd = if has_pre_wd {
                format!("{pre_block_with_wd}{branch_str}{fv_decls}")
            } else {
                prefix_no_wd.clone()
            };
            if !sp.choose_defined.is_empty() {
                let defs: Vec<String> = sp
                    .choose_defined
                    .iter()
                    .map(|c| {
                        rename_fv_pred(sp, c, "s_cur", Some("s_next"), false, &fv.binders, "_fvs")
                    })
                    .collect();
                let goal = crate::encode::smt_and(&defs);
                let fast_bodies = wd_fast_bodies(
                    has_pre_wd.then_some(prefix_no_wd.as_str()),
                    &prefix_wd,
                    &goal,
                    None,
                );
                let body = format!("{prefix_wd}(assert (not {goal}))\n");
                tasks.push(VcTask {
                    kind: ObligationKind::WellDefined,
                    label: format!("{act_name} / {} satisfies choose witness", fv.name),
                    action: Some(b.action),
                    target: fv.name.clone(),
                    target_span: None,
                    fast_bodies,
                    body,
                    has_pre: true,
                    has_post: true,
                    step_args: b.args.clone(),
                    uncertain_order: false,
                });
            }
            for ev in &sp.eval_checks {
                if ev_proved_total(ev) {
                    *statically_proved += 1;
                    continue;
                }
                let goal = rename_fv_pred(
                    sp,
                    &ev.smt,
                    "s_cur",
                    Some("s_next"),
                    false,
                    &fv.binders,
                    "_fvs",
                );
                let simple = ev.simple_smt.as_ref().map(|s| {
                    rename_fv_pred(sp, s, "s_cur", Some("s_next"), false, &fv.binders, "_fvs")
                });
                let fast_bodies = wd_fast_bodies(
                    has_pre_wd.then_some(prefix_no_wd.as_str()),
                    &prefix_wd,
                    &goal,
                    simple.as_deref(),
                );
                let body = format!("{prefix_wd}(assert (not {goal}))\n");
                tasks.push(VcTask {
                    kind: ObligationKind::WellDefined,
                    label: format!(
                        "{act_name} / {} evaluation well-defined: {}",
                        fv.name, ev.reason
                    ),
                    action: Some(b.action),
                    target: ev.target(&fv.name),
                    target_span: ev.span,
                    fast_bodies,
                    body,
                    has_pre: true,
                    has_post: true,
                    step_args: b.args.clone(),
                    uncertain_order: ev.uncertain_order,
                });
            }
            let goal =
                rename_fv_pred(sp, &sp.smt, "s_cur", Some("s_next"), false, &fv.binders, "_fvs");
            let body = format!("{prefix_no_wd}(assert (not {goal}))\n");
            tasks.push(VcTask {
                kind: ObligationKind::StepProperty,
                label: format!("{act_name} satisfies {}", fv.name),
                action: Some(b.action),
                target: fv.name.clone(),
                target_span: None,
                fast_bodies: Vec::new(),
                body,
                has_pre: true,
                has_post: true,
                step_args: b.args.clone(),
                uncertain_order: false,
            });
        }
    }

    // 3. Visible stutter step: `(s_cur, x) -> (s_cur, x')` with `x != x'` (exact `ProdNext`).
    if fv.binders.iter().any(|b| !b.rigid) {
        for sp in &fv.step_preds {
            let mut fv_decls = Source::default();
            emit_forall_binders(&fv.binders, true, &mut fv_decls);
            emit_inv_hyps(&mut fv_decls, false, "fvst1");
            emit_inv_hyps(&mut fv_decls, true, "fvst2");
            let hidden_eqs: Vec<String> = fv
                .binders
                .iter()
                .filter(|b| !b.rigid)
                .map(|b| format!("(= {} {})", b.pre_var, b.post_var))
                .collect();
            writeln!(fv_decls, "(assert (not {}))", crate::encode::smt_and(&hidden_eqs));
            for sk in &sp.skolems {
                sk.declare_as(&format!("{}_fvst", sk.name), &mut fv_decls);
            }
            for ax in &sp.axioms {
                writeln!(
                    fv_decls,
                    "(assert {})",
                    rename_fv_pred(sp, ax, "s_cur", Some("s_cur"), false, &fv.binders, "_fvst")
                );
            }
            let prefix_no_wd = format!("{pre_block}{fv_decls}");
            let prefix_wd = if has_pre_wd {
                format!("{pre_block_with_wd}{fv_decls}")
            } else {
                prefix_no_wd.clone()
            };
            if !sp.choose_defined.is_empty() {
                let defs: Vec<String> = sp
                    .choose_defined
                    .iter()
                    .map(|c| {
                        rename_fv_pred(sp, c, "s_cur", Some("s_cur"), false, &fv.binders, "_fvst")
                    })
                    .collect();
                let goal = crate::encode::smt_and(&defs);
                let fast_bodies = wd_fast_bodies(
                    has_pre_wd.then_some(prefix_no_wd.as_str()),
                    &prefix_wd,
                    &goal,
                    None,
                );
                let body = format!("{prefix_wd}(assert (not {goal}))\n");
                tasks.push(VcTask {
                    kind: ObligationKind::WellDefined,
                    label: format!("stutter / {} satisfies choose witness", fv.name),
                    action: None,
                    target: fv.name.clone(),
                    target_span: None,
                    fast_bodies,
                    body,
                    has_pre: true,
                    has_post: false,
                    step_args: Vec::new(),
                    uncertain_order: false,
                });
            }
            for ev in &sp.eval_checks {
                if ev_proved_total(ev) {
                    *statically_proved += 1;
                    continue;
                }
                let goal = rename_fv_pred(
                    sp,
                    &ev.smt,
                    "s_cur",
                    Some("s_cur"),
                    false,
                    &fv.binders,
                    "_fvst",
                );
                let simple = ev.simple_smt.as_ref().map(|s| {
                    rename_fv_pred(sp, s, "s_cur", Some("s_cur"), false, &fv.binders, "_fvst")
                });
                let fast_bodies = wd_fast_bodies(
                    has_pre_wd.then_some(prefix_no_wd.as_str()),
                    &prefix_wd,
                    &goal,
                    simple.as_deref(),
                );
                let body = format!("{prefix_wd}(assert (not {goal}))\n");
                tasks.push(VcTask {
                    kind: ObligationKind::WellDefined,
                    label: format!("stutter / {} evaluation well-defined: {}", fv.name, ev.reason),
                    action: None,
                    target: ev.target(&fv.name),
                    target_span: ev.span,
                    fast_bodies,
                    body,
                    has_pre: true,
                    has_post: false,
                    step_args: Vec::new(),
                    uncertain_order: ev.uncertain_order,
                });
            }
            let goal =
                rename_fv_pred(sp, &sp.smt, "s_cur", Some("s_cur"), false, &fv.binders, "_fvst");
            let body = format!("{prefix_no_wd}(assert (not {goal}))\n");
            tasks.push(VcTask {
                kind: ObligationKind::StepProperty,
                label: format!("visible stutter satisfies {}", fv.name),
                action: None,
                target: fv.name.clone(),
                target_span: None,
                fast_bodies: Vec::new(),
                body,
                has_pre: true,
                has_post: false,
                step_args: Vec::new(),
                uncertain_order: false,
            });
        }
    }
}

fn state_field_count(program: &Program) -> usize {
    match &program.types[program.state.index()].kind {
        spock_ir::TypeDefKind::Struct(fields) => fields.len(),
        _ => 0,
    }
}

/// Returns the exact bitmask of `State` fields modified by `next_expr` (relative to `s_cur`),
/// or `None` if the write set cannot be determined statically (conservative: all fields).
fn written_fields(next_expr: &str, state_def_id: usize, num_fields: usize) -> Option<u64> {
    if num_fields > 64 {
        return None;
    }
    let (sexp, rest) = parse_one(next_expr).ok()?;
    if !rest.trim().is_empty() {
        return None;
    }
    if sexp.as_atom() == Some("s_cur") {
        return Some(0);
    }
    let items = sexp.as_list()?;
    let ctor = format!("mk_T_{state_def_id}");
    if items.first().and_then(Sexp::as_atom) != Some(ctor.as_str()) || items.len() != num_fields + 1
    {
        return None;
    }
    let mut mask = 0u64;
    for (i, arg) in items[1..].iter().enumerate() {
        let accessor = format!("T_{state_def_id}_f{i}");
        let unchanged = matches!(
            arg.as_list(),
            Some([Sexp::Atom(f), Sexp::Atom(s)]) if f == &accessor && s == "s_cur"
        );
        if !unchanged {
            mask |= 1u64 << i;
        }
    }
    Some(mask)
}

/// Returns the exact bitmask of `State` fields read by `pred` (over `s_cur`), or `None` if
/// `pred` uses `s_cur` directly (e.g. passed to a helper function) or introduces skolems.
fn read_fields(pred: &NamedPred, state_def_id: usize, num_fields: usize) -> Option<u64> {
    if num_fields > 64 || !pred.skolems.is_empty() {
        return None;
    }
    let prefix = format!("T_{state_def_id}_f");
    let mut mask = 0u64;
    for expr in std::iter::once(&pred.smt)
        .chain(pred.axioms.iter())
        .chain(pred.choose_defined.iter())
        .chain(pred.eval_checks.iter().map(|ev| &ev.smt))
    {
        let (sexp, rest) = parse_one(expr).ok()?;
        if !rest.trim().is_empty() {
            return None;
        }
        if !collect_reads(&sexp, &prefix, num_fields, &mut mask) {
            return None;
        }
    }
    Some(mask)
}

fn collect_reads(sexp: &Sexp, prefix: &str, num_fields: usize, mask: &mut u64) -> bool {
    match sexp {
        Sexp::Atom(s) => s != "s_cur",
        Sexp::List(items) => {
            if let [Sexp::Atom(f), Sexp::Atom(arg)] = items.as_slice()
                && arg == "s_cur"
                && let Some(idx_str) = f.strip_prefix(prefix)
                && let Ok(idx) = idx_str.parse::<usize>()
                && idx < num_fields
            {
                *mask |= 1u64 << idx;
                return true;
            }
            items.iter().all(|child| collect_reads(child, prefix, num_fields, mask))
        }
    }
}

fn branch_guard(b: &Branch) -> Source {
    let mut out = Source::default();
    for sk in &b.skolems {
        sk.declare(&mut out);
    }
    for ax in &b.axioms {
        writeln!(out, "(assert {ax})");
    }
    if b.guard != "true" {
        writeln!(out, "(assert {})", b.guard);
    }
    out
}

fn branch_smt(enc: &Encoded<'_>, b: &Branch, _has_pre: bool) -> String {
    let mut out = branch_guard(b);
    writeln!(out, "(declare-const s_next {})", enc.state_sort);
    writeln!(out, "(assert {})", enc.branch_state_eq("s_next", &b.next, b.next_fields.as_deref()));
    out.into_string()
}

fn run_task_fresh(
    enc: &Encoded<'_>,
    assumptions: &str,
    task: &VcTask,
    options: &ProveOptions,
    scope: &ObligationScope,
    abort: &AbortState,
) -> VcResult {
    let mut session = match Session::start(options.solver, options.timeout, options.dump_smt) {
        Ok(s) => s,
        Err(e) => return VcResult::Error(e),
    };
    session.set_abort(abort);
    for fast_body in &task.fast_bodies {
        if let Some(reason) = abort.reason() {
            return VcResult::Aborted(reason);
        }
        let sat = session
            .send(&enc.preamble)
            .and_then(|()| session.send(assumptions))
            .and_then(|()| session.send(fast_body))
            .and_then(|()| session.check_sat());
        if let Ok((CheckSat::Unsat, _)) =
            crosscheck_abstract_unsat(enc, &mut session, assumptions, fast_body, sat, false)
        {
            return VcResult::Proved(ProofSource::Solver);
        }
        if session.reset().is_err() {
            session = match Session::start(options.solver, options.timeout, options.dump_smt) {
                Ok(s) => s,
                Err(e) => return VcResult::Error(e),
            };
            session.set_abort(abort);
        }
    }
    if let Some(reason) = abort.reason() {
        return VcResult::Aborted(reason);
    }
    let sat = session
        .send(&enc.preamble)
        .and_then(|()| session.send(assumptions))
        .and_then(|()| session.send(&task.body))
        .and_then(|()| session.check_sat());
    let sat = crosscheck_abstract_unsat(
        enc,
        &mut session,
        assumptions,
        &task.body,
        sat,
        task.has_pre || task.has_post,
    );
    abort_if_requested(abort, finish_task(enc, &mut session, task, sat, scope))
}

#[allow(clippy::too_many_arguments)]
fn run_task_pooled(
    enc: &Encoded<'_>,
    assumptions: &str,
    cache: Option<&VcCache>,
    slot: &mut Option<Session>,
    task: &VcTask,
    options: &ProveOptions,
    scope: &ObligationScope,
    abort: &AbortState,
) -> VcResult {
    let fast_keys: Vec<_> =
        cache.map(|c| task.fast_bodies.iter().map(|fb| c.key(fb)).collect()).unwrap_or_default();
    let body_key = cache.map(|c| c.key(&task.body));
    if let Some(c) = cache
        && (fast_keys.iter().any(|&k| c.is_proved(k)) || body_key.is_some_and(|k| c.is_proved(k)))
    {
        return VcResult::Proved(ProofSource::Cache);
    }
    // For the pure-Rust native solver on concrete models, load `enc.preamble + assumptions` once
    // per worker thread and bracket each VC with `(push 1)` / `(pop 1)` to avoid re-parsing the
    // preamble and to reuse base-scope learned clauses. External solvers (Z3/cvc5) reset via
    // `(reset)` so Z3 runs full non-incremental tactics and avoids its `(push 1)` soundness bug.
    let use_native_push_pop = options.solver == Solver::Native && enc.abstract_sorts.is_empty();
    if slot.is_none() {
        match Session::start(options.solver, options.timeout, false) {
            Ok(mut s) => {
                s.set_abort(abort);
                if use_native_push_pop
                    && let Err(e) = s.send(&enc.preamble).and_then(|()| s.send(assumptions))
                {
                    return VcResult::Error(e);
                }
                *slot = Some(s);
            }
            Err(e) => return VcResult::Error(e),
        }
    }
    let session = slot.as_mut().expect("session initialized");
    for (i, fast_body) in task.fast_bodies.iter().enumerate() {
        if let Some(reason) = abort.reason() {
            return VcResult::Aborted(reason);
        }
        let fast_query = if use_native_push_pop {
            let res = session
                .send("(push 1)\n")
                .and_then(|()| session.send(fast_body))
                .and_then(|()| session.check_sat());
            let _ = session.send("(pop 1)\n");
            res
        } else {
            session
                .reset()
                .and_then(|()| session.send(&enc.preamble))
                .and_then(|()| session.send(assumptions))
                .and_then(|()| session.send(fast_body))
                .and_then(|()| session.check_sat())
        };
        if let Ok((CheckSat::Unsat, _)) =
            crosscheck_abstract_unsat(enc, session, assumptions, fast_body, fast_query, false)
        {
            if let (Some(c), Some(&k)) = (cache, fast_keys.get(i)) {
                c.record_proved(k);
            }
            return VcResult::Proved(ProofSource::Solver);
        }
    }
    if let Some(reason) = abort.reason() {
        return VcResult::Aborted(reason);
    }
    let query = if use_native_push_pop {
        session
            .send("(push 1)\n")
            .and_then(|()| session.send(&task.body))
            .and_then(|()| session.check_sat())
    } else {
        session
            .reset()
            .and_then(|()| session.send(&enc.preamble))
            .and_then(|()| session.send(assumptions))
            .and_then(|()| session.send(&task.body))
            .and_then(|()| session.check_sat())
    };
    let query = crosscheck_abstract_unsat(
        enc,
        session,
        assumptions,
        &task.body,
        query,
        task.has_pre || task.has_post,
    );
    let res = abort_if_requested(abort, finish_task(enc, session, task, query, scope));
    if use_native_push_pop && session.send("(pop 1)\n").is_err() {
        *slot = None;
    }
    if matches!(res, VcResult::Proved(_))
        && let (Some(c), Some(k)) = (cache, body_key)
    {
        c.record_proved(k);
    }
    // Drop the worker on solver error so the next task on this thread gets a fresh process.
    if matches!(res, VcResult::Error(_)) || matches!(res, VcResult::Aborted(_)) {
        *slot = None;
    }
    res
}

const MAX_ABSTRACT_CROSSCHECK_CARD: usize = 8;
const UNBOUNDED_SMALL_CHECK_CARD: usize = 4;

/// Handles abstract-sort queries in two ways:
/// - On `Sat` (when `minimize_sat` is true): finds the smallest finite cardinality `1..=8`
///   satisfying the query so CTI decoding has an exact, explicit universe (P2-H).
/// - On `Unsat`: defense-in-depth against solver wrong-`unsat` bugs on `declare-sort` +
///   arrays, re-checking finite cardinalities up to the sound Herbrand bound `B` (capped at 8).
///   Degrades to `Unknown` whenever any cardinality is `Unknown`, `B > 8`, or `B` is unbounded.
fn crosscheck_abstract_unsat(
    enc: &Encoded<'_>,
    session: &mut Session,
    assumptions: &str,
    body: &str,
    sat: Result<CheckSat, String>,
    minimize_sat: bool,
) -> Result<(CheckSat, Option<usize>), String> {
    if enc.abstract_sorts.is_empty() {
        return sat.map(|s| (s, None));
    }
    if matches!(sat, Ok(CheckSat::Sat)) && minimize_sat {
        for card in 1..=MAX_ABSTRACT_CROSSCHECK_CARD {
            let inst_preamble = enc.instantiate_abstract(&enc.preamble, card);
            let check = session
                .reset()
                .and_then(|()| session.send(&inst_preamble))
                .and_then(|()| session.send(assumptions))
                .and_then(|()| session.send(body))
                .and_then(|()| session.check_sat());
            if matches!(check, Ok(CheckSat::Sat)) {
                return Ok((CheckSat::Sat, Some(card)));
            }
        }
        // Restore the original un-instantiated `Sat` model if no small model exists.
        let _ = session
            .reset()
            .and_then(|()| session.send(&enc.preamble))
            .and_then(|()| session.send(assumptions))
            .and_then(|()| session.send(body))
            .and_then(|()| session.check_sat());
        return Ok((CheckSat::Sat, None));
    }
    if !matches!(sat, Ok(CheckSat::Unsat)) {
        return sat.map(|s| (s, None));
    }
    let bound = enc.abstract_crosscheck_bound(&format!("{}\n{assumptions}\n{body}", enc.preamble));
    let limit = match bound {
        Some(b) => b.min(MAX_ABSTRACT_CROSSCHECK_CARD),
        None => UNBOUNDED_SMALL_CHECK_CARD,
    };
    let mut saw_unknown: Option<String> = None;
    for card in 1..=limit {
        let inst_preamble = enc.instantiate_abstract(&enc.preamble, card);
        let check = session
            .reset()
            .and_then(|()| session.send(&inst_preamble))
            .and_then(|()| session.send(assumptions))
            .and_then(|()| session.send(body))
            .and_then(|()| session.check_sat());
        match check {
            Ok(CheckSat::Sat) => return Ok((CheckSat::Sat, Some(card))),
            Ok(CheckSat::Unsat) => {}
            Ok(CheckSat::Unknown(r)) => {
                if saw_unknown.is_none() {
                    saw_unknown = Some(format!("abstract cross-check (size {card}): {r}"));
                }
            }
            Err(e) => return Err(e),
        }
    }
    if let Some(reason) = saw_unknown {
        return Ok((CheckSat::Unknown(reason), None));
    }
    match bound {
        Some(b) if b > MAX_ABSTRACT_CROSSCHECK_CARD => Ok((
            CheckSat::Unknown(format!(
                "solver unsat on abstract sort exceeds finite cross-check bound ({b} > {MAX_ABSTRACT_CROSSCHECK_CARD})"
            )),
            None,
        )),
        None => Ok((
            CheckSat::Unknown(
                "solver unsat on abstract sort has no finite cross-check bound".to_owned(),
            ),
            None,
        )),
        Some(_) => sat.map(|s| (s, None)),
    }
}

pub(crate) enum ConstCheckResult {
    AllOk,
    Failed { message: String, span: Span, contract: Option<crate::encode::ContractCheck> },
    Unknown { name: String, reason: String },
}

/// Checks every well-definedness and type-range obligation in `enc.const_checks`.
/// Each constant is checked in declaration order against the preamble prefix ending right after
/// its own definition so no later constant can mask an earlier failure.
pub(crate) fn check_const_checks(
    enc: &Encoded<'_>,
    _solver: Solver,
    session: &mut Session,
) -> Result<ConstCheckResult, String> {
    let run = |session: &mut Session, preamble: &str, body: &str| -> Result<CheckSat, String> {
        session.reset()?;
        session.send(preamble)?;
        session.send(body)?;
        let sat = session.check_sat()?;
        if !matches!(sat, CheckSat::Unsat) || enc.abstract_sorts.is_empty() {
            return Ok(sat);
        }
        let bound = enc.abstract_crosscheck_bound(&format!("{preamble}\n{body}"));
        let limit = match bound {
            Some(b) => b.min(MAX_ABSTRACT_CROSSCHECK_CARD),
            None => UNBOUNDED_SMALL_CHECK_CARD,
        };
        let mut saw_unknown: Option<String> = None;
        for card in 1..=limit {
            let inst = enc.instantiate_abstract(preamble, card);
            session.reset()?;
            session.send(&inst)?;
            session.send(body)?;
            match session.check_sat()? {
                CheckSat::Sat => return Ok(CheckSat::Sat),
                CheckSat::Unsat => {}
                CheckSat::Unknown(r) => {
                    if saw_unknown.is_none() {
                        saw_unknown = Some(format!("abstract cross-check (size {card}): {r}"));
                    }
                }
            }
        }
        if let Some(reason) = saw_unknown {
            return Ok(CheckSat::Unknown(reason));
        }
        match bound {
            Some(b) if b > MAX_ABSTRACT_CROSSCHECK_CARD => Ok(CheckSat::Unknown(format!(
                "Z3 unsat on abstract sort exceeds finite cross-check bound ({b} > {MAX_ABSTRACT_CROSSCHECK_CARD})"
            ))),
            None => Ok(CheckSat::Unknown(
                "Z3 unsat on abstract sort has no finite cross-check bound".to_owned(),
            )),
            Some(_) => Ok(CheckSat::Unsat),
        }
    };

    for ct in &enc.const_checks {
        let prefix = &enc.preamble[..ct.preamble_end];
        let body = format!("(assert (not {}))\n", ct.smt);
        match run(session, prefix, &body)? {
            CheckSat::Unsat => {}
            CheckSat::Sat => {
                if enc.has_abstract_model() && !enc.assumptions.is_empty() {
                    let mut with_assumptions = Source::from(enc.preamble.clone());
                    for (_, a) in &enc.assumptions {
                        writeln!(with_assumptions, "(assert {a})");
                    }
                    match run(session, &with_assumptions, &body)? {
                        CheckSat::Unsat => continue,
                        CheckSat::Sat => {
                            if ct.uncertain_order {
                                return Ok(ConstCheckResult::Unknown {
                                    name: ct.name.clone(),
                                    reason: format!("evaluation order: {}", ct.message),
                                });
                            }
                            return Ok(ConstCheckResult::Failed {
                                message: ct.message.clone(),
                                span: ct.span,
                                contract: ct.contract,
                            });
                        }
                        CheckSat::Unknown(reason) => {
                            return Ok(ConstCheckResult::Unknown { name: ct.name.clone(), reason });
                        }
                    }
                }
                if ct.uncertain_order {
                    return Ok(ConstCheckResult::Unknown {
                        name: ct.name.clone(),
                        reason: format!("evaluation order: {}", ct.message),
                    });
                }
                return Ok(ConstCheckResult::Failed {
                    message: ct.message.clone(),
                    span: ct.span,
                    contract: ct.contract,
                });
            }
            CheckSat::Unknown(reason) => {
                return Ok(ConstCheckResult::Unknown { name: ct.name.clone(), reason });
            }
        }
    }
    Ok(ConstCheckResult::AllOk)
}

fn finish_task(
    enc: &Encoded<'_>,
    session: &mut Session,
    task: &VcTask,
    sat: Result<(CheckSat, Option<usize>), String>,
    scope: &ObligationScope,
) -> VcResult {
    match sat {
        Ok((CheckSat::Unsat, _)) => VcResult::Proved(ProofSource::Solver),
        Ok((CheckSat::Sat, abstract_card)) => {
            if task.uncertain_order {
                return VcResult::Unknown(UnknownObligation {
                    kind: task.kind,
                    label: task.label.clone(),
                    reason: format!("evaluation order: {}", task.target),
                    smt: session.transcript().map(str::to_owned),
                });
            }
            if task.has_pre || task.has_post {
                scope.decoding_cti();
            }
            let mut decode_errors = Vec::new();
            let pre = if task.has_pre {
                match decode_state_with_card(enc, session, "s_cur", None, &[], abstract_card) {
                    Ok(state) => Some(state),
                    Err(err) => {
                        decode_errors.push(format!("pre-state: {err}"));
                        None
                    }
                }
            } else {
                None
            };
            let post = if task.has_post {
                match decode_state_with_card(
                    enc,
                    session,
                    "s_next",
                    task.action,
                    &task.step_args,
                    abstract_card,
                ) {
                    Ok(state) => Some(state),
                    Err(err) => {
                        let label = if task.has_pre { "post-state" } else { "initial state" };
                        decode_errors.push(format!("{label}: {err}"));
                        None
                    }
                }
            } else {
                None
            };
            let decode_error =
                if decode_errors.is_empty() { None } else { Some(decode_errors.join("; ")) };
            // Universal function VCs have no state trace. Report their actual
            // input model when available, keeping the target stable for grading.
            let mut label = task.label.clone();
            if task.action.is_none()
                && !task.has_pre
                && !task.has_post
                && !task.step_args.is_empty()
            {
                let terms =
                    task.step_args.iter().map(|(_, _, arg)| arg.clone()).collect::<Vec<_>>();
                if let Ok(values) = session.get_values(&terms) {
                    let inputs = task
                        .step_args
                        .iter()
                        .zip(&values)
                        .map(|((name, _, _), value)| {
                            format!("{name} = {}", crate::decode::format_sexp(value))
                        })
                        .collect::<Vec<_>>();
                    label.push_str(&format!(" [{}]", inputs.join(", ")));
                }
            }
            VcResult::Failed(Failure {
                kind: task.kind,
                label,
                action: task.action,
                target: task.target.clone(),
                target_span: task.target_span,
                cti: Cti { pre, post, decode_error },
                smt: session.transcript().map(str::to_owned),
            })
        }
        Ok((CheckSat::Unknown(reason), _)) => VcResult::Unknown(UnknownObligation {
            kind: task.kind,
            label: task.label.clone(),
            reason,
            smt: session.transcript().map(str::to_owned),
        }),
        Err(e) => {
            let msg = match session.transcript() {
                Some(t) => format!("{e}\n--- smt-lib2 ---\n{t}"),
                None => e,
            };
            VcResult::Error(msg)
        }
    }
}

fn attach_transcript_on_err<T>(res: Result<T, String>, session: &Session) -> Result<T, String> {
    res.map_err(|e| match session.transcript() {
        Some(t) => format!("{e}\n--- smt-lib2 ---\n{t}"),
        None => e,
    })
}

/// Replaces whole-identifier occurrences of `from` with `to` in an SMT-LIB2 string,
/// skipping string literals (`"..."` with `""` escapes), quoted symbols (`|...|`), and
/// line comments (`;...\n`).
pub(crate) fn replace_ident(input: &str, from: &str, to: &str) -> String {
    let bytes = input.as_bytes();
    let fbytes = from.as_bytes();
    let mut out = Source::from(String::with_capacity(input.len()));
    let mut i = 0;
    let is_id = |b: u8| b.is_ascii_alphanumeric() || b == b'_';
    while i < bytes.len() {
        if bytes[i] == b'"' {
            // SMT-LIB2 string literal: `""` is an escaped quote inside the literal.
            let start = i;
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'"' {
                    i += 1;
                    if i < bytes.len() && bytes[i] == b'"' {
                        i += 1;
                        continue;
                    }
                    break;
                }
                i += 1;
            }
            out.push_str(&input[start..i]);
            continue;
        }
        if bytes[i] == b'|' {
            // SMT-LIB2 quoted symbol: verbatim until matching `|`.
            let start = i;
            i += 1;
            while i < bytes.len() {
                let b = bytes[i];
                i += 1;
                if b == b'|' {
                    break;
                }
            }
            out.push_str(&input[start..i]);
            continue;
        }
        if bytes[i] == b';' {
            // SMT-LIB2 line comment.
            let start = i;
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            out.push_str(&input[start..i]);
            continue;
        }
        if bytes[i..].starts_with(fbytes) {
            let before_ok = i == 0 || !is_id(bytes[i - 1]);
            let after_i = i + fbytes.len();
            let after_ok = after_i == bytes.len() || !is_id(bytes[after_i]);
            if before_ok && after_ok {
                out.push_str(to);
                i = after_i;
                continue;
            }
        }
        // Preserve multi-byte UTF-8 characters safely.
        let ch = input[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }
    out.into_string()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ProveEvent;

    #[test]
    fn solver_errors_finish_their_obligation_and_later_obligations_still_run() {
        let source = r#"
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action step(self) -> State { require self.x < 5; Self { x: self.x + 1 } }
    fn bounded(self) -> Bool { self.x >= 0 && self.x <= 5 }
}
model m { init = State::init; next = State::step; deadlock = false; invariants = [State::bounded]; }
"#;
        let program = spock_types::load_all("test.spock", source, Some("m")).expect("valid spec");
        let options = ProveOptions { workers: 1, no_cache: true, ..ProveOptions::default() };
        let enc = encode_for_mode(&program, options.solver, EncodeMode::Prove).expect("encodes");
        let assumptions = assumptions_smt(&enc);
        let (mut tasks, _) = build_tasks(&enc, &[], &[]);
        assert!(!tasks.is_empty());
        // A query naming an undeclared constant: z3 answers it with an error, not a verdict.
        tasks.insert(
            0,
            VcTask {
                kind: ObligationKind::SafetyInvariant,
                label: "broken query".to_owned(),
                action: None,
                target: "broken".to_owned(),
                target_span: None,
                fast_bodies: Vec::new(),
                body: "(assert undeclared_constant)\n".to_owned(),
                has_pre: false,
                has_post: false,
                step_args: Vec::new(),
                uncertain_order: false,
            },
        );

        let events = std::sync::Mutex::new(Vec::new());
        let observer = |event| events.lock().expect("recorder lock").push(event);
        let progress = ProveProgress::new(&observer);
        let abort = AbortState::default();
        let results = solve_tasks(
            &enc,
            &assumptions,
            None,
            &tasks,
            &options,
            &progress,
            &abort,
        )
        .expect("a pool");
        let events = events.into_inner().expect("recorder lock");

        assert!(matches!(&results[0], VcResult::Error(m) if m.contains("undeclared_constant")));
        assert!(results[1..].iter().all(|r| matches!(r, VcResult::Proved(ProofSource::Solver))));
        assert_eq!(events.first(), Some(&ProveEvent::Phase(ProvePhase::Solving)));
        let finished = events
            .iter()
            .filter_map(|event| match event {
                ProveEvent::ObligationFinished { id, outcome, finished, .. } => {
                    Some((id.index(), outcome.clone(), *finished))
                }
                _ => None,
            })
            .collect::<Vec<_>>();
        assert_eq!(finished.len(), tasks.len());
        for (position, (index, outcome, count)) in finished.iter().enumerate() {
            assert_eq!(*count, position + 1);
            assert_eq!(*outcome, results[*index].progress_outcome());
        }
        let broken = finished.iter().find(|(index, ..)| *index == 0).expect("broken finished");
        assert!(
            matches!(&broken.1, ObligationOutcome::Error { message } if message.contains("undeclared_constant")),
            "{events:#?}"
        );
    }

    #[test]
    fn written_fields_detects_stutter_partial_update_and_fallback() {
        assert_eq!(written_fields("s_cur", 2, 3), Some(0));
        assert_eq!(
            written_fields("(mk_T_2 (T_2_f0 s_cur) (+ (T_2_f1 s_cur) 1) (T_2_f2 s_cur))", 2, 3),
            Some(0b010)
        );
        assert_eq!(
            written_fields("(mk_T_2 (T_2_f0 s_cur) (T_2_f1 s_cur) (T_2_f2 s_cur))", 2, 3),
            Some(0)
        );
        // Arbitrary non-constructor expression falls back conservatively to None (all written).
        assert_eq!(written_fields("(helper s_cur)", 2, 3), None);
    }

    #[test]
    fn read_fields_tracks_field_accesses_and_falls_back_on_raw_state_or_skolems() {
        let pred = NamedPred {
            name: "p".into(),
            smt: "(and (= (T_2_f0 s_cur) 1) (> (T_2_f2 s_cur) 0))".into(),
            skolems: Vec::new(),
            axioms: Vec::new(),
            choose_defined: Vec::new(),
            eval_checks: Vec::new(),
        };
        assert_eq!(read_fields(&pred, 2, 3), Some(0b101));

        // Passing `s_cur` directly to a helper function falls back conservatively.
        let raw = NamedPred {
            name: "p".into(),
            smt: "(fn_7 s_cur)".into(),
            skolems: Vec::new(),
            axioms: Vec::new(),
            choose_defined: Vec::new(),
            eval_checks: Vec::new(),
        };
        assert_eq!(read_fields(&raw, 2, 3), None);

        // Skolemized predicates (`choose`, `.min()`) fall back conservatively.
        let sk = NamedPred {
            name: "p".into(),
            smt: "(= (T_2_f0 s_cur) choose_1)".into(),
            skolems: vec![Skolem::constant("choose_1".into(), "Int".into())],
            axioms: Vec::new(),
            choose_defined: Vec::new(),
            eval_checks: Vec::new(),
        };
        assert_eq!(read_fields(&sk, 2, 3), None);
    }
}
