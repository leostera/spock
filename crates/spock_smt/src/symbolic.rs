//! Bounded symbolic model checking via SMT (RFD0009, Slice 2 — Apalache's niche).
//!
//! Unrolls `Init(s_0) /\ Next(s_0, s_1) /\ ... /\ Next(s_{k-1}, s_k)` incrementally in Z3
//! (or cvc5), checking types, invariants, initial properties, and step properties at every
//! depth `0..=depth` so any violation found is guaranteed to be a shortest counterexample.

use crate::source::Source;
use std::time::{Duration, Instant};

use rustc_hash::FxHashSet;
use serde::{Deserialize, Serialize};
use spock_ir::{Program, Span, TypeDefKind};

use crate::{
    cache::VcCache,
    decode::{DecodedState, decode_int, decode_state_with_card},
    encode::{
        Branch, Encoded, ExistsVarProp, ForallVarProp, GuaranteesProp, NamedPred, encode_for,
        smt_and, smt_or,
    },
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
            solver: Solver::default_from_env(),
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
    /// The search was inconclusive, including a prefix without a certified fair suffix.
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

/// The bounded monitor checks every legal prefix. A negative result for
/// an extended temporal property additionally requires a fair continuation.
/// A finite prefix alone proves neither that such a suffix exists nor that
/// none exists. Leave ordinary safety diagnostics and successful checks alone.
fn temporal_prefix_outcome(
    program: &Program,
    depth: usize,
    outcome: SymbolicOutcome,
) -> SymbolicOutcome {
    if !program.model.fairness.is_empty()
        && let SymbolicOutcome::PropertyViolated { name, .. } = &outcome
    {
        return SymbolicOutcome::Unknown {
            depth,
            reason: format!(
                "property {name} failed on a prefix at depth {depth}, but bounded checking cannot establish a fair continuation. Use explicit model checking to confirm the violation."
            ),
        };
    }
    outcome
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

    // Snapshot the validated preamble + assumptions for depth-independent 1-step lemma proofs.
    let preamble_with_assumptions: String = base_script.as_str().to_owned();
    let vc_cache = VcCache::open_with(
        options.dump_smt,
        None,
        options.solver,
        !enc.abstract_sorts.is_empty(),
        &preamble_with_assumptions,
        "symbolic_lemmas_v1",
    );
    let mut discharges = InductiveDischarges::default();

    // If `init` has no branches, no state is reachable.
    if enc.init_branches.is_empty() {
        return finish(options.depth, SymbolicOutcome::Ok, &session);
    }

    let state_ty = enc.state_ty.index();

    // Pre-check depth-independent properties for extended temporal operators (`guarantees` env
    // initial satisfiability, `exists_var` hidden-only step reachability) before starting the
    // incremental cursor.
    let temporal_ext = match init_temporal_ext_state(
        &enc,
        options.solver,
        &mut session,
        &preamble_with_assumptions,
        state_ty,
    ) {
        Ok(Ok(st)) => st,
        Ok(Err(outcome)) => return finish(0, outcome, &session),
        Err(message) => {
            return finish(
                0,
                SymbolicOutcome::Error { message, span: None, trace: Vec::new() },
                &session,
            );
        }
    };

    let mut inc = IncCursor::new(
        options.solver != Solver::Cvc5 && enc.abstract_sorts.is_empty() && !options.dump_smt,
    );
    if inc.enabled
        && let Err(message) = session.reset()
    {
        return finish(
            0,
            SymbolicOutcome::Error { message, span: None, trace: Vec::new() },
            &session,
        );
    }

    // Check `init` branch partial operations & `choose` witnesses BEFORE asserting `init` guards
    // so a later unsatisfiable guard (e.g. `let k = choose ...; require k == 0;`) cannot hide
    // an empty-choice or evaluation failure.
    match check_branches_eval_checks(
        &enc,
        options.solver,
        &mut session,
        &mut inc,
        &base_script,
        &enc.init_branches,
        None,
        0,
        &[],
        &discharges,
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

    // Unroll step 0 (`s_0` from `init`).
    let init_step_skolems = append_step(&enc, &mut base_script, &enc.init_branches, None, 0);
    let mut step_branch_args: Vec<StepBranchArgs> = vec![init_step_skolems];

    // Check depth 0 (State types, invariants, initial_props).
    match check_depth(
        &enc,
        options.solver,
        &mut session,
        &mut inc,
        &base_script,
        state_ty,
        0,
        &step_branch_args,
        true,
        &discharges,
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

    if enc.state_typeok {
        writeln!(base_script, "(assert (typeok_{state_ty} s_0))");
    }
    append_proved_invariants(&enc, &mut base_script, 0);

    // Check extended temporal properties (`guarantees`, `forall_var`, `exists_var`) at depth 0
    // and append depth-0 monitor / belief-set definitions to `base_script`.
    match check_temporal_ext_depth_0(
        &enc,
        options.solver,
        &mut session,
        &mut inc,
        &mut base_script,
        &step_branch_args,
        &discharges,
        &temporal_ext,
        options.depth,
    ) {
        Ok(None) => {}
        Ok(Some(outcome)) => {
            return finish(0, temporal_prefix_outcome(program, 0, outcome), &session);
        }
        Err(message) => {
            return finish(
                0,
                SymbolicOutcome::Error { message, span: None, trace: Vec::new() },
                &session,
            );
        }
    }

    // Depth-0 `typeok(s_0)` passed! First discover inductive total-map-domain lemmas (`dom_f*`)
    // from `init` + `next` branches, then discharge depth-independent `typeok /\ dom_f* => eval_check`
    // lemmas for constraints and invariants before checking constraints at depth 0.
    let mut lemma_session = if !options.dump_smt {
        Session::start(options.solver, options.timeout.min(Duration::from_secs(2)), false).ok()
    } else {
        None
    };
    if let Some(ls) = lemma_session.as_mut() {
        discharges.discharge_total_map_domains(
            &enc,
            options.solver,
            ls,
            &base_script,
            &preamble_with_assumptions,
            state_ty,
            vc_cache.as_ref(),
            options.timeout.min(Duration::from_secs(2)),
        );
        for dom_fn in &discharges.proved_dom_fns {
            writeln!(base_script, "(assert ({dom_fn} s_0))");
        }
        if enc.state_typeok || !discharges.proved_dom_fns.is_empty() {
            discharges.discharge_state_eval_checks(
                &enc,
                options.solver,
                ls,
                &preamble_with_assumptions,
                state_ty,
                vc_cache.as_ref(),
            );
        }
    }

    // Check evaluation well-definedness of state constraints on `s_0`, then enforce them before
    // exploring successors (matches `spock_engine`).
    match check_constraints_eval_checks(
        &enc,
        options.solver,
        &mut session,
        &mut inc,
        &base_script,
        0,
        &step_branch_args,
        &discharges,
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

    // Discharge depth-independent `typeok /\ state_constraints => next_eval_check` lemmas once
    // before checking `next` branches on `s_0..s_{depth}`.
    if (enc.state_typeok || !discharges.proved_dom_fns.is_empty())
        && let Some(ls) = lemma_session.as_mut()
    {
        discharges.discharge_next_branch_eval_checks(
            &enc,
            options.solver,
            ls,
            &preamble_with_assumptions,
            state_ty,
            vc_cache.as_ref(),
        );
    }

    // Verify `next` branch partial operations on `s_0` (matches `spock check` expanding `s_0`).
    match check_branches_eval_checks(
        &enc,
        options.solver,
        &mut session,
        &mut inc,
        &base_script,
        &enc.next_branches,
        Some("s_0"),
        0,
        &step_branch_args,
        &discharges,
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

    // Depth 0 passed completely! Discharge 1-step inductive `typeok` and invariant preservation
    // lemmas (cached by BLAKE3 digest in `VcCache` for distributed/incremental reuse).
    if options.depth >= 1 && !enc.next_branches.is_empty() && lemma_session.is_some() {
        discharges.discharge_inductive_step_lemmas(
            &enc,
            options.solver,
            &preamble_with_assumptions,
            state_ty,
            vc_cache.as_ref(),
            options.timeout.min(Duration::from_secs(2)),
        );
    }
    if let Some(cache) = &vc_cache {
        cache.commit();
    }

    // Unroll steps 1..=depth.
    for d in 1..=options.depth {
        let prev_base_len = base_script.len();
        if enc.next_branches.is_empty() {
            // Even with no `next` branches, a visible stutter `(s_{d-1}, x) -> (s_{d-1}, x')`
            // with `x != x'` is a valid step of the `forall_var` product system.
            if d == 1 && !enc.forall_var_props.is_empty() {
                match check_forall_var_visible_stutter(
                    &enc,
                    options.solver,
                    &mut session,
                    &mut inc,
                    &base_script,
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
            }
            return finish(options.depth, SymbolicOutcome::Ok, &session);
        }
        let prev = format!("s_{}", d - 1);
        let args = append_step(&enc, &mut base_script, &enc.next_branches, Some(&prev), d);
        step_branch_args.push(args);

        match check_depth(
            &enc,
            options.solver,
            &mut session,
            &mut inc,
            &base_script,
            state_ty,
            d,
            &step_branch_args,
            false,
            &discharges,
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

        if enc.state_typeok {
            writeln!(base_script, "(assert (typeok_{state_ty} s_{d}))");
        }
        for dom_fn in &discharges.proved_dom_fns {
            writeln!(base_script, "(assert ({dom_fn} s_{d}))");
        }
        append_proved_invariants(&enc, &mut base_script, d);

        // Check extended temporal properties (`guarantees`, `forall_var`, `exists_var`) at depth `d`
        // and advance monitor / belief-set definitions in `base_script`.
        match check_temporal_ext_depth_step(
            &enc,
            options.solver,
            &mut session,
            &mut inc,
            &mut base_script,
            prev_base_len,
            d,
            options.depth,
            &step_branch_args,
            &temporal_ext,
        ) {
            Ok(None) => {}
            Ok(Some(outcome)) => {
                return finish(d, temporal_prefix_outcome(program, d, outcome), &session);
            }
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
            &mut inc,
            &base_script,
            d,
            &step_branch_args,
            &discharges,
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
            &mut inc,
            &base_script,
            &enc.next_branches,
            Some(&cur),
            d,
            &step_branch_args,
            &discharges,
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

/// Tracks incremental `push`/`pop` synchronization against a monotonically growing `base_script`.
struct IncCursor {
    synced_len: usize,
    pushed: bool,
    enabled: bool,
}

impl IncCursor {
    fn new(enabled: bool) -> Self {
        Self { synced_len: 0, pushed: false, enabled }
    }

    fn run_query(
        &mut self,
        enc: &Encoded<'_>,
        solver: Solver,
        session: &mut Session,
        base_script: &str,
        extra: &str,
        minimize_sat: bool,
    ) -> Result<(CheckSat, Option<usize>), String> {
        if !self.enabled || !enc.abstract_sorts.is_empty() {
            return run_query(enc, solver, session, base_script, extra, minimize_sat);
        }
        if self.pushed {
            session.send("(pop 1)\n")?;
            self.pushed = false;
        }
        if base_script.len() < self.synced_len {
            session.reset()?;
            self.synced_len = 0;
        }
        if self.synced_len < base_script.len() {
            session.send(&base_script[self.synced_len..])?;
            self.synced_len = base_script.len();
        }
        session.send("(push 1)\n")?;
        self.pushed = true;
        if !extra.is_empty() {
            session.send(extra)?;
        }
        let sat = session.check_sat()?;
        Ok((sat, None))
    }
}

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

fn append_proved_invariants(enc: &Encoded<'_>, script: &mut Source, d: usize) {
    let s_d = format!("s_{d}");
    for inv in enc.invariants.iter().chain(&enc.inductive_invariants) {
        if inv.skolems.is_empty() && inv.axioms.is_empty() {
            let smt = replace_ident(&inv.smt, "s_cur", &s_d);
            writeln!(script, "(assert {smt})");
        }
    }
}

/// Depth-independent, content-addressed 1-step lemmas proved once and reused across all BMC
/// depths `0..=depth` (and persisted in `VcCache` for cross-run / distributed proof reuse).
#[derive(Default)]
struct InductiveDischarges {
    /// Total-map-domain predicates (`dom_f*` / `dom2_f*`) proved inductive from `init` + `next`.
    proved_dom_fns: Vec<String>,
    /// `typeok(s) /\ dom_f*(s) /\ state_constraints(s) /\ Step(s, s') => typeok(s')` proved UNSAT.
    typeok_inductive: bool,
    /// Dedup keys of `next`-branch `choose_defined` checks proved from `typeok /\ dom_f* /\ state_constraints`.
    next_chooses: FxHashSet<String>,
    /// Dedup keys of `next`-branch `eval_checks` proved from `typeok /\ dom_f* /\ state_constraints`.
    next_evals: FxHashSet<String>,
    /// Dedup keys of constraint / invariant `choose_defined` checks proved from `typeok /\ dom_f*`.
    state_chooses: FxHashSet<String>,
    /// Dedup keys of constraint / invariant `eval_checks` proved from `typeok /\ dom_f*`.
    state_evals: FxHashSet<String>,
    /// Names of invariants proved inductive under `typeok /\ dom_f* /\ (/\ J) /\ state_constraints /\ Step`.
    invariants: FxHashSet<String>,
    /// Names of step properties proved 1-step valid across all `next` branches.
    step_properties: FxHashSet<String>,
}

impl InductiveDischarges {
    fn key(axioms: &[String], body: &str) -> String {
        let mut s = String::new();
        for a in axioms {
            s.push_str(a);
            s.push('\x1f');
        }
        s.push_str(body);
        s
    }

    fn run_cached_unsat(
        enc: &Encoded<'_>,
        solver: Solver,
        session: &mut Session,
        base: &str,
        extra: &str,
        label: &str,
        vc_cache: Option<&VcCache>,
    ) -> bool {
        let cache_key = vc_cache.map(|c| {
            let mut full = String::with_capacity(label.len() + base.len() + extra.len() + 2);
            full.push_str(label);
            full.push('\n');
            full.push_str(base);
            full.push('\n');
            full.push_str(extra);
            c.key(&full)
        });
        if let (Some(c), Some(k)) = (vc_cache, cache_key)
            && c.is_proved(k)
        {
            return true;
        }
        let ok =
            matches!(run_query(enc, solver, session, base, extra, false), Ok((CheckSat::Unsat, _)));
        if ok && let (Some(c), Some(k)) = (vc_cache, cache_key) {
            c.record_proved(k);
        }
        ok
    }

    #[allow(clippy::too_many_arguments)]
    fn discharge_total_map_domains(
        &mut self,
        enc: &Encoded<'_>,
        solver: Solver,
        session: &mut Session,
        init_base_script: &str,
        preamble_with_assumptions: &str,
        state_ty: usize,
        vc_cache: Option<&VcCache>,
        lemma_timeout: Duration,
    ) {
        use rayon::prelude::*;

        if enc.total_map_candidates.is_empty() {
            return;
        }
        // Build per-branch step scripts once (reused for all total-map candidates).
        let mut pre_base = Source::from(preamble_with_assumptions.to_owned());
        writeln!(pre_base, "(declare-const s_0 {})", enc.state_sort);
        if enc.state_typeok {
            writeln!(pre_base, "(assert (typeok_{state_ty} s_0))");
        }
        append_state_constraints(enc, &mut pre_base, 0);
        let branch_scripts: Vec<String> = enc
            .next_branches
            .iter()
            .map(|b| {
                let mut s = pre_base.clone();
                let _ = append_step(enc, &mut s, std::slice::from_ref(b), Some("s_0"), 1);
                s.as_str().to_owned()
            })
            .collect();

        for (_, _, dom_fn) in &enc.total_map_candidates {
            // 1. Holds in every initial state `s_0`.
            let init_extra = format!("(assert (not ({dom_fn} s_0)))\n");
            if !Self::run_cached_unsat(
                enc,
                solver,
                session,
                init_base_script,
                &init_extra,
                &format!("sym_dom_init:{dom_fn}"),
                vc_cache,
            ) {
                continue;
            }
            // 2. Preserved by every `next` branch (in parallel per branch).
            let step_extra = format!("(assert ({dom_fn} s_0))\n(assert (not ({dom_fn} s_1)))\n");
            let failed = std::sync::atomic::AtomicBool::new(false);
            let preserved = branch_scripts.par_iter().enumerate().all(|(bi, b_script)| {
                if failed.load(std::sync::atomic::Ordering::Relaxed) {
                    return false;
                }
                let label = format!("sym_dom_step:{dom_fn}_b{bi}");
                let cache_key = vc_cache.map(|c| {
                    let mut full =
                        String::with_capacity(label.len() + b_script.len() + step_extra.len() + 2);
                    full.push_str(&label);
                    full.push('\n');
                    full.push_str(b_script);
                    full.push('\n');
                    full.push_str(&step_extra);
                    c.key(&full)
                });
                if let (Some(c), Some(k)) = (vc_cache, cache_key)
                    && c.is_proved(k)
                {
                    return true;
                }
                let Ok(mut sess) = Session::start(solver, lemma_timeout, false) else {
                    failed.store(true, std::sync::atomic::Ordering::Relaxed);
                    return false;
                };
                let ok = matches!(
                    run_query(enc, solver, &mut sess, b_script, &step_extra, false),
                    Ok((CheckSat::Unsat, _))
                );
                if ok {
                    if let (Some(c), Some(k)) = (vc_cache, cache_key) {
                        c.record_proved(k);
                    }
                } else {
                    failed.store(true, std::sync::atomic::Ordering::Relaxed);
                }
                ok
            });
            if preserved {
                self.proved_dom_fns.push(dom_fn.clone());
            }
        }
    }

    fn discharge_state_eval_checks(
        &mut self,
        enc: &Encoded<'_>,
        solver: Solver,
        session: &mut Session,
        preamble_with_assumptions: &str,
        state_ty: usize,
        vc_cache: Option<&VcCache>,
    ) {
        let mut base = Source::from(preamble_with_assumptions.to_owned());
        writeln!(base, "(declare-const s_0 {})", enc.state_sort);
        if enc.state_typeok {
            writeln!(base, "(assert (typeok_{state_ty} s_0))");
        }
        for dom_fn in &self.proved_dom_fns {
            writeln!(base, "(assert ({dom_fn} s_0))");
        }
        let mut tried_chooses: FxHashSet<String> = FxHashSet::default();
        let mut tried_evals: FxHashSet<String> = FxHashSet::default();

        let preds = enc.constraints.iter().chain(&enc.invariants).chain(&enc.inductive_invariants);
        for pred in preds {
            if pred.eval_checks.is_empty() && pred.choose_defined.is_empty() {
                continue;
            }
            let mut prefix = Source::default();
            for sk in &pred.skolems {
                sk.declare_as(&sk.name, &mut prefix);
            }
            for ax in &pred.axioms {
                writeln!(prefix, "(assert {})", replace_ident(ax, "s_cur", "s_0"));
            }
            if !pred.choose_defined.is_empty() {
                let joined = smt_and(&pred.choose_defined);
                let key = Self::key(&pred.axioms, &joined);
                if tried_chooses.insert(key.clone()) {
                    let body = replace_ident(&joined, "s_cur", "s_0");
                    let extra = format!("{prefix}(assert (not {body}))\n");
                    if Self::run_cached_unsat(
                        enc,
                        solver,
                        session,
                        &base,
                        &extra,
                        "sym_state_choose",
                        vc_cache,
                    ) {
                        self.state_chooses.insert(key);
                    }
                }
            }
            for ev in &pred.eval_checks {
                let key = Self::key(&pred.axioms, &ev.smt);
                if !tried_evals.insert(key.clone()) {
                    continue;
                }
                if let Some(simple) = &ev.simple_smt {
                    let body = replace_ident(simple, "s_cur", "s_0");
                    let extra = format!("{prefix}(assert (not {body}))\n");
                    if Self::run_cached_unsat(
                        enc,
                        solver,
                        session,
                        &base,
                        &extra,
                        "sym_state_eval_fast",
                        vc_cache,
                    ) {
                        self.state_evals.insert(key);
                        continue;
                    }
                }
                let body = replace_ident(&ev.smt, "s_cur", "s_0");
                let extra = format!("{prefix}(assert (not {body}))\n");
                if Self::run_cached_unsat(
                    enc,
                    solver,
                    session,
                    &base,
                    &extra,
                    "sym_state_eval",
                    vc_cache,
                ) {
                    self.state_evals.insert(key);
                }
            }
        }
    }

    fn discharge_next_branch_eval_checks(
        &mut self,
        enc: &Encoded<'_>,
        solver: Solver,
        session: &mut Session,
        preamble_with_assumptions: &str,
        state_ty: usize,
        vc_cache: Option<&VcCache>,
    ) {
        let mut base = Source::from(preamble_with_assumptions.to_owned());
        writeln!(base, "(declare-const s_0 {})", enc.state_sort);
        if enc.state_typeok {
            writeln!(base, "(assert (typeok_{state_ty} s_0))");
        }
        for dom_fn in &self.proved_dom_fns {
            writeln!(base, "(assert ({dom_fn} s_0))");
        }
        append_state_constraints(enc, &mut base, 0);

        let mut tried_chooses: FxHashSet<String> = FxHashSet::default();
        let mut tried_evals: FxHashSet<String> = FxHashSet::default();

        for b in &enc.next_branches {
            if b.eval_checks.is_empty() && b.choose_defined.is_empty() {
                continue;
            }
            let mut prefix = Source::default();
            for sk in &b.skolems {
                sk.declare_as(&sk.name, &mut prefix);
            }
            for ax in &b.axioms {
                writeln!(prefix, "(assert {})", replace_ident(ax, "s_cur", "s_0"));
            }
            if !b.choose_defined.is_empty() {
                let joined = smt_and(&b.choose_defined);
                let key = Self::key(&b.axioms, &joined);
                if tried_chooses.insert(key.clone()) {
                    let body = replace_ident(&joined, "s_cur", "s_0");
                    let extra = format!("{prefix}(assert (not {body}))\n");
                    if Self::run_cached_unsat(
                        enc,
                        solver,
                        session,
                        &base,
                        &extra,
                        "sym_next_choose",
                        vc_cache,
                    ) {
                        self.next_chooses.insert(key);
                    }
                }
            }
            for ev in &b.eval_checks {
                let key = Self::key(&b.axioms, &ev.smt);
                if !tried_evals.insert(key.clone()) {
                    continue;
                }
                if let Some(simple) = &ev.simple_smt {
                    let body = replace_ident(simple, "s_cur", "s_0");
                    let extra = format!("{prefix}(assert (not {body}))\n");
                    if Self::run_cached_unsat(
                        enc,
                        solver,
                        session,
                        &base,
                        &extra,
                        "sym_next_eval_fast",
                        vc_cache,
                    ) {
                        self.next_evals.insert(key);
                        continue;
                    }
                }
                let body = replace_ident(&ev.smt, "s_cur", "s_0");
                let extra = format!("{prefix}(assert (not {body}))\n");
                if Self::run_cached_unsat(
                    enc,
                    solver,
                    session,
                    &base,
                    &extra,
                    "sym_next_eval",
                    vc_cache,
                ) {
                    self.next_evals.insert(key);
                }
            }
        }
    }

    fn discharge_inductive_step_lemmas(
        &mut self,
        enc: &Encoded<'_>,
        solver: Solver,
        preamble_with_assumptions: &str,
        state_ty: usize,
        vc_cache: Option<&VcCache>,
        lemma_timeout: Duration,
    ) {
        use rayon::prelude::*;

        // Build shared pre-state script `s_0`: `typeok(s_0) /\ dom_f*(s_0) /\ state_constraints(s_0) /\ invs(s_0)`.
        let mut pre_base = Source::from(preamble_with_assumptions.to_owned());
        writeln!(pre_base, "(declare-const s_0 {})", enc.state_sort);
        if enc.state_typeok {
            writeln!(pre_base, "(assert (typeok_{state_ty} s_0))");
        }
        for dom_fn in &self.proved_dom_fns {
            writeln!(pre_base, "(assert ({dom_fn} s_0))");
        }
        append_state_constraints(enc, &mut pre_base, 0);
        append_proved_invariants(enc, &mut pre_base, 0);

        // Pre-build one independent single-branch transition script per `next` branch!
        // Because `(⋁_i B_i) => Q` iff `∀i, (B_i => Q)`, decomposing by branch gives 10x smaller
        // SMT queries, instant short-circuiting on non-inductive predicates, per-action BLAKE3
        // cache reuse, and embarrassing parallelism across threads / distributed workers.
        let branch_scripts: Vec<String> = enc
            .next_branches
            .iter()
            .enumerate()
            .map(|(bi, b)| {
                let mut s = pre_base.clone();
                let _ = append_step(enc, &mut s, std::slice::from_ref(b), Some("s_0"), 1);
                let _ = bi;
                s.as_str().to_owned()
            })
            .collect();

        let check_all_branches = |extra: &str, label_prefix: &str, with_typeok_s1: bool| -> bool {
            let suffix = if with_typeok_s1 && enc.state_typeok {
                format!("(assert (typeok_{state_ty} s_1))\n{extra}")
            } else {
                extra.to_owned()
            };
            // Check cached hits first and short-circuit immediately on any counterexample branch.
            // Run uncached branches in parallel with rayon, using an atomic abort flag so a
            // non-inductive invariant stops sibling branches promptly.
            let failed = std::sync::atomic::AtomicBool::new(false);
            branch_scripts.par_iter().enumerate().all(|(bi, b_script)| {
                if failed.load(std::sync::atomic::Ordering::Relaxed) {
                    return false;
                }
                let label = format!("{label_prefix}_b{bi}");
                let cache_key = vc_cache.map(|c| {
                    let mut full =
                        String::with_capacity(label.len() + b_script.len() + suffix.len() + 2);
                    full.push_str(&label);
                    full.push('\n');
                    full.push_str(b_script);
                    full.push('\n');
                    full.push_str(&suffix);
                    c.key(&full)
                });
                if let (Some(c), Some(k)) = (vc_cache, cache_key)
                    && c.is_proved(k)
                {
                    return true;
                }
                let Ok(mut sess) = Session::start(solver, lemma_timeout, false) else {
                    failed.store(true, std::sync::atomic::Ordering::Relaxed);
                    return false;
                };
                let ok = matches!(
                    run_query(enc, solver, &mut sess, b_script, &suffix, false),
                    Ok((CheckSat::Unsat, _))
                );
                if ok {
                    if let (Some(c), Some(k)) = (vc_cache, cache_key) {
                        c.record_proved(k);
                    }
                } else {
                    failed.store(true, std::sync::atomic::Ordering::Relaxed);
                }
                ok
            })
        };

        // 1. Check 1-step inductive `typeok` preservation per branch.
        if enc.state_typeok {
            let extra = format!("(assert (not (typeok_{state_ty} s_1)))\n");
            if check_all_branches(&extra, "sym_ind_typeok", false) {
                self.typeok_inductive = true;
            }
        }

        // 2. Check 1-step inductive preservation per branch for each clean invariant.
        for inv in enc.invariants.iter().chain(&enc.inductive_invariants) {
            let choose_ok = inv.choose_defined.is_empty()
                || self
                    .state_chooses
                    .contains(&Self::key(&inv.axioms, &smt_and(&inv.choose_defined)));
            let evals_ok = inv
                .eval_checks
                .iter()
                .all(|ev| self.state_evals.contains(&Self::key(&inv.axioms, &ev.smt)));
            if !choose_ok || !evals_ok {
                continue;
            }
            let mut extra = Source::default();
            let mut smt = replace_ident(&inv.smt, "s_cur", "s_1");
            for sk in &inv.skolems {
                let sk_d = format!("{}_ind1", sk.name);
                sk.declare_as(&sk_d, &mut extra);
                smt = replace_ident(&smt, &sk.name, &sk_d);
            }
            for ax in &inv.axioms {
                let mut a = replace_ident(ax, "s_cur", "s_1");
                for sk in &inv.skolems {
                    a = replace_ident(&a, &sk.name, &format!("{}_ind1", sk.name));
                }
                writeln!(extra, "(assert {a})");
            }
            writeln!(extra, "(assert (not {smt}))");
            if check_all_branches(
                &extra,
                &format!("sym_ind_inv:{}", inv.name),
                self.typeok_inductive,
            ) {
                self.invariants.insert(inv.name.clone());
            }
        }

        // 3. Check 1-step preservation per branch for each step property (e.g. `refines`).
        //    In `check_depth`, step properties run AFTER `typeok(s_d)` and ALL invariants on `s_d`
        //    have already been verified, so assuming `typeok(s_1)`, `dom_f*(s_1)`, and all
        //    skolem-free invariants on `s_1` is 100% sound.
        if !enc.step_properties.is_empty() {
            let mut post_hyps = Source::default();
            if enc.state_typeok {
                writeln!(post_hyps, "(assert (typeok_{state_ty} s_1))");
            }
            for dom_fn in &self.proved_dom_fns {
                writeln!(post_hyps, "(assert ({dom_fn} s_1))");
            }
            append_proved_invariants(enc, &mut post_hyps, 1);

            for sp in &enc.step_properties {
                let mut cmd = post_hyps.clone();
                let mut smt = replace_ident(&sp.smt, "s_cur", "s_0");
                smt = replace_ident(&smt, "s_next", "s_1");
                for sk in &sp.skolems {
                    let sk_d = format!("{}_indsp", sk.name);
                    sk.declare_as(&sk_d, &mut cmd);
                    smt = replace_ident(&smt, &sk.name, &sk_d);
                }
                for ax in &sp.axioms {
                    let mut a = replace_ident(ax, "s_cur", "s_0");
                    a = replace_ident(&a, "s_next", "s_1");
                    for sk in &sp.skolems {
                        a = replace_ident(&a, &sk.name, &format!("{}_indsp", sk.name));
                    }
                    writeln!(cmd, "(assert {a})");
                }
                writeln!(cmd, "(assert (not (= s_0 s_1)))");

                let mut clean = true;
                if !sp.choose_defined.is_empty() {
                    let mut ch_terms = Vec::with_capacity(sp.choose_defined.len());
                    for ch in &sp.choose_defined {
                        let mut c = replace_ident(ch, "s_cur", "s_0");
                        c = replace_ident(&c, "s_next", "s_1");
                        for sk in &sp.skolems {
                            c = replace_ident(&c, &sk.name, &format!("{}_indsp", sk.name));
                        }
                        ch_terms.push(c);
                    }
                    let ch_cmd = format!("{cmd}(assert (not {}))\n", smt_and(&ch_terms));
                    if !check_all_branches(&ch_cmd, &format!("sym_ind_sp_ch:{}", sp.name), false) {
                        clean = false;
                    }
                }
                if clean {
                    for (ei, ev) in sp.eval_checks.iter().enumerate() {
                        let mut ok = false;
                        if let Some(simple) = &ev.simple_smt {
                            let mut sc = replace_ident(simple, "s_cur", "s_0");
                            sc = replace_ident(&sc, "s_next", "s_1");
                            for sk in &sp.skolems {
                                sc = replace_ident(&sc, &sk.name, &format!("{}_indsp", sk.name));
                            }
                            let fast_cmd = format!("{cmd}(assert (not {sc}))\n");
                            if check_all_branches(
                                &fast_cmd,
                                &format!("sym_ind_sp_evf:{}_{ei}", sp.name),
                                false,
                            ) {
                                ok = true;
                            }
                        }
                        if !ok {
                            let mut c = replace_ident(&ev.smt, "s_cur", "s_0");
                            c = replace_ident(&c, "s_next", "s_1");
                            for sk in &sp.skolems {
                                c = replace_ident(&c, &sk.name, &format!("{}_indsp", sk.name));
                            }
                            let ev_cmd = format!("{cmd}(assert (not {c}))\n");
                            if check_all_branches(
                                &ev_cmd,
                                &format!("sym_ind_sp_ev:{}_{ei}", sp.name),
                                false,
                            ) {
                                ok = true;
                            }
                        }
                        if !ok {
                            clean = false;
                            break;
                        }
                    }
                }
                if clean {
                    writeln!(cmd, "(assert (not {smt}))");
                    if check_all_branches(&cmd, &format!("sym_ind_sp:{}", sp.name), false) {
                        self.step_properties.insert(sp.name.clone());
                    }
                }
            }
        }
    }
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

#[allow(clippy::too_many_arguments)]
fn check_constraints_eval_checks(
    enc: &Encoded<'_>,
    solver: Solver,
    session: &mut Session,
    inc: &mut IncCursor,
    base_script: &str,
    d: usize,
    step_branch_args: &[StepBranchArgs],
    discharges: &InductiveDischarges,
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
        if !c.choose_defined.is_empty()
            && !discharges
                .state_chooses
                .contains(&InductiveDischarges::key(&c.axioms, &smt_and(&c.choose_defined)))
        {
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
            match inc.run_query(enc, solver, session, base_script, &def_cmd, true)? {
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
            if discharges.state_evals.contains(&InductiveDischarges::key(&c.axioms, &ev.smt)) {
                continue;
            }
            if let Some(simple) = &ev.simple_smt {
                let mut sr = replace_ident(simple, "s_cur", &s_d);
                for sk in &c.skolems {
                    sr = replace_ident(&sr, &sk.name, &format!("{}_ce{d}_{ci}", sk.name));
                }
                let fast_cmd = format!("{prefix}(assert (not {sr}))\n");
                if let Ok((CheckSat::Unsat, _)) =
                    inc.run_query(enc, solver, session, base_script, &fast_cmd, false)
                {
                    continue;
                }
            }
            let mut r = replace_ident(&ev.smt, "s_cur", &s_d);
            for sk in &c.skolems {
                r = replace_ident(&r, &sk.name, &format!("{}_ce{d}_{ci}", sk.name));
            }
            let ev_cmd = format!("{prefix}(assert (not {r}))\n");
            match inc.run_query(enc, solver, session, base_script, &ev_cmd, !ev.uncertain_order)? {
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
                match inc.run_query(enc, solver, session, base_script, &def_cmd, true)? {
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
                        inc.run_query(enc, solver, session, base_script, &fast_cmd, false)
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
                match inc.run_query(
                    enc,
                    solver,
                    session,
                    base_script,
                    &ev_cmd,
                    !ev.uncertain_order,
                )? {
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
/// Appends symbolic step `d` (`s_d`, `act_d`, and per-branch axioms/guards/updates) to `script`.
fn append_step(
    enc: &Encoded<'_>,
    script: &mut Source,
    branches: &[Branch],
    prev_state: Option<&str>,
    d: usize,
) -> StepBranchArgs {
    writeln!(script, "(declare-const s_{d} {})", enc.state_sort);
    writeln!(script, "(declare-const act_{d} Int)");
    let mut disj = Vec::with_capacity(branches.len());
    let mut per_branch_args = Vec::with_capacity(branches.len());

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

        let renamed_args =
            b.args.iter().map(|(n, ty, expr)| (n.clone(), *ty, rename_all(expr.clone()))).collect();
        per_branch_args.push(renamed_args);
    }

    writeln!(script, "(assert {})", smt_or(&disj));
    per_branch_args
}

#[allow(clippy::too_many_arguments)]
fn check_branches_eval_checks(
    enc: &Encoded<'_>,
    solver: Solver,
    session: &mut Session,
    inc: &mut IncCursor,
    base_script: &str,
    branches: &[Branch],
    state_var: Option<&str>,
    d: usize,
    step_branch_args: &[StepBranchArgs],
    discharges: &InductiveDischarges,
) -> Result<Option<SymbolicOutcome>, String> {
    for (bi, b) in branches.iter().enumerate() {
        if b.eval_checks.is_empty() && b.choose_defined.is_empty() {
            continue;
        }
        let is_next = state_var.is_some();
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
        if !b.choose_defined.is_empty()
            && !(is_next
                && discharges
                    .next_chooses
                    .contains(&InductiveDischarges::key(&b.axioms, &smt_and(&b.choose_defined))))
        {
            let renamed_defs: Vec<String> =
                b.choose_defined.iter().map(|c| rename_all(c.clone())).collect();
            let cmd = format!("{prefix}(assert (not {}))\n", smt_and(&renamed_defs));
            let need_model = state_var.is_some();
            match inc.run_query(enc, solver, session, base_script, &cmd, need_model)? {
                (CheckSat::Unsat, _) => {}
                (CheckSat::Sat, card) => {
                    let trace = if state_var.is_some() {
                        decode_trace(enc, session, d, step_branch_args, card).unwrap_or_default()
                    } else {
                        Vec::new()
                    };
                    return Ok(Some(SymbolicOutcome::Error {
                        message: "choose found no element for which its condition holds".to_owned(),
                        span: None,
                        trace,
                    }));
                }
                (CheckSat::Unknown(reason), _) => {
                    return Ok(Some(SymbolicOutcome::Unknown { depth: d, reason }));
                }
            }
        }
        for ev in &b.eval_checks {
            if is_next
                && discharges.next_evals.contains(&InductiveDischarges::key(&b.axioms, &ev.smt))
            {
                continue;
            }
            if let Some(simple) = &ev.simple_smt {
                let fast_cmd = format!("{prefix}(assert (not {}))\n", rename_all(simple.clone()));
                if let Ok((CheckSat::Unsat, _)) =
                    inc.run_query(enc, solver, session, base_script, &fast_cmd, false)
                {
                    continue;
                }
            }
            let cmd = format!("{prefix}(assert (not {}))\n", rename_all(ev.smt.clone()));
            let need_model = !ev.uncertain_order && state_var.is_some();
            match inc.run_query(enc, solver, session, base_script, &cmd, need_model)? {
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
    inc: &mut IncCursor,
    base_script: &str,
    state_ty: usize,
    d: usize,
    step_branch_args: &[StepBranchArgs],
    is_init: bool,
    discharges: &InductiveDischarges,
) -> Result<Option<SymbolicOutcome>, String> {
    let s_d = format!("s_{d}");

    // 1. Check state range types (`TypeOK`) first (RFD0001 order).
    if enc.state_typeok && (is_init || !discharges.typeok_inductive) {
        match inc.run_query(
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
        if !is_init && discharges.invariants.contains(&inv.name) {
            continue;
        }
        if let Some(outcome) = check_state_pred(
            enc,
            solver,
            session,
            inc,
            base_script,
            inv,
            d,
            step_branch_args,
            false,
            discharges,
        )? {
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
                inc,
                base_script,
                prop,
                d,
                step_branch_args,
                true,
                discharges,
            )? {
                return Ok(Some(outcome));
            }
        }
    }

    // 4. On depth >= 1, check step properties (skipping stutters `s_{d-1} == s_d`).
    if d >= 1 {
        let s_prev = format!("s_{}", d - 1);
        for sp in &enc.step_properties {
            if discharges.step_properties.contains(&sp.name) {
                continue;
            }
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
                match inc.run_query(enc, solver, session, base_script, &ch_cmd, true)? {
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
                        inc.run_query(enc, solver, session, base_script, &fast_cmd, false)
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
                match inc.run_query(
                    enc,
                    solver,
                    session,
                    base_script,
                    &ev_cmd,
                    !ev.uncertain_order,
                )? {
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
            match inc.run_query(enc, solver, session, base_script, &cmd, true)? {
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
    inc: &mut IncCursor,
    base_script: &str,
    pred: &NamedPred,
    d: usize,
    step_branch_args: &[StepBranchArgs],
    as_property: bool,
    discharges: &InductiveDischarges,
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
    if !pred.choose_defined.is_empty()
        && !discharges
            .state_chooses
            .contains(&InductiveDischarges::key(&pred.axioms, &smt_and(&pred.choose_defined)))
    {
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
        match inc.run_query(enc, solver, session, base_script, &def_cmd, true)? {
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
        if discharges.state_evals.contains(&InductiveDischarges::key(&pred.axioms, &ev.smt)) {
            continue;
        }
        if let Some(simple) = &ev.simple_smt {
            let mut sr = replace_ident(simple, "s_cur", &s_d);
            for sk in &pred.skolems {
                sr = replace_ident(&sr, &sk.name, &format!("{}_p{d}", sk.name));
            }
            let fast_cmd = format!("{prefix}(assert (not {sr}))\n");
            if let Ok((CheckSat::Unsat, _)) =
                inc.run_query(enc, solver, session, base_script, &fast_cmd, false)
            {
                continue;
            }
        }
        let mut r = replace_ident(&ev.smt, "s_cur", &s_d);
        for sk in &pred.skolems {
            r = replace_ident(&r, &sk.name, &format!("{}_p{d}", sk.name));
        }
        let ev_cmd = format!("{prefix}(assert (not {r}))\n");
        match inc.run_query(enc, solver, session, base_script, &ev_cmd, !ev.uncertain_order)? {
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
    match inc.run_query(enc, solver, session, base_script, &cmd, true)? {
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
        TriageOptions {
            solver: Solver::default_from_env(),
            max_depth: 6,
            timeout: Duration::from_secs(2),
        }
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
    let total_budget = options.timeout.saturating_mul(2).max(Duration::from_secs(3));
    let deadline = Instant::now() + total_budget;
    let bounded_opts =
        TriageOptions { solver: options.solver, max_depth: options.max_depth, timeout: per_query };
    observer.observe(TriageEvent::Planned { failures: failures.len() });
    if failures.len() > 1 {
        use rayon::prelude::*;
        let computed: Vec<(Option<CtiReachability>, Vec<usize>)> = failures
            .par_iter()
            .map(|failure| {
                let depths = std::cell::RefCell::new(Vec::new());
                let res =
                    Session::start(options.solver, per_query, false).ok().and_then(|mut s| {
                        triage_failure(&enc, &mut s, failure, &bounded_opts, deadline, &|d| {
                            depths.borrow_mut().push(d);
                        })
                    });
                (res, depths.into_inner())
            })
            .collect();
        let mut out = Vec::with_capacity(computed.len());
        for (index, ((result, depths), failure)) in
            computed.into_iter().zip(failures.iter()).enumerate()
        {
            observer.observe(TriageEvent::CtiStarted {
                failure: index,
                kind: failure.kind,
                label: failure.label.clone(),
            });
            for depth in depths {
                observer.observe(TriageEvent::DepthStarted {
                    failure: index,
                    depth,
                    max_depth: bounded_opts.max_depth,
                });
            }
            observer.observe(TriageEvent::CtiFinished {
                failure: index,
                verdict: TriageVerdict::of(result.as_ref()),
            });
            out.push(result);
        }
        return out;
    }
    let Ok(mut session) = Session::start(options.solver, per_query, false) else {
        return vec![None; failures.len()];
    };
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

    // For abstract models:
    // - If `pre`/`post` contain no abstract atoms, keep the abstract sorts uninstantiated
    //   (`None`) so Z3 can choose any cardinality (e.g. when `next` needs 2+ distinct atoms
    //   absent from state fields/args), and UNSAT genuinely proves unreachability across ALL
    //   cardinalities.
    // - If `pre`/`post` reference concrete `A_{tid}_{idx}` atoms, try finite cardinalities from
    //   `max_atom + 1` up to `(max_atom + 3).min(8)` to find reachable witnesses, and never
    //   claim `Unreachable` from a fixed finite abstract cardinality alone.
    let cards: Vec<Option<usize>> = if enc.abstract_sorts.is_empty() {
        vec![None]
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
        match max_atom {
            None => vec![None],
            Some(m) => {
                let min_card = (m as usize) + 1;
                if min_card > 8 {
                    return None;
                }
                let max_card = (min_card + 2).min(8);
                (min_card..=max_card).map(Some).collect()
            }
        }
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

    let state_ty_idx =
        enc.program.tys.iter().position(|t| *t == spock_ir::Type::Def(enc.program.state))?;

    // Branches allowed for the CTI's failing transition `s_d -> s_post`.
    let post_branches: Vec<crate::encode::Branch> = match failing_action {
        Some(act) => enc.next_branches.iter().filter(|b| b.action == act).cloned().collect(),
        None => enc.next_branches.clone(),
    };
    if post.is_some() && post_branches.is_empty() {
        return None;
    }

    for abstract_card in cards {
        let mut base_script = Source::from(match abstract_card {
            Some(card) => enc.instantiate_abstract(&enc.preamble, card),
            None => enc.preamble.clone(),
        });
        for (_, smt) in &enc.assumptions {
            writeln!(base_script, "(assert {smt})");
        }

        let init_skolems = append_step(enc, &mut base_script, &enc.init_branches, None, 0);
        if enc.state_typeok {
            writeln!(base_script, "(assert (typeok_{state_ty_idx} s_0))");
        }
        let mut step_branch_args: Vec<StepBranchArgs> = vec![init_skolems];
        let use_inc = options.solver != Solver::Cvc5
            && enc.constraints.is_empty()
            && enc.step_constraints.is_empty();
        let mut synced_len = 0usize;
        let mut pushed = false;
        if use_inc && session.reset().is_err() {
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
                // Extending past `s_{d-1}` requires `s_{d-1}` (and the step into it, if `d > 1`)
                // to satisfy constraints so exploration actually continues from `s_{d-1}`.
                if d > 1 {
                    append_step_constraints(enc, &mut base_script, d - 1);
                }
                append_state_constraints(enc, &mut base_script, d - 1);
                let prev = format!("s_{}", d - 1);
                let skolems =
                    append_step(enc, &mut base_script, &enc.next_branches, Some(&prev), d);
                if enc.state_typeok {
                    writeln!(base_script, "(assert (typeok_{state_ty_idx} s_{d}))");
                }
                step_branch_args.push(skolems);
            }

            let mut pre_tail = Source::default();
            let mut pre_eqs = Vec::with_capacity(pre_field_smts.len());
            for (fi, val_smt) in pre_field_smts.iter().enumerate() {
                pre_eqs.push(format!("(= (T_{}_f{fi} s_{d}) {val_smt})", program.state.0));
            }
            writeln!(pre_tail, "(assert {})", smt_and(&pre_eqs));

            let s_d = format!("s_{d}");
            let mut post_tail = Source::default();
            if let Some(post_smts) = &post_field_smts {
                // Taking the CTI's failing step `s_d -> s_post` requires `s_d` (and the step into
                // it, if `d > 0`) to be explored; `s_post` itself is checked even if it violates
                // constraints, per RFD0001. When `post` is `None` (`SafetyInvariant`), `s_d` itself
                // is the checked violating state, so neither constraint is asserted on `s_d`.
                if d > 0 {
                    append_step_constraints(enc, &mut post_tail, d);
                }
                append_state_constraints(enc, &mut post_tail, d);
                // Distinct step tag avoids colliding with `s_{d+1}` declared in `base_script`
                // on the next incremental iteration.
                let post_step = 100_000 + d;
                let _ = append_step(enc, &mut post_tail, &post_branches, Some(&s_d), post_step);
                let checking_typeok = matches!(target, Some(TriageTarget::StateTypeOk));
                if enc.state_typeok && !checking_typeok {
                    writeln!(post_tail, "(assert (typeok_{state_ty_idx} s_{post_step}))");
                }
                let mut post_eqs = Vec::with_capacity(post_smts.len());
                for (fi, val_smt) in post_smts.iter().enumerate() {
                    post_eqs
                        .push(format!("(= (T_{}_f{fi} s_{post_step}) {val_smt})", program.state.0));
                }
                writeln!(post_tail, "(assert {})", smt_and(&post_eqs));
                let s_post = format!("s_{post_step}");
                match target {
                    Some(TriageTarget::StepPred(pred)) => {
                        let smt = replace_ident(
                            &replace_ident(&pred.smt, "s_cur", &s_d),
                            "s_next",
                            &s_post,
                        );
                        writeln!(post_tail, "(assert (and (not (= {s_d} {s_post})) (not {smt})))");
                    }
                    Some(TriageTarget::StatePred(pred)) => {
                        let smt = replace_ident(&pred.smt, "s_cur", &s_post);
                        writeln!(post_tail, "(assert (not {smt}))");
                    }
                    Some(TriageTarget::StateTypeOk) if enc.state_typeok => {
                        writeln!(post_tail, "(assert (not (typeok_{state_ty_idx} {s_post})))");
                    }
                    Some(TriageTarget::StateTypeOk) | None => {}
                }
            } else if let Some(TriageTarget::StatePred(pred)) = target {
                let smt = replace_ident(&pred.smt, "s_cur", &s_d);
                writeln!(pre_tail, "(assert (not {smt}))");
            }

            let check = if use_inc {
                let pop_res = if pushed {
                    pushed = false;
                    session.send("(pop 1)\n")
                } else {
                    Ok(())
                };
                // Two-stage incremental check: verify `s_d == pre` first without encoding
                // `s_d -> s_post`; only append `post_tail` when `pre` is actually reachable at `d`.
                let pre_check = pop_res
                    .and_then(|()| {
                        let delta = &base_script[synced_len..];
                        synced_len = base_script.len();
                        if delta.is_empty() { Ok(()) } else { session.send(delta) }
                    })
                    .and_then(|()| {
                        pushed = true;
                        session.send("(push 1)\n")
                    })
                    .and_then(|()| session.send(&pre_tail))
                    .and_then(|()| session.check_sat());
                match pre_check {
                    Ok(CheckSat::Sat) if !post_tail.is_empty() => {
                        session.send(&post_tail).and_then(|()| session.check_sat())
                    }
                    other => other,
                }
            } else {
                session
                    .reset()
                    .and_then(|()| session.send(&base_script))
                    .and_then(|()| session.send(&pre_tail))
                    .and_then(|()| session.send(&post_tail))
                    .and_then(|()| session.check_sat())
            };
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

        // Only claim `Unreachable` when abstract sorts were not restricted to a fixed finite
        // cardinality (concrete models, or abstract models solved uninstantiated across all sizes).
        if abstract_card.is_none() {
            return Some(CtiReachability::Unreachable { depth: options.max_depth });
        }
    }

    None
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

/// Depth-independent pre-computed state for RFD0027 extended temporal properties in BMC.
struct TemporalExtState {
    /// For each `GuaranteesProp`, `true` iff `∃ s: State. InitE(s)` is satisfiable.
    guarantees_env_sat: Vec<bool>,
    /// For each `ExistsVarProp`, `true` iff hidden-only steps `(s, v_i) -> (s, v_j)` (`i != j`)
    /// may be satisfiable (requiring exact `StutterReach` closure).
    exists_var_hidden_steps: Vec<bool>,
}

fn init_temporal_ext_state(
    enc: &Encoded<'_>,
    solver: Solver,
    session: &mut Session,
    preamble_with_assumptions: &str,
    state_ty: usize,
) -> Result<Result<TemporalExtState, SymbolicOutcome>, String> {
    let mut guarantees_env_sat = Vec::with_capacity(enc.guarantees_props.len());
    for g in &enc.guarantees_props {
        match check_guarantees_env_init_sat(
            enc,
            solver,
            session,
            preamble_with_assumptions,
            state_ty,
            g,
        )? {
            CheckSat::Sat => guarantees_env_sat.push(true),
            CheckSat::Unsat => guarantees_env_sat.push(false),
            CheckSat::Unknown(reason) => {
                return Ok(Err(SymbolicOutcome::Unknown { depth: 0, reason }));
            }
        }
    }

    let mut exists_var_hidden_steps = Vec::with_capacity(enc.exists_var_props.len());
    for (ei, ev) in enc.exists_var_props.iter().enumerate() {
        let has_hidden = check_exists_var_hidden_steps(
            enc,
            solver,
            session,
            preamble_with_assumptions,
            state_ty,
            ei,
            ev,
        )?;
        exists_var_hidden_steps.push(has_hidden);
    }

    Ok(Ok(TemporalExtState { guarantees_env_sat, exists_var_hidden_steps }))
}

fn check_guarantees_env_init_sat(
    enc: &Encoded<'_>,
    solver: Solver,
    session: &mut Session,
    preamble_with_assumptions: &str,
    state_ty: usize,
    g: &GuaranteesProp,
) -> Result<CheckSat, String> {
    let mut extra = Source::default();
    writeln!(extra, "(declare-const s_cur {})", enc.state_sort);
    if enc.state_typeok {
        writeln!(extra, "(assert (typeok_{state_ty} s_cur))");
    }
    for sk in &g.env_init.skolems {
        sk.declare(&mut extra);
    }
    for ax in &g.env_init.axioms {
        writeln!(extra, "(assert {ax})");
    }
    writeln!(extra, "(assert {})", g.env_init.smt);
    let (sat, _) = run_query(enc, solver, session, preamble_with_assumptions, &extra, false)?;
    Ok(sat)
}

fn check_exists_var_hidden_steps(
    enc: &Encoded<'_>,
    solver: Solver,
    session: &mut Session,
    preamble_with_assumptions: &str,
    state_ty: usize,
    ei: usize,
    ev: &ExistsVarProp,
) -> Result<bool, String> {
    let k = ev.elems.len();
    if k <= 1 {
        return Ok(false);
    }
    let mut extra = Source::default();
    writeln!(extra, "(declare-const s_hs {})", enc.state_sort);
    if enc.state_typeok {
        writeln!(extra, "(assert (typeok_{state_ty} s_hs))");
    }
    for sk in &ev.dom_skolems {
        sk.declare(&mut extra);
    }
    for ax in &ev.dom_axioms {
        writeln!(extra, "(assert {ax})");
    }
    let mut disj = Vec::with_capacity(k * (k - 1));
    for i in 0..k {
        for j in 0..k {
            if i == j {
                continue;
            }
            let tag = format!("evhs_{ei}_{i}_{j}");
            let step = eval_exists_var_step(ev, "s_hs", "s_hs", i, j, "", &tag, &mut extra);
            disj.push(step);
        }
    }
    writeln!(extra, "(assert {})", smt_or(&disj));
    let (sat, _) = run_query(enc, solver, session, preamble_with_assumptions, &extra, false)?;
    Ok(!matches!(sat, CheckSat::Unsat))
}

#[allow(clippy::too_many_arguments)]
fn check_temporal_ext_depth_0(
    enc: &Encoded<'_>,
    solver: Solver,
    session: &mut Session,
    inc: &mut IncCursor,
    base_script: &mut Source,
    step_branch_args: &[StepBranchArgs],
    discharges: &InductiveDischarges,
    ext: &TemporalExtState,
    max_depth: usize,
) -> Result<Option<SymbolicOutcome>, String> {
    // 1. `guarantees(F, G)` at depth 0: if `InitE` is satisfiable, check `InitM(s_0)` and
    //    initialize `env_ok_0 = InitE(s_0)`.
    for (gi, g) in enc.guarantees_props.iter().enumerate() {
        if !ext.guarantees_env_sat[gi] {
            continue;
        }
        if let Some(outcome) = check_state_pred(
            enc,
            solver,
            session,
            inc,
            base_script,
            &g.sys_init,
            0,
            step_branch_args,
            true,
            discharges,
        )? {
            return Ok(Some(outcome));
        }
        if max_depth >= 1 {
            // Check well-definedness of `env_init` on `s_0` if needed.
            if (!g.env_init.choose_defined.is_empty() || !g.env_init.eval_checks.is_empty())
                && let Some(outcome) = check_pred_wd_only(
                    enc,
                    solver,
                    session,
                    inc,
                    base_script,
                    &g.env_init,
                    "s_0",
                    None,
                    &format!("_gewd0_{gi}"),
                    0,
                    step_branch_args,
                    Some(g.span),
                )?
            {
                return Ok(Some(outcome));
            }
            let tag = format!("_ge0_{gi}");
            let mut smt = replace_ident(&g.env_init.smt, "s_cur", "s_0");
            for sk in &g.env_init.skolems {
                let sk_d = format!("{}{tag}", sk.name);
                sk.declare_as(&sk_d, base_script);
                smt = replace_ident(&smt, &sk.name, &sk_d);
            }
            for ax in &g.env_init.axioms {
                let mut a = replace_ident(ax, "s_cur", "s_0");
                for sk in &g.env_init.skolems {
                    a = replace_ident(&a, &sk.name, &format!("{}{tag}", sk.name));
                }
                writeln!(base_script, "(assert {a})");
            }
            writeln!(base_script, "(declare-const __env_ok_{gi}_0 Bool)");
            writeln!(base_script, "(assert (= __env_ok_{gi}_0 {smt}))");
        }
    }

    // 2. `forall_var` at depth 0: check binder domain WD, `init_preds`, and `inv_preds`.
    for (fi, fv) in enc.forall_var_props.iter().enumerate() {
        if let Some(outcome) = check_forall_var_binder_wd(
            enc,
            solver,
            session,
            inc,
            base_script,
            fi,
            fv,
            step_branch_args,
        )? {
            return Ok(Some(outcome));
        }
        if let Some(outcome) = check_forall_var_state_preds(
            enc,
            solver,
            session,
            inc,
            base_script,
            fi,
            fv,
            0,
            true,
            step_branch_args,
        )? {
            return Ok(Some(outcome));
        }
    }

    // 3. `exists_var` at depth 0: compute belief set `B_0` and check non-emptiness.
    for (ei, ev) in enc.exists_var_props.iter().enumerate() {
        let k = ev.elems.len();
        if k == 0 {
            // Empty domain: violated on any reachable initial state `s_0`.
            match inc.run_query(enc, solver, session, base_script, "(assert true)\n", true)? {
                (CheckSat::Unsat, _) => continue,
                (CheckSat::Sat, card) => {
                    let trace =
                        decode_trace(enc, session, 0, step_branch_args, card).unwrap_or_default();
                    return Ok(Some(SymbolicOutcome::PropertyViolated {
                        name: ev.name.clone(),
                        trace,
                    }));
                }
                (CheckSat::Unknown(reason), _) => {
                    return Ok(Some(SymbolicOutcome::Unknown { depth: 0, reason }));
                }
            }
        }
        let dom_tag = format!("_evd_{ei}");
        for sk in &ev.dom_skolems {
            sk.declare_as(&format!("{}{dom_tag}", sk.name), base_script);
        }
        for ax in &ev.dom_axioms {
            let mut a = ax.clone();
            for sk in &ev.dom_skolems {
                a = replace_ident(&a, &sk.name, &format!("{}{dom_tag}", sk.name));
            }
            writeln!(base_script, "(assert {a})");
        }
        let has_hidden = ext.exists_var_hidden_steps[ei];
        let raw_prefix = if has_hidden { format!("__evr_{ei}_0") } else { format!("__evb_{ei}_0") };
        for j in 0..k {
            if (!ev.init_pred.choose_defined.is_empty() || !ev.init_pred.eval_checks.is_empty())
                && let Some(outcome) = check_exists_var_init_wd(
                    enc,
                    solver,
                    session,
                    inc,
                    base_script,
                    ev,
                    ei,
                    j,
                    &dom_tag,
                    step_branch_args,
                )?
            {
                return Ok(Some(outcome));
            }
            let tag = format!("evi_{ei}_0_{j}");
            let init_expr = eval_exists_var_init(ev, "s_0", j, &dom_tag, &tag, base_script);
            writeln!(base_script, "(declare-const {raw_prefix}_{j} Bool)");
            writeln!(base_script, "(assert (= {raw_prefix}_{j} {init_expr}))");
        }
        if has_hidden {
            append_exists_var_stutter_closure(ev, ei, 0, "s_0", &dom_tag, base_script);
        }
        let all_empty: Vec<String> = (0..k).map(|j| format!("(not __evb_{ei}_0_{j})")).collect();
        let cmd = format!("(assert {})\n", smt_and(&all_empty));
        match inc.run_query(enc, solver, session, base_script, &cmd, true)? {
            (CheckSat::Unsat, _) => {
                let any_live: Vec<String> = (0..k).map(|j| format!("__evb_{ei}_0_{j}")).collect();
                writeln!(base_script, "(assert {})", smt_or(&any_live));
            }
            (CheckSat::Sat, card) => {
                let trace =
                    decode_trace(enc, session, 0, step_branch_args, card).unwrap_or_default();
                return Ok(Some(SymbolicOutcome::PropertyViolated {
                    name: ev.name.clone(),
                    trace,
                }));
            }
            (CheckSat::Unknown(reason), _) => {
                return Ok(Some(SymbolicOutcome::Unknown { depth: 0, reason }));
            }
        }
    }

    Ok(None)
}

#[allow(clippy::too_many_arguments)]
fn check_temporal_ext_depth_step(
    enc: &Encoded<'_>,
    solver: Solver,
    session: &mut Session,
    inc: &mut IncCursor,
    base_script: &mut Source,
    prev_base_len: usize,
    d: usize,
    max_depth: usize,
    step_branch_args: &[StepBranchArgs],
    ext: &TemporalExtState,
) -> Result<Option<SymbolicOutcome>, String> {
    let s_prev = format!("s_{}", d - 1);
    let s_d = format!("s_{d}");

    // 1. `guarantees(F, G)` at depth `d >= 1`: check `env_ok_{d-1} /\ s_d != s_{d-1} => StepM`,
    //    then advance `env_ok_d = env_ok_{d-1} /\ (s_d == s_{d-1} \/ StepE)`.
    for (gi, g) in enc.guarantees_props.iter().enumerate() {
        if !ext.guarantees_env_sat[gi] {
            continue;
        }
        let mut prefix = Source::default();
        writeln!(prefix, "(assert __env_ok_{gi}_{})", d - 1);
        writeln!(prefix, "(assert (not (= {s_prev} {s_d})))");
        let tag = format!("_gs{d}_{gi}");
        let mut smt = replace_ident(&g.sys_step.smt, "s_cur", &s_prev);
        smt = replace_ident(&smt, "s_next", &s_d);
        for sk in &g.sys_step.skolems {
            let sk_d = format!("{}{tag}", sk.name);
            sk.declare_as(&sk_d, &mut prefix);
            smt = replace_ident(&smt, &sk.name, &sk_d);
        }
        for ax in &g.sys_step.axioms {
            let mut a = replace_ident(ax, "s_cur", &s_prev);
            a = replace_ident(&a, "s_next", &s_d);
            for sk in &g.sys_step.skolems {
                a = replace_ident(&a, &sk.name, &format!("{}{tag}", sk.name));
            }
            writeln!(prefix, "(assert {a})");
        }
        if let Some(outcome) = check_pred_wd_with_prefix(
            enc,
            solver,
            session,
            inc,
            base_script,
            &prefix,
            &g.sys_step,
            &s_prev,
            Some(&s_d),
            &tag,
            d,
            step_branch_args,
            Some(g.span),
        )? {
            return Ok(Some(outcome));
        }
        let cmd = format!("{prefix}(assert (not {smt}))\n");
        match inc.run_query(enc, solver, session, base_script, &cmd, true)? {
            (CheckSat::Unsat, _) => {}
            (CheckSat::Sat, card) => {
                let trace =
                    decode_trace(enc, session, d, step_branch_args, card).unwrap_or_default();
                return Ok(Some(SymbolicOutcome::PropertyViolated { name: g.name.clone(), trace }));
            }
            (CheckSat::Unknown(reason), _) => {
                return Ok(Some(SymbolicOutcome::Unknown { depth: d, reason }));
            }
        }

        if d < max_depth {
            if !g.env_step.choose_defined.is_empty() || !g.env_step.eval_checks.is_empty() {
                let mut e_prefix = Source::default();
                writeln!(e_prefix, "(assert __env_ok_{gi}_{})", d - 1);
                writeln!(e_prefix, "(assert (not (= {s_prev} {s_d})))");
                let etag = format!("_gewd{d}_{gi}");
                for sk in &g.env_step.skolems {
                    sk.declare_as(&format!("{}{etag}", sk.name), &mut e_prefix);
                }
                for ax in &g.env_step.axioms {
                    let mut a = replace_ident(ax, "s_cur", &s_prev);
                    a = replace_ident(&a, "s_next", &s_d);
                    for sk in &g.env_step.skolems {
                        a = replace_ident(&a, &sk.name, &format!("{}{etag}", sk.name));
                    }
                    writeln!(e_prefix, "(assert {a})");
                }
                if let Some(outcome) = check_pred_wd_with_prefix(
                    enc,
                    solver,
                    session,
                    inc,
                    base_script,
                    &e_prefix,
                    &g.env_step,
                    &s_prev,
                    Some(&s_d),
                    &etag,
                    d,
                    step_branch_args,
                    Some(g.span),
                )? {
                    return Ok(Some(outcome));
                }
            }
            let etag = format!("_ges{d}_{gi}");
            let mut env_smt = replace_ident(&g.env_step.smt, "s_cur", &s_prev);
            env_smt = replace_ident(&env_smt, "s_next", &s_d);
            for sk in &g.env_step.skolems {
                let sk_d = format!("{}{etag}", sk.name);
                sk.declare_as(&sk_d, base_script);
                env_smt = replace_ident(&env_smt, &sk.name, &sk_d);
            }
            for ax in &g.env_step.axioms {
                let mut a = replace_ident(ax, "s_cur", &s_prev);
                a = replace_ident(&a, "s_next", &s_d);
                for sk in &g.env_step.skolems {
                    a = replace_ident(&a, &sk.name, &format!("{}{etag}", sk.name));
                }
                writeln!(base_script, "(assert {a})");
            }
            writeln!(base_script, "(declare-const __env_ok_{gi}_{d} Bool)");
            writeln!(
                base_script,
                "(assert (= __env_ok_{gi}_{d} (and __env_ok_{gi}_{} (or (= {s_prev} {s_d}) {env_smt}))))",
                d - 1
            );
        }
    }

    // 2. `forall_var` at depth `d >= 1`: check `inv_preds` at `s_d`, concrete `step_preds` on
    //    `(s_{d-1}, s_d)`, and visible-stutter `step_preds` on `(s_{d-1}, s_{d-1})`.
    for (fi, fv) in enc.forall_var_props.iter().enumerate() {
        if let Some(outcome) = check_forall_var_state_preds(
            enc,
            solver,
            session,
            inc,
            base_script,
            fi,
            fv,
            d,
            false,
            step_branch_args,
        )? {
            return Ok(Some(outcome));
        }
        for (si, sp) in fv.step_preds.iter().enumerate() {
            let tag = format!("_fvs{d}_{fi}_{si}");
            let mut prefix = Source::default();
            let mut stut_eqs = vec![format!("(= {s_prev} {s_d})")];
            for (bi, b) in fv.binders.iter().enumerate() {
                declare_forall_binder_pair(b, &format!("{tag}_b{bi}"), &mut prefix, &mut stut_eqs);
            }
            writeln!(prefix, "(assert (not {}))", smt_and(&stut_eqs));
            let smt = instantiate_forall_pred(sp, fv, &s_prev, Some(&s_d), &tag, &mut prefix);
            if let Some(outcome) = check_forall_pred_wd(
                enc,
                solver,
                session,
                inc,
                base_script,
                &prefix,
                sp,
                fv,
                &s_prev,
                Some(&s_d),
                &tag,
                d,
                step_branch_args,
                false,
            )? {
                return Ok(Some(outcome));
            }
            let cmd = format!("{prefix}(assert (not {smt}))\n");
            match inc.run_query(enc, solver, session, base_script, &cmd, true)? {
                (CheckSat::Unsat, _) => {}
                (CheckSat::Sat, card) => {
                    let trace =
                        decode_trace(enc, session, d, step_branch_args, card).unwrap_or_default();
                    return Ok(Some(SymbolicOutcome::PropertyViolated {
                        name: fv.name.clone(),
                        trace,
                    }));
                }
                (CheckSat::Unknown(reason), _) => {
                    return Ok(Some(SymbolicOutcome::Unknown { depth: d, reason }));
                }
            }
        }
    }
    if enc.forall_var_props.iter().any(|fv| !fv.step_preds.is_empty())
        && let Some(outcome) = check_forall_var_visible_stutter(
            enc,
            solver,
            session,
            inc,
            &base_script.as_str()[..prev_base_len],
            d,
            step_branch_args,
        )?
    {
        return Ok(Some(outcome));
    }

    // 3. `exists_var` at depth `d >= 1`: propagate belief set `B_{d-1} -> B_d` and check non-empty.
    for (ei, ev) in enc.exists_var_props.iter().enumerate() {
        let k = ev.elems.len();
        if k == 0 {
            continue;
        }
        let dom_tag = format!("_evd_{ei}");
        let has_hidden = ext.exists_var_hidden_steps[ei];
        let raw_prefix =
            if has_hidden { format!("__evr_{ei}_{d}") } else { format!("__evb_{ei}_{d}") };
        for j in 0..k {
            let mut disj = Vec::with_capacity(k);
            for i in 0..k {
                if (!ev.step_pred.choose_defined.is_empty() || !ev.step_pred.eval_checks.is_empty())
                    && let Some(outcome) = check_exists_var_step_wd(
                        enc,
                        solver,
                        session,
                        inc,
                        base_script,
                        ev,
                        ei,
                        d,
                        &s_prev,
                        &s_d,
                        i,
                        j,
                        &dom_tag,
                        step_branch_args,
                    )?
                {
                    return Ok(Some(outcome));
                }
                let tag = format!("evs_{ei}_{d}_{i}_{j}");
                let raw =
                    eval_exists_var_step(ev, &s_prev, &s_d, i, j, &dom_tag, &tag, base_script);
                let step_ok = if i == j { format!("(or (= {s_prev} {s_d}) {raw})") } else { raw };
                disj.push(format!("(and __evb_{ei}_{}_{i} {step_ok})", d - 1));
            }
            writeln!(base_script, "(declare-const {raw_prefix}_{j} Bool)");
            writeln!(base_script, "(assert (= {raw_prefix}_{j} {}))", smt_or(&disj));
        }
        if has_hidden {
            append_exists_var_stutter_closure(ev, ei, d, &s_d, &dom_tag, base_script);
        }
        let all_empty: Vec<String> = (0..k).map(|j| format!("(not __evb_{ei}_{d}_{j})")).collect();
        let cmd = format!("(assert {})\n", smt_and(&all_empty));
        match inc.run_query(enc, solver, session, base_script, &cmd, true)? {
            (CheckSat::Unsat, _) => {
                let any_live: Vec<String> = (0..k).map(|j| format!("__evb_{ei}_{d}_{j}")).collect();
                writeln!(base_script, "(assert {})", smt_or(&any_live));
            }
            (CheckSat::Sat, card) => {
                let trace =
                    decode_trace(enc, session, d, step_branch_args, card).unwrap_or_default();
                return Ok(Some(SymbolicOutcome::PropertyViolated {
                    name: ev.name.clone(),
                    trace,
                }));
            }
            (CheckSat::Unknown(reason), _) => {
                return Ok(Some(SymbolicOutcome::Unknown { depth: d, reason }));
            }
        }
    }

    Ok(None)
}

#[allow(clippy::too_many_arguments)]
fn check_forall_var_state_preds(
    enc: &Encoded<'_>,
    solver: Solver,
    session: &mut Session,
    inc: &mut IncCursor,
    base_script: &str,
    fi: usize,
    fv: &ForallVarProp,
    d: usize,
    include_init: bool,
    step_branch_args: &[StepBranchArgs],
) -> Result<Option<SymbolicOutcome>, String> {
    let s_d = format!("s_{d}");
    let preds: Vec<&NamedPred> = if include_init {
        fv.init_preds.iter().chain(&fv.inv_preds).collect()
    } else {
        fv.inv_preds.iter().collect()
    };
    for (pi, pred) in preds.into_iter().enumerate() {
        let tag = format!("_fvp{d}_{fi}_{pi}");
        let mut prefix = Source::default();
        for (bi, b) in fv.binders.iter().enumerate() {
            declare_forall_binder_single(b, &format!("{tag}_b{bi}"), &mut prefix);
        }
        let smt = instantiate_forall_pred(pred, fv, &s_d, None, &tag, &mut prefix);
        if let Some(outcome) = check_forall_pred_wd(
            enc,
            solver,
            session,
            inc,
            base_script,
            &prefix,
            pred,
            fv,
            &s_d,
            None,
            &tag,
            d,
            step_branch_args,
            false,
        )? {
            return Ok(Some(outcome));
        }
        let cmd = format!("{prefix}(assert (not {smt}))\n");
        match inc.run_query(enc, solver, session, base_script, &cmd, true)? {
            (CheckSat::Unsat, _) => {}
            (CheckSat::Sat, card) => {
                let trace =
                    decode_trace(enc, session, d, step_branch_args, card).unwrap_or_default();
                return Ok(Some(SymbolicOutcome::PropertyViolated {
                    name: fv.name.clone(),
                    trace,
                }));
            }
            (CheckSat::Unknown(reason), _) => {
                return Ok(Some(SymbolicOutcome::Unknown { depth: d, reason }));
            }
        }
    }
    Ok(None)
}

#[allow(clippy::too_many_arguments)]
fn check_forall_var_visible_stutter(
    enc: &Encoded<'_>,
    solver: Solver,
    session: &mut Session,
    inc: &mut IncCursor,
    prev_base_script: &str,
    d: usize,
    step_branch_args: &[StepBranchArgs],
) -> Result<Option<SymbolicOutcome>, String> {
    let s_prev = format!("s_{}", d - 1);
    for (fi, fv) in enc.forall_var_props.iter().enumerate() {
        if fv.step_preds.is_empty() || !fv.binders.iter().any(|b| !b.rigid) {
            continue;
        }
        for (si, sp) in fv.step_preds.iter().enumerate() {
            let tag = format!("_fvst{d}_{fi}_{si}");
            let mut prefix = Source::default();
            let mut hidden_eqs = Vec::new();
            for (bi, b) in fv.binders.iter().enumerate() {
                declare_forall_binder_pair(
                    b,
                    &format!("{tag}_b{bi}"),
                    &mut prefix,
                    &mut hidden_eqs,
                );
            }
            writeln!(prefix, "(assert (not {}))", smt_and(&hidden_eqs));
            let smt = instantiate_forall_pred(sp, fv, &s_prev, Some(&s_prev), &tag, &mut prefix);
            if let Some(outcome) = check_forall_pred_wd(
                enc,
                solver,
                session,
                inc,
                prev_base_script,
                &prefix,
                sp,
                fv,
                &s_prev,
                Some(&s_prev),
                &tag,
                d,
                step_branch_args,
                true,
            )? {
                return Ok(Some(outcome));
            }
            let cmd = format!("{prefix}(assert (not {smt}))\n");
            match inc.run_query(enc, solver, session, prev_base_script, &cmd, true)? {
                (CheckSat::Unsat, _) => {}
                (CheckSat::Sat, card) => {
                    let mut trace = decode_trace(enc, session, d - 1, step_branch_args, card)
                        .unwrap_or_default();
                    if let Some(last) = trace.last().cloned() {
                        trace.push(DecodedState {
                            fields: last.fields,
                            action: None,
                            args: Vec::new(),
                        });
                    }
                    return Ok(Some(SymbolicOutcome::PropertyViolated {
                        name: fv.name.clone(),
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

fn declare_forall_binder_single(b: &crate::encode::ForallVarBinder, tag: &str, out: &mut Source) {
    let mut dom = b.domain_pred.clone();
    for sk in &b.skolems {
        let sk_n = format!("{}{tag}", sk.name);
        sk.declare_as(&sk_n, out);
        dom = replace_ident(&dom, &sk.name, &sk_n);
    }
    for ax in &b.axioms {
        let mut a = ax.clone();
        for sk in &b.skolems {
            a = replace_ident(&a, &sk.name, &format!("{}{tag}", sk.name));
        }
        writeln!(out, "(assert {a})");
    }
    let pre = format!("{}{tag}", b.pre_var);
    writeln!(out, "(declare-const {pre} {})", b.sort);
    if dom != "true" {
        writeln!(out, "(assert {})", replace_ident(&dom, "__fv", &pre));
    }
}

fn declare_forall_binder_pair(
    b: &crate::encode::ForallVarBinder,
    tag: &str,
    out: &mut Source,
    hidden_eqs: &mut Vec<String>,
) {
    let mut dom = b.domain_pred.clone();
    for sk in &b.skolems {
        let sk_n = format!("{}{tag}", sk.name);
        sk.declare_as(&sk_n, out);
        dom = replace_ident(&dom, &sk.name, &sk_n);
    }
    for ax in &b.axioms {
        let mut a = ax.clone();
        for sk in &b.skolems {
            a = replace_ident(&a, &sk.name, &format!("{}{tag}", sk.name));
        }
        writeln!(out, "(assert {a})");
    }
    let pre = format!("{}{tag}", b.pre_var);
    writeln!(out, "(declare-const {pre} {})", b.sort);
    if dom != "true" {
        writeln!(out, "(assert {})", replace_ident(&dom, "__fv", &pre));
    }
    if !b.rigid {
        let post = format!("{}{tag}", b.post_var);
        writeln!(out, "(declare-const {post} {})", b.sort);
        if dom != "true" {
            writeln!(out, "(assert {})", replace_ident(&dom, "__fv", &post));
        }
        hidden_eqs.push(format!("(= {pre} {post})"));
    }
}

fn rename_forall_expr(
    raw: &str,
    pred: &NamedPred,
    fv: &ForallVarProp,
    cur_var: &str,
    next_var: Option<&str>,
    tag: &str,
) -> String {
    let mut s = replace_ident(raw, "s_cur", cur_var);
    if let Some(nv) = next_var {
        s = replace_ident(&s, "s_next", nv);
    }
    for (bi, b) in fv.binders.iter().enumerate() {
        let btag = format!("{tag}_b{bi}");
        s = replace_ident(&s, &b.pre_var, &format!("{}{btag}", b.pre_var));
        if !b.rigid && next_var.is_some() {
            s = replace_ident(&s, &b.post_var, &format!("{}{btag}", b.post_var));
        }
    }
    for sk in &pred.skolems {
        s = replace_ident(&s, &sk.name, &format!("{}{tag}", sk.name));
    }
    s
}

fn instantiate_forall_pred(
    pred: &NamedPred,
    fv: &ForallVarProp,
    cur_var: &str,
    next_var: Option<&str>,
    tag: &str,
    out: &mut Source,
) -> String {
    for sk in &pred.skolems {
        sk.declare_as(&format!("{}{tag}", sk.name), out);
    }
    for ax in &pred.axioms {
        let a = rename_forall_expr(ax, pred, fv, cur_var, next_var, tag);
        writeln!(out, "(assert {a})");
    }
    rename_forall_expr(&pred.smt, pred, fv, cur_var, next_var, tag)
}

#[allow(clippy::too_many_arguments)]
fn check_forall_pred_wd(
    enc: &Encoded<'_>,
    solver: Solver,
    session: &mut Session,
    inc: &mut IncCursor,
    base_script: &str,
    prefix: &str,
    pred: &NamedPred,
    fv: &ForallVarProp,
    cur_var: &str,
    next_var: Option<&str>,
    tag: &str,
    d: usize,
    step_branch_args: &[StepBranchArgs],
    stutter_trace: bool,
) -> Result<Option<SymbolicOutcome>, String> {
    let decode_d = if stutter_trace { d - 1 } else { d };
    if !pred.choose_defined.is_empty() {
        let defs: Vec<String> = pred
            .choose_defined
            .iter()
            .map(|c| rename_forall_expr(c, pred, fv, cur_var, next_var, tag))
            .collect();
        let cmd = format!("{prefix}(assert (not {}))\n", smt_and(&defs));
        match inc.run_query(enc, solver, session, base_script, &cmd, true)? {
            (CheckSat::Unsat, _) => {}
            (CheckSat::Sat, card) => {
                let trace = decode_trace(enc, session, decode_d, step_branch_args, card)
                    .unwrap_or_default();
                return Ok(Some(SymbolicOutcome::Error {
                    message: format!(
                        "in property {}: choose found no element for which its condition holds",
                        fv.name
                    ),
                    span: Some(fv.span),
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
            let sr = rename_forall_expr(simple, pred, fv, cur_var, next_var, tag);
            let fast_cmd = format!("{prefix}(assert (not {sr}))\n");
            if let Ok((CheckSat::Unsat, _)) =
                inc.run_query(enc, solver, session, base_script, &fast_cmd, false)
            {
                continue;
            }
        }
        let r = rename_forall_expr(&ev.smt, pred, fv, cur_var, next_var, tag);
        let cmd = format!("{prefix}(assert (not {r}))\n");
        match inc.run_query(enc, solver, session, base_script, &cmd, !ev.uncertain_order)? {
            (CheckSat::Unsat, _) => {}
            (CheckSat::Sat, card) => {
                if ev.uncertain_order {
                    return Ok(Some(SymbolicOutcome::Unknown {
                        depth: d,
                        reason: format!("evaluation order: {}", ev.reason),
                    }));
                }
                let trace = decode_trace(enc, session, decode_d, step_branch_args, card)
                    .unwrap_or_default();
                return Ok(Some(SymbolicOutcome::Error {
                    message: format!("in property {}: {}", fv.name, ev.reason),
                    span: ev.span.or(Some(fv.span)),
                    trace,
                }));
            }
            (CheckSat::Unknown(reason), _) => {
                return Ok(Some(SymbolicOutcome::Unknown { depth: d, reason }));
            }
        }
    }
    Ok(None)
}

#[allow(clippy::too_many_arguments)]
fn check_pred_wd_only(
    enc: &Encoded<'_>,
    solver: Solver,
    session: &mut Session,
    inc: &mut IncCursor,
    base_script: &str,
    pred: &NamedPred,
    cur_var: &str,
    next_var: Option<&str>,
    tag: &str,
    d: usize,
    step_branch_args: &[StepBranchArgs],
    span: Option<Span>,
) -> Result<Option<SymbolicOutcome>, String> {
    let mut prefix = Source::default();
    for sk in &pred.skolems {
        sk.declare_as(&format!("{}{tag}", sk.name), &mut prefix);
    }
    for ax in &pred.axioms {
        let mut a = replace_ident(ax, "s_cur", cur_var);
        if let Some(nv) = next_var {
            a = replace_ident(&a, "s_next", nv);
        }
        for sk in &pred.skolems {
            a = replace_ident(&a, &sk.name, &format!("{}{tag}", sk.name));
        }
        writeln!(prefix, "(assert {a})");
    }
    check_pred_wd_with_prefix(
        enc,
        solver,
        session,
        inc,
        base_script,
        &prefix,
        pred,
        cur_var,
        next_var,
        tag,
        d,
        step_branch_args,
        span,
    )
}

#[allow(clippy::too_many_arguments)]
fn check_pred_wd_with_prefix(
    enc: &Encoded<'_>,
    solver: Solver,
    session: &mut Session,
    inc: &mut IncCursor,
    base_script: &str,
    prefix: &str,
    pred: &NamedPred,
    cur_var: &str,
    next_var: Option<&str>,
    tag: &str,
    d: usize,
    step_branch_args: &[StepBranchArgs],
    span: Option<Span>,
) -> Result<Option<SymbolicOutcome>, String> {
    let rename = |raw: &str| {
        let mut s = replace_ident(raw, "s_cur", cur_var);
        if let Some(nv) = next_var {
            s = replace_ident(&s, "s_next", nv);
        }
        for sk in &pred.skolems {
            s = replace_ident(&s, &sk.name, &format!("{}{tag}", sk.name));
        }
        s
    };
    if !pred.choose_defined.is_empty() {
        let defs: Vec<String> = pred.choose_defined.iter().map(|c| rename(c)).collect();
        let cmd = format!("{prefix}(assert (not {}))\n", smt_and(&defs));
        match inc.run_query(enc, solver, session, base_script, &cmd, true)? {
            (CheckSat::Unsat, _) => {}
            (CheckSat::Sat, card) => {
                let trace =
                    decode_trace(enc, session, d, step_branch_args, card).unwrap_or_default();
                return Ok(Some(SymbolicOutcome::Error {
                    message: format!(
                        "in property {}: choose found no element for which its condition holds",
                        pred.name
                    ),
                    span,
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
            let sr = rename(simple);
            let fast_cmd = format!("{prefix}(assert (not {sr}))\n");
            if let Ok((CheckSat::Unsat, _)) =
                inc.run_query(enc, solver, session, base_script, &fast_cmd, false)
            {
                continue;
            }
        }
        let r = rename(&ev.smt);
        let cmd = format!("{prefix}(assert (not {r}))\n");
        match inc.run_query(enc, solver, session, base_script, &cmd, !ev.uncertain_order)? {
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
                    message: format!("in property {}: {}", pred.name, ev.reason),
                    span: ev.span.or(span),
                    trace,
                }));
            }
            (CheckSat::Unknown(reason), _) => {
                return Ok(Some(SymbolicOutcome::Unknown { depth: d, reason }));
            }
        }
    }
    Ok(None)
}

fn rename_dom_skolems(ev: &ExistsVarProp, s: &str, dom_tag: &str) -> String {
    if dom_tag.is_empty() || ev.dom_skolems.is_empty() {
        return s.to_owned();
    }
    let mut out = s.to_owned();
    for sk in &ev.dom_skolems {
        out = replace_ident(&out, &sk.name, &format!("{}{dom_tag}", sk.name));
    }
    out
}

fn eval_exists_var_init(
    ev: &ExistsVarProp,
    state_var: &str,
    j: usize,
    dom_tag: &str,
    tag: &str,
    out: &mut Source,
) -> String {
    let elem = &ev.elems[j];
    let vals: Vec<String> = elem.vals.iter().map(|v| rename_dom_skolems(ev, v, dom_tag)).collect();
    let guard = rename_dom_skolems(ev, &elem.guard, dom_tag);
    let body = if let Some(fname) = &ev.init_fn {
        if vals.is_empty() {
            format!("({fname} {state_var})")
        } else {
            format!("({fname} {state_var} {})", vals.join(" "))
        }
    } else {
        let subst = |raw: &str| {
            let mut s = replace_ident(raw, "s_cur", state_var);
            for ((pre_var, _, _), val) in ev.binders.iter().zip(&vals) {
                s = replace_ident(&s, pre_var, val);
            }
            s = rename_dom_skolems(ev, &s, dom_tag);
            for sk in &ev.init_pred.skolems {
                s = replace_ident(&s, &sk.name, &format!("{}_{tag}", sk.name));
            }
            s
        };
        for sk in &ev.init_pred.skolems {
            sk.declare_as(&format!("{}_{tag}", sk.name), out);
        }
        for ax in &ev.init_pred.axioms {
            writeln!(out, "(assert {})", subst(ax));
        }
        subst(&ev.init_pred.smt)
    };
    if guard == "true" { body } else { format!("(and {guard} {body})") }
}

#[allow(clippy::too_many_arguments)]
fn eval_exists_var_step(
    ev: &ExistsVarProp,
    cur_var: &str,
    next_var: &str,
    i: usize,
    j: usize,
    dom_tag: &str,
    tag: &str,
    out: &mut Source,
) -> String {
    let elem_i = &ev.elems[i];
    let elem_j = &ev.elems[j];
    let vals_i: Vec<String> =
        elem_i.vals.iter().map(|v| rename_dom_skolems(ev, v, dom_tag)).collect();
    let vals_j: Vec<String> =
        elem_j.vals.iter().map(|v| rename_dom_skolems(ev, v, dom_tag)).collect();
    let guard_i = rename_dom_skolems(ev, &elem_i.guard, dom_tag);
    let guard_j = rename_dom_skolems(ev, &elem_j.guard, dom_tag);
    let body = if let Some(fname) = &ev.step_fn {
        let mut args = vec![cur_var.to_owned(), next_var.to_owned()];
        args.extend(vals_i);
        args.extend(vals_j);
        format!("({fname} {})", args.join(" "))
    } else {
        let subst = |raw: &str| {
            let mut s = replace_ident(raw, "s_cur", cur_var);
            s = replace_ident(&s, "s_next", next_var);
            for ((pre_var, _, _), val) in ev.binders.iter().zip(&vals_i) {
                s = replace_ident(&s, pre_var, val);
            }
            for ((_, post_var, _), val) in ev.binders.iter().zip(&vals_j) {
                s = replace_ident(&s, post_var, val);
            }
            s = rename_dom_skolems(ev, &s, dom_tag);
            for sk in &ev.step_pred.skolems {
                s = replace_ident(&s, &sk.name, &format!("{}_{tag}", sk.name));
            }
            s
        };
        for sk in &ev.step_pred.skolems {
            sk.declare_as(&format!("{}_{tag}", sk.name), out);
        }
        for ax in &ev.step_pred.axioms {
            writeln!(out, "(assert {})", subst(ax));
        }
        subst(&ev.step_pred.smt)
    };
    let mut parts = Vec::with_capacity(3);
    if guard_i != "true" {
        parts.push(guard_i);
    }
    if guard_j != "true" {
        parts.push(guard_j);
    }
    parts.push(body);
    smt_and(&parts)
}

/// Closes raw belief set `__evr_{ei}_{d}_*` under hidden-only steps `(s_d, v_i) -> (s_d, v_j)`
/// (`i != j`) via `K - 1` Boolean reachability rounds, defining `__evb_{ei}_{d}_*`.
fn append_exists_var_stutter_closure(
    ev: &ExistsVarProp,
    ei: usize,
    d: usize,
    state_var: &str,
    dom_tag: &str,
    out: &mut Source,
) {
    let k = ev.elems.len();
    for i in 0..k {
        for j in 0..k {
            if i == j {
                continue;
            }
            let tag = format!("evh_{ei}_{d}_{i}_{j}");
            let edge = eval_exists_var_step(ev, state_var, state_var, i, j, dom_tag, &tag, out);
            writeln!(out, "(declare-const __evhe_{ei}_{d}_{i}_{j} Bool)");
            writeln!(out, "(assert (= __evhe_{ei}_{d}_{i}_{j} {edge}))");
        }
    }
    let rounds = k - 1;
    let mut prev_prefix = format!("__evr_{ei}_{d}");
    for r in 1..=rounds {
        let cur_prefix =
            if r == rounds { format!("__evb_{ei}_{d}") } else { format!("__evc_{ei}_{d}_{r}") };
        for j in 0..k {
            let mut disj = Vec::with_capacity(k);
            disj.push(format!("{prev_prefix}_{j}"));
            for i in 0..k {
                if i == j {
                    continue;
                }
                disj.push(format!("(and {prev_prefix}_{i} __evhe_{ei}_{d}_{i}_{j})"));
            }
            writeln!(out, "(declare-const {cur_prefix}_{j} Bool)");
            writeln!(out, "(assert (= {cur_prefix}_{j} {}))", smt_or(&disj));
        }
        prev_prefix = cur_prefix;
    }
}

#[allow(clippy::too_many_arguments)]
fn check_forall_var_binder_wd(
    enc: &Encoded<'_>,
    solver: Solver,
    session: &mut Session,
    inc: &mut IncCursor,
    base_script: &str,
    fi: usize,
    fv: &ForallVarProp,
    step_branch_args: &[StepBranchArgs],
) -> Result<Option<SymbolicOutcome>, String> {
    for (bi, b) in fv.binders.iter().enumerate() {
        if b.choose_defined.is_empty() && b.eval_checks.is_empty() {
            continue;
        }
        let tag = format!("_fvbwd_{fi}_{bi}");
        let mut prefix = Source::default();
        for sk in &b.skolems {
            sk.declare_as(&format!("{}{tag}", sk.name), &mut prefix);
        }
        for ax in &b.axioms {
            let mut a = ax.clone();
            for sk in &b.skolems {
                a = replace_ident(&a, &sk.name, &format!("{}{tag}", sk.name));
            }
            writeln!(prefix, "(assert {a})");
        }
        let var = format!("__fv_wd_{fi}_{bi}");
        writeln!(prefix, "(declare-const {var} {})", b.sort);
        let rename = |raw: &str| {
            let mut s = replace_ident(raw, "__fv", &var);
            for sk in &b.skolems {
                s = replace_ident(&s, &sk.name, &format!("{}{tag}", sk.name));
            }
            s
        };
        if !b.choose_defined.is_empty() {
            let defs: Vec<String> = b.choose_defined.iter().map(|c| rename(c)).collect();
            let cmd = format!("{prefix}(assert (not {}))\n", smt_and(&defs));
            match inc.run_query(enc, solver, session, base_script, &cmd, true)? {
                (CheckSat::Unsat, _) => {}
                (CheckSat::Sat, card) => {
                    let trace =
                        decode_trace(enc, session, 0, step_branch_args, card).unwrap_or_default();
                    return Ok(Some(SymbolicOutcome::Error {
                        message: format!(
                            "in property {} (binder `{}`): choose found no element for which its condition holds",
                            fv.name, b.name
                        ),
                        span: Some(fv.span),
                        trace,
                    }));
                }
                (CheckSat::Unknown(reason), _) => {
                    return Ok(Some(SymbolicOutcome::Unknown { depth: 0, reason }));
                }
            }
        }
        for ev in &b.eval_checks {
            let r = rename(&ev.smt);
            let cmd = format!("{prefix}(assert (not {r}))\n");
            match inc.run_query(enc, solver, session, base_script, &cmd, !ev.uncertain_order)? {
                (CheckSat::Unsat, _) => {}
                (CheckSat::Sat, card) => {
                    if ev.uncertain_order {
                        return Ok(Some(SymbolicOutcome::Unknown {
                            depth: 0,
                            reason: format!("evaluation order: {}", ev.reason),
                        }));
                    }
                    let trace =
                        decode_trace(enc, session, 0, step_branch_args, card).unwrap_or_default();
                    return Ok(Some(SymbolicOutcome::Error {
                        message: format!(
                            "in property {} (binder `{}`): {}",
                            fv.name, b.name, ev.reason
                        ),
                        span: ev.span.or(Some(fv.span)),
                        trace,
                    }));
                }
                (CheckSat::Unknown(reason), _) => {
                    return Ok(Some(SymbolicOutcome::Unknown { depth: 0, reason }));
                }
            }
        }
    }
    Ok(None)
}

#[allow(clippy::too_many_arguments)]
fn check_exists_var_init_wd(
    enc: &Encoded<'_>,
    solver: Solver,
    session: &mut Session,
    inc: &mut IncCursor,
    base_script: &str,
    ev: &ExistsVarProp,
    ei: usize,
    j: usize,
    dom_tag: &str,
    step_branch_args: &[StepBranchArgs],
) -> Result<Option<SymbolicOutcome>, String> {
    let elem = &ev.elems[j];
    let vals: Vec<String> = elem.vals.iter().map(|v| rename_dom_skolems(ev, v, dom_tag)).collect();
    let guard = rename_dom_skolems(ev, &elem.guard, dom_tag);
    let tag = format!("eviwd_{ei}_{j}");
    let subst = |raw: &str| {
        let mut s = replace_ident(raw, "s_cur", "s_0");
        for ((pre_var, _, _), val) in ev.binders.iter().zip(&vals) {
            s = replace_ident(&s, pre_var, val);
        }
        s = rename_dom_skolems(ev, &s, dom_tag);
        for sk in &ev.init_pred.skolems {
            s = replace_ident(&s, &sk.name, &format!("{}_{tag}", sk.name));
        }
        s
    };
    let mut prefix = Source::default();
    if guard != "true" {
        writeln!(prefix, "(assert {guard})");
    }
    for sk in &ev.init_pred.skolems {
        sk.declare_as(&format!("{}_{tag}", sk.name), &mut prefix);
    }
    for ax in &ev.init_pred.axioms {
        writeln!(prefix, "(assert {})", subst(ax));
    }
    if !ev.init_pred.choose_defined.is_empty() {
        let defs: Vec<String> = ev.init_pred.choose_defined.iter().map(|c| subst(c)).collect();
        let cmd = format!("{prefix}(assert (not {}))\n", smt_and(&defs));
        match inc.run_query(enc, solver, session, base_script, &cmd, true)? {
            (CheckSat::Unsat, _) => {}
            (CheckSat::Sat, card) => {
                let trace =
                    decode_trace(enc, session, 0, step_branch_args, card).unwrap_or_default();
                return Ok(Some(SymbolicOutcome::Error {
                    message: format!(
                        "in property {}: choose found no element for which its condition holds",
                        ev.name
                    ),
                    span: Some(ev.span),
                    trace,
                }));
            }
            (CheckSat::Unknown(reason), _) => {
                return Ok(Some(SymbolicOutcome::Unknown { depth: 0, reason }));
            }
        }
    }
    for check in &ev.init_pred.eval_checks {
        let cmd = format!("{prefix}(assert (not {}))\n", subst(&check.smt));
        match inc.run_query(enc, solver, session, base_script, &cmd, !check.uncertain_order)? {
            (CheckSat::Unsat, _) => {}
            (CheckSat::Sat, card) => {
                if check.uncertain_order {
                    return Ok(Some(SymbolicOutcome::Unknown {
                        depth: 0,
                        reason: format!("evaluation order: {}", check.reason),
                    }));
                }
                let trace =
                    decode_trace(enc, session, 0, step_branch_args, card).unwrap_or_default();
                return Ok(Some(SymbolicOutcome::Error {
                    message: format!("in property {}: {}", ev.name, check.reason),
                    span: check.span.or(Some(ev.span)),
                    trace,
                }));
            }
            (CheckSat::Unknown(reason), _) => {
                return Ok(Some(SymbolicOutcome::Unknown { depth: 0, reason }));
            }
        }
    }
    Ok(None)
}

#[allow(clippy::too_many_arguments)]
fn check_exists_var_step_wd(
    enc: &Encoded<'_>,
    solver: Solver,
    session: &mut Session,
    inc: &mut IncCursor,
    base_script: &str,
    ev: &ExistsVarProp,
    ei: usize,
    d: usize,
    cur_var: &str,
    next_var: &str,
    i: usize,
    j: usize,
    dom_tag: &str,
    step_branch_args: &[StepBranchArgs],
) -> Result<Option<SymbolicOutcome>, String> {
    let elem_i = &ev.elems[i];
    let elem_j = &ev.elems[j];
    let vals_i: Vec<String> =
        elem_i.vals.iter().map(|v| rename_dom_skolems(ev, v, dom_tag)).collect();
    let vals_j: Vec<String> =
        elem_j.vals.iter().map(|v| rename_dom_skolems(ev, v, dom_tag)).collect();
    let guard_i = rename_dom_skolems(ev, &elem_i.guard, dom_tag);
    let guard_j = rename_dom_skolems(ev, &elem_j.guard, dom_tag);
    let tag = format!("evswd_{ei}_{d}_{i}_{j}");
    let subst = |raw: &str| {
        let mut s = replace_ident(raw, "s_cur", cur_var);
        s = replace_ident(&s, "s_next", next_var);
        for ((pre_var, _, _), val) in ev.binders.iter().zip(&vals_i) {
            s = replace_ident(&s, pre_var, val);
        }
        for ((_, post_var, _), val) in ev.binders.iter().zip(&vals_j) {
            s = replace_ident(&s, post_var, val);
        }
        s = rename_dom_skolems(ev, &s, dom_tag);
        for sk in &ev.step_pred.skolems {
            s = replace_ident(&s, &sk.name, &format!("{}_{tag}", sk.name));
        }
        s
    };
    let mut prefix = Source::default();
    writeln!(prefix, "(assert __evb_{ei}_{}_{i})", d - 1);
    if i == j {
        writeln!(prefix, "(assert (not (= {cur_var} {next_var})))");
    }
    if guard_i != "true" {
        writeln!(prefix, "(assert {guard_i})");
    }
    if guard_j != "true" {
        writeln!(prefix, "(assert {guard_j})");
    }
    for sk in &ev.step_pred.skolems {
        sk.declare_as(&format!("{}_{tag}", sk.name), &mut prefix);
    }
    for ax in &ev.step_pred.axioms {
        writeln!(prefix, "(assert {})", subst(ax));
    }
    if !ev.step_pred.choose_defined.is_empty() {
        let defs: Vec<String> = ev.step_pred.choose_defined.iter().map(|c| subst(c)).collect();
        let cmd = format!("{prefix}(assert (not {}))\n", smt_and(&defs));
        match inc.run_query(enc, solver, session, base_script, &cmd, true)? {
            (CheckSat::Unsat, _) => {}
            (CheckSat::Sat, card) => {
                let trace =
                    decode_trace(enc, session, d, step_branch_args, card).unwrap_or_default();
                return Ok(Some(SymbolicOutcome::Error {
                    message: format!(
                        "in property {}: choose found no element for which its condition holds",
                        ev.name
                    ),
                    span: Some(ev.span),
                    trace,
                }));
            }
            (CheckSat::Unknown(reason), _) => {
                return Ok(Some(SymbolicOutcome::Unknown { depth: d, reason }));
            }
        }
    }
    for check in &ev.step_pred.eval_checks {
        let cmd = format!("{prefix}(assert (not {}))\n", subst(&check.smt));
        match inc.run_query(enc, solver, session, base_script, &cmd, !check.uncertain_order)? {
            (CheckSat::Unsat, _) => {}
            (CheckSat::Sat, card) => {
                if check.uncertain_order {
                    return Ok(Some(SymbolicOutcome::Unknown {
                        depth: d,
                        reason: format!("evaluation order: {}", check.reason),
                    }));
                }
                let trace =
                    decode_trace(enc, session, d, step_branch_args, card).unwrap_or_default();
                return Ok(Some(SymbolicOutcome::Error {
                    message: format!("in property {}: {}", ev.name, check.reason),
                    span: check.span.or(Some(ev.span)),
                    trace,
                }));
            }
            (CheckSat::Unknown(reason), _) => {
                return Ok(Some(SymbolicOutcome::Unknown { depth: d, reason }));
            }
        }
    }
    Ok(None)
}
