//! Live, typed progress of [`crate::prove_with_progress`] and
//! [`crate::triage_failure_ctis_with_progress`] (RFD0009).
//!
//! A proof has no "states explored": it has phases, a plan of obligations once the plan is
//! built, and obligations that start and finish with an outcome. Events say only what the prover
//! knows when it emits them, so there is no total for the phases before planning and no
//! percentage of a solver call.
//!
//! The observer is borrowed for one call and every event is delivered before that call returns.
//! Obligations run on several rayon workers, but events are emitted one at a time under a lock,
//! so an observer sees a single order in which each obligation starts before it finishes and the
//! `finished` count rises by exactly one per [`ProveEvent::ObligationFinished`]. Correlate events
//! with a model, file or job by capturing that context in the observer.

use std::sync::{Mutex, MutexGuard};

use serde::Serialize;

use crate::evidence::{CtiReachability, ObligationKind};

/// Receives [`ProveEvent`]s while [`crate::prove_with_progress`] runs.
///
/// Calls come from the prover's worker threads, one at a time. An observer should return
/// quickly (record the event or send it to a channel): while it runs, every other worker
/// waiting to report progress waits too.
pub trait ProveObserver: Sync {
    fn observe(&self, event: ProveEvent);
}

impl<F: Fn(ProveEvent) + Sync> ProveObserver for F {
    fn observe(&self, event: ProveEvent) {
        self(event);
    }
}

/// Receives [`TriageEvent`]s while [`crate::triage_failure_ctis_with_progress`] runs.
pub trait TriageObserver: Sync {
    fn observe(&self, event: TriageEvent);
}

impl<F: Fn(TriageEvent) + Sync> TriageObserver for F {
    fn observe(&self, event: TriageEvent) {
        self(event);
    }
}

/// Something [`crate::prove_with_progress`] reports as it happens.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum ProveEvent {
    /// A phase began. Phases run in [`ProvePhase`]'s order, each at most once, and only the
    /// ones a run needs appear.
    Phase(ProvePhase),
    /// The in-process EPR prover proved every obligation at once. Nothing follows: no plan and
    /// no per-obligation events, because there was no per-obligation work to report.
    EprProved { obligations: usize },
    /// The obligation plan is built. Emitted at most once, after [`ProvePhase::Planning`] and
    /// before any obligation starts. A run that stops earlier (an encoding error, a failed
    /// constant check, contradictory assumptions) has no plan.
    Planned(ObligationPlan),
    /// A queued obligation began on a worker: its cache lookup, then its solver queries.
    ObligationStarted { id: ObligationId, kind: ObligationKind, label: String },
    /// The solver found a counterexample for this started obligation and its model is being
    /// decoded into a CTI.
    DecodingCti { id: ObligationId },
    /// A started obligation finished. `finished` counts the queued obligations finished so far,
    /// this one included: it is 1 on the first such event and [`ObligationPlan::queued`] on the
    /// last of a run that reaches the end of its plan.
    ObligationFinished {
        id: ObligationId,
        kind: ObligationKind,
        label: String,
        outcome: ObligationOutcome,
        finished: usize,
    },
}

/// A phase of [`crate::prove_with_progress`], in the order phases run.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
pub enum ProvePhase {
    /// Trying the in-process EPR prover (skipped with `dump_smt`).
    Epr,
    /// Translating the program to SMT-LIB2.
    Encoding,
    /// Checking that bound constants evaluate and fit their types.
    ConstantChecks,
    /// Checking that the model's assumptions are satisfiable.
    Vacuity,
    /// Opening the on-disk proof cache.
    CacheLoad,
    /// Proving which map fields are total; a fixpoint whose number of queries is not known
    /// ahead of time.
    TotalMaps,
    /// Building the obligation plan.
    Planning,
    /// Running the planned obligations.
    Solving,
    /// Writing newly proved obligations to the proof cache.
    CacheCommit,
}

/// How many obligations a proof has, and how many of them need a worker.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct ObligationPlan {
    /// Obligations proved while planning, by frame and write-set analysis, with no solver.
    pub statically_proved: usize,
    /// Obligations each of which gets [`ProveEvent::ObligationStarted`] and
    /// [`ProveEvent::ObligationFinished`].
    pub queued: usize,
}

impl ObligationPlan {
    /// Every obligation of the proof; the report's `obligations` when the plan runs to its end.
    pub fn obligations(&self) -> usize {
        self.statically_proved + self.queued
    }
}

/// A queued obligation's position in its run's plan, which is deterministic for a program and
/// options. Labels are not unique (a step can preserve several typed fields), so correlate an
/// obligation's events by this id.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(transparent)]
pub struct ObligationId(usize);

impl ObligationId {
    pub(crate) fn new(index: usize) -> Self {
        ObligationId(index)
    }

    /// The obligation's index in the plan, `0..ObligationPlan::queued`.
    pub fn index(self) -> usize {
        self.0
    }
}

/// How a finished obligation ended; the same verdict the report records for it.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum ObligationOutcome {
    /// Proved (`unsat`).
    Proved(ProofSource),
    /// The solver found a counterexample (`sat`); the report carries its CTI.
    Failed,
    /// The solver could not decide it; `reason` is the report's, `timeout` for a timeout.
    Unknown { reason: String },
    /// The whole proof was aborted (deadline passed or cancelled) while this obligation ran or
    /// before it started.
    Aborted { reason: crate::abort::AbortReason },
    /// The solver failed; the whole proof ends in an error.
    Error { message: String },
}

/// Where a proved obligation's proof came from.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub enum ProofSource {
    /// A solver query in this run.
    Solver,
    /// The on-disk proof cache, without a solver.
    Cache,
}

/// Something [`crate::triage_failure_ctis_with_progress`] reports as it happens.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum TriageEvent {
    /// Triage is ready to search: `failures` is the number of failures it will go through, in
    /// order. Nothing is emitted when triage cannot start (no failures, depth 0, or an
    /// encoding or solver error), and every result is then `None`.
    Planned { failures: usize },
    /// Triage of the failure at this index in the report's failures began.
    CtiStarted { failure: usize, kind: ObligationKind, label: String },
    /// Searching for a behaviour of exactly `depth` steps that reaches the CTI's pre-state.
    DepthStarted { failure: usize, depth: usize, max_depth: usize },
    /// Triage of the failure ended. Every started failure finishes.
    CtiFinished { failure: usize, verdict: TriageVerdict },
}

/// The summary of one failure's [`CtiReachability`], or why there is none.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub enum TriageVerdict {
    /// The pre-state is reachable in `depth` steps: a real bug.
    Reachable { depth: usize },
    /// No behaviour of at most `depth` steps reaches the pre-state.
    Unreachable { depth: usize },
    /// No verdict: the solver was inconclusive, the budget ran out, or the failure cannot be
    /// triaged.
    Undecided,
}

impl TriageVerdict {
    pub(crate) fn of(result: Option<&CtiReachability>) -> Self {
        match result {
            Some(CtiReachability::Reachable { witness }) => {
                TriageVerdict::Reachable { depth: witness.len().saturating_sub(1) }
            }
            Some(CtiReachability::Unreachable { depth }) => {
                TriageVerdict::Unreachable { depth: *depth }
            }
            None => TriageVerdict::Undecided,
        }
    }
}

/// An observer that ignores every event, for the silent entry points.
pub(crate) struct Silent;

impl ProveObserver for Silent {
    fn observe(&self, _event: ProveEvent) {}
}

impl TriageObserver for Silent {
    fn observe(&self, _event: TriageEvent) {}
}

/// Emits one run's [`ProveEvent`]s in a single order, counting finished obligations.
pub(crate) struct ProveProgress<'a> {
    observer: &'a dyn ProveObserver,
    /// Queued obligations finished so far. Holding this lock is what serializes emission.
    finished: Mutex<usize>,
}

impl<'a> ProveProgress<'a> {
    pub(crate) fn new(observer: &'a dyn ProveObserver) -> Self {
        ProveProgress { observer, finished: Mutex::new(0) }
    }

    fn lock(&self) -> MutexGuard<'_, usize> {
        self.finished.lock().unwrap_or_else(|poisoned| poisoned.into_inner())
    }

    fn emit(&self, event: ProveEvent) {
        let _order = self.lock();
        self.observer.observe(event);
    }

    pub(crate) fn phase(&self, phase: ProvePhase) {
        self.emit(ProveEvent::Phase(phase));
    }

    pub(crate) fn epr_proved(&self, obligations: usize) {
        self.emit(ProveEvent::EprProved { obligations });
    }

    pub(crate) fn planned(&self, plan: ObligationPlan) {
        self.emit(ProveEvent::Planned(plan));
    }

    /// Reports that an obligation started and returns the scope that must report its end.
    pub(crate) fn start<'p>(
        &'p self,
        id: ObligationId,
        kind: ObligationKind,
        label: &'p str,
    ) -> ObligationScope<'p, 'a> {
        self.emit(ProveEvent::ObligationStarted { id, kind, label: label.to_owned() });
        ObligationScope { progress: self, id, kind, label }
    }
}

/// One started obligation. Finishing consumes it, so an obligation finishes at most once.
pub(crate) struct ObligationScope<'p, 'a> {
    progress: &'p ProveProgress<'a>,
    id: ObligationId,
    kind: ObligationKind,
    label: &'p str,
}

impl ObligationScope<'_, '_> {
    pub(crate) fn decoding_cti(&self) {
        self.progress.emit(ProveEvent::DecodingCti { id: self.id });
    }

    pub(crate) fn finish(self, outcome: ObligationOutcome) {
        let mut finished = self.progress.lock();
        *finished += 1;
        self.progress.observer.observe(ProveEvent::ObligationFinished {
            id: self.id,
            kind: self.kind,
            label: self.label.to_owned(),
            outcome,
            finished: *finished,
        });
    }
}
