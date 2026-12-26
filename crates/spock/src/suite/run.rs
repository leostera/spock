//! Runs a suite's cases on lanes that share one worker budget (RFD0021).
//!
//! Each lane is a thread with a fixed share of the budget; lanes take the next case in
//! discovery order until none is left, and every case runs, whatever an earlier one found.
//! Results are kept by case index, so reports can be written in discovery order whatever
//! order the cases finish in. A lane that fails to start or panics leaves its cases with an
//! infrastructure error, never a silent success.

use std::{
    num::NonZeroUsize,
    path::PathBuf,
    sync::{
        Mutex,
        atomic::{AtomicUsize, Ordering},
    },
    time::Duration,
};

use spock_check::{Cache, Source};
use spock_engine::Options;
use spock_ir::Program;
use spock_smt::{ProveOptions, Solver, SymbolicOptions, TriageOptions};
use spock_types::Loaded;

use super::{
    assess::{Actual, Answer, NotRun, NotRunCause, has_proof_obligations, is_abstract},
    budget::WorkerBudget,
    load::{Binding, load},
    select::{Case, FileProblem, Subject},
};

/// Which engine answers a case.
pub(crate) enum Engine {
    /// Explicit-state search; a model that leaves types or constants unbound is proved
    /// instead, when it has anything to prove.
    Explicit {
        gpu: bool,
        max_distinct: Option<u64>,
        max_memory_bytes: Option<u64>,
        coi: bool,
        por: bool,
        auto_symmetry: bool,
        proof: ProofSettings,
    },
    /// Bounded symbolic search.
    Symbolic(SymbolicSettings),
    /// An inductive proof of every model.
    Proof(ProofSettings),
}

#[derive(Clone)]
pub(crate) struct ProofSettings {
    pub(crate) solver: Solver,
    pub(crate) timeout: Duration,
    pub(crate) check_vacuity: bool,
    pub(crate) dump_smt: bool,
    /// How many steps from `init` to look for each CTI's pre-state; 0 doesn't look.
    pub(crate) triage_depth: usize,
}

impl Default for ProofSettings {
    /// What `spock check` proves abstract models with.
    fn default() -> Self {
        let defaults = ProveOptions::default();
        ProofSettings {
            solver: defaults.solver,
            timeout: defaults.timeout,
            check_vacuity: defaults.check_vacuity,
            dump_smt: false,
            triage_depth: 0,
        }
    }
}

#[derive(Clone)]
pub(crate) struct SymbolicSettings {
    pub(crate) solver: Solver,
    pub(crate) depth: usize,
    pub(crate) timeout: Duration,
    pub(crate) dump_smt: bool,
}

/// Where answers may come from and go to.
pub(crate) struct CacheSettings {
    pub(crate) enabled: bool,
    pub(crate) dir: Option<PathBuf>,
}

pub(crate) struct RunConfig {
    pub(crate) engine: Engine,
    pub(crate) cache: CacheSettings,
    pub(crate) budget: WorkerBudget,
    /// Whether human reports and diagnostics are in color.
    pub(crate) color: bool,
    /// Whether the explicit-state engine prints its level progress to stderr.
    pub(crate) engine_progress: bool,
    /// An explicit import root, fixed once for each source graph.
    pub(crate) root: Option<PathBuf>,
}

/// What became of one case.
pub(crate) struct CaseRun {
    pub(crate) actual: Actual,
    /// Lines for stderr about how the answer was found: the cache, the GPU.
    pub(crate) notes: Vec<String>,
}

impl CaseRun {
    fn not_run(problem: FileProblem, cause: NotRunCause) -> CaseRun {
        CaseRun { actual: Actual::NotRun(NotRun { problem, cause }), notes: Vec::new() }
    }
}

/// What a suite run tells whoever shows its progress, from the lane threads (RFD0021).
///
/// Every method has a default that ignores the event, so a silent run needs nothing.
pub(crate) trait Observer: Sync {
    /// `case` (at `index` in discovery order) starts, with `workers` of the budget.
    fn started(&self, _index: usize, _case: &Case, _workers: NonZeroUsize) {}
    /// `case` finished. Called once per case, in completion order.
    fn finished(&self, _index: usize, _case: &Case, _run: &CaseRun) {}
    /// Actual proof work, model-scoped. The prover emits these serially within each model.
    fn prove_event(&self, _index: usize, _case: &Case, _event: spock_smt::ProveEvent) {}
    /// Actual bounded CTI reachability work, separate from the induction proof.
    fn triage_event(&self, _index: usize, _case: &Case, _event: spock_smt::TriageEvent) {}
}

/// All actual case results, plus infrastructure failures that may affect the entire run.
pub(crate) struct SuiteRun {
    pub(crate) runs: Vec<CaseRun>,
    pub(crate) infrastructure_errors: Vec<String>,
}

/// Runs every case, `observer` hearing of each, and gives their results in discovery order.
pub(crate) fn run(cases: &[Case], config: &RunConfig, observer: &dyn Observer) -> SuiteRun {
    let cache = config
        .cache
        .enabled
        .then(|| config.cache.dir.clone().or_else(Cache::default_path))
        .flatten()
        .and_then(|path| Cache::open(&path));
    let cache_session = cache.as_ref().map(Cache::session);
    let work = |index, share| {
        let case = &cases[index];
        observer.started(index, case, share);
        let context = Context { index, case, observer };
        let run = run_case(&context, share, config, cache_session.as_ref());
        observer.finished(index, case, &run);
        run
    };
    let scheduled = schedule(cases.len(), config.budget, &work);
    if let Some(session) = cache_session {
        session.commit();
    }
    let runs = scheduled
        .slots
        .into_iter()
        .enumerate()
        .map(|(index, slot)| {
            slot.unwrap_or_else(|| {
                let message = "spock failed to run this case (a worker didn't start or panicked)";
                let problem = FileProblem {
                    message: message.to_owned(),
                    detail: format!("error: {message}\n"),
                    location: None,
                };
                let run = CaseRun::not_run(problem, NotRunCause::Infrastructure);
                observer.finished(index, &cases[index], &run);
                run
            })
        })
        .collect();
    SuiteRun { runs, infrastructure_errors: scheduled.errors }
}

/// The scheduler is engine-independent, so budget/concurrency/failure tests use deterministic
/// synchronization rather than timing real solvers. Empty slots are explicit missing results.
struct Scheduled<T> {
    slots: Vec<Option<T>>,
    errors: Vec<String>,
}

fn schedule<T: Send>(
    count: usize,
    budget: WorkerBudget,
    work: &(impl Fn(usize, NonZeroUsize) -> T + Sync),
) -> Scheduled<T> {
    let next = AtomicUsize::new(0);
    let slots: Vec<Mutex<Option<T>>> = (0..count).map(|_| Mutex::new(None)).collect();
    let errors = std::thread::scope(|scope| {
        let mut errors = Vec::new();
        let mut handles = Vec::new();
        for share in budget.lanes(count) {
            let (next, slots) = (&next, &slots);
            let spawned = std::thread::Builder::new()
                .name("spock-suite".to_owned())
                .stack_size(16 << 20)
                .spawn_scoped(scope, move || {
                    loop {
                        let index = next.fetch_add(1, Ordering::Relaxed);
                        let Some(slot) = slots.get(index) else { break };
                        let result = work(index, share);
                        *slot.lock().unwrap_or_else(|poisoned| poisoned.into_inner()) =
                            Some(result);
                    }
                });
            match spawned {
                Ok(handle) => handles.push(handle),
                Err(error) => errors.push(format!("couldn't start suite worker: {error}")),
            }
        }
        for handle in handles {
            if handle.join().is_err() {
                errors.push("suite worker panicked".to_owned());
            }
        }
        errors
    });
    let slots = slots
        .into_iter()
        .map(|slot| slot.into_inner().unwrap_or_else(|poisoned| poisoned.into_inner()))
        .collect();
    Scheduled { slots, errors }
}

/// Progress belongs to this case throughout lowering, proof and CTI reachability work.
struct Context<'a> {
    index: usize,
    case: &'a Case,
    observer: &'a dyn Observer,
}

fn run_case(
    context: &Context<'_>,
    workers: NonZeroUsize,
    config: &RunConfig,
    cache: Option<&spock_check::Session<'_>>,
) -> CaseRun {
    let case = context.case;
    let model = match &case.subject {
        Subject::File(problem) => return CaseRun::not_run(problem.clone(), NotRunCause::Source),
        Subject::Model(model) => model,
    };
    let loaded =
        match load(case, model, Binding::AllowAbstract, config.root.as_deref(), config.color) {
            Ok(loaded) => loaded,
            Err(problem) => return CaseRun::not_run(problem, NotRunCause::Source),
        };
    match &config.engine {
        Engine::Proof(settings) => prove(loaded, workers, settings, &config.cache, context),
        Engine::Symbolic(settings) => symbolic(loaded, settings),
        Engine::Explicit { proof, .. } if is_abstract(&loaded.program) => {
            if has_proof_obligations(&loaded.program) {
                return prove(loaded, workers, proof, &config.cache, context);
            }
            // Nothing to prove, and nothing to check finitely: the concrete loader says what
            // to bind.
            match load(case, model, Binding::Concrete, config.root.as_deref(), config.color) {
                Ok(_) => CaseRun::not_run(unbound_problem(case), NotRunCause::Source),
                Err(problem) => CaseRun::not_run(problem, NotRunCause::Source),
            }
        }
        Engine::Explicit {
            gpu, max_distinct, max_memory_bytes, coi, por, auto_symmetry, ..
        } => {
            let options = Options {
                workers: workers.get(),
                progress: config.engine_progress,
                max_distinct: *max_distinct,
                max_generated: None,
                max_memory_bytes: *max_memory_bytes,
                coi: *coi,
                por: *por,
                auto_symmetry: *auto_symmetry,
            };
            explicit(loaded, &options, cache, *gpu)
        }
    }
}

/// The concrete loader accepted an abstract model; it should not, but say so rather than check
/// a model with unbound atoms.
fn unbound_problem(case: &Case) -> FileProblem {
    let message = "this model leaves types or constants unbound; bind them for `spock check`, \
                   or run `spock prove`"
        .to_owned();
    FileProblem { detail: format!("{}: {message}\n", case.spec), message, location: None }
}

fn explicit(
    loaded: Loaded,
    options: &Options,
    cache: Option<&spock_check::Session<'_>>,
    gpu: bool,
) -> CaseRun {
    let mut notes = Vec::new();
    let gpu_report = if gpu { check_on_gpu(&loaded.program, options, &mut notes) } else { None };
    let (report, cached) = match gpu_report {
        Some(report) => (report, false),
        None => {
            let checked = spock_check::check_in(&loaded.program, options, cache);
            notes.extend(checked.source.note().map(|note| format!("spock: {note}")));
            (checked.report, matches!(checked.source, Source::Cache { .. }))
        }
    };
    let Loaded { program, expect } = loaded;
    CaseRun {
        actual: Actual::Answered {
            program: Box::new(program),
            expect,
            answer: Answer::Checked { report, cached },
        },
        notes,
    }
}

fn gpu_label() -> &'static str {
    if cfg!(target_os = "macos") {
        "Metal GPU"
    } else if cfg!(target_os = "linux") {
        "CUDA GPU"
    } else {
        "GPU"
    }
}

/// The GPU's report when it checked the model; otherwise a note says why it didn't, and the
/// CPU engine checks it.
fn check_on_gpu(
    program: &Program,
    options: &Options,
    notes: &mut Vec<String>,
) -> Option<spock_engine::Report> {
    let label = gpu_label();
    match spock_gpu::check(program, options, spock_gpu::Backend::Auto) {
        Ok(spock_gpu::GpuCheckResult::Checked { report, stats, int_bits, replayed_on_cpu }) => {
            if !report.outcome.is_out_of_memory() {
                let words = if stats.state_words == 1 { "word" } else { "words" };
                notes.push(if replayed_on_cpu {
                    format!(
                        "spock: checked on {label} ({} {words}, {int_bits}b ints; replayed on CPU)",
                        stats.state_words
                    )
                } else {
                    format!(
                        "spock: checked on {label} ({} {words}, {int_bits}b ints, jit {:.1} ms, bfs {:.1} ms)",
                        stats.state_words, stats.compile_ms, stats.bfs_ms
                    )
                });
            }
            Some(report)
        }
        Ok(spock_gpu::GpuCheckResult::Ineligible(why)) => {
            notes.push(format!("spock: GPU ineligible ({why}); falling back to CPU engine"));
            None
        }
        Err(err) => {
            notes.push(format!("spock: GPU unavailable ({err}); falling back to CPU engine"));
            None
        }
    }
}

fn symbolic(loaded: Loaded, settings: &SymbolicSettings) -> CaseRun {
    let options = SymbolicOptions {
        solver: settings.solver,
        depth: settings.depth,
        timeout: settings.timeout,
        dump_smt: settings.dump_smt,
    };
    let report = spock_smt::check_symbolic(&loaded.program, &options);
    let unchecked = spock_report::symbolic_unchecked(&loaded.program, &report);
    let Loaded { program, expect } = loaded;
    let answer = Answer::Symbolic { report, unchecked };
    CaseRun {
        actual: Actual::Answered { program: Box::new(program), expect, answer },
        notes: Vec::new(),
    }
}

fn prove(
    loaded: Loaded,
    workers: NonZeroUsize,
    settings: &ProofSettings,
    cache: &CacheSettings,
    context: &Context<'_>,
) -> CaseRun {
    let options = ProveOptions {
        solver: settings.solver,
        timeout: settings.timeout,
        workers: workers.get(),
        check_vacuity: settings.check_vacuity,
        dump_smt: settings.dump_smt,
        no_cache: !cache.enabled,
        cache_dir: cache.dir.clone(),
    };
    let progress = |event| context.observer.prove_event(context.index, context.case, event);
    let report = spock_smt::prove_with_progress(&loaded.program, &options, &progress);
    let triage = triage(&loaded.program, &report, settings, context);
    let unchecked = spock_report::prove_unchecked(&loaded.program, &report);
    let Loaded { program, expect } = loaded;
    let answer =
        Answer::Proved { report, triage, unchecked, checked_vacuity: settings.check_vacuity };
    CaseRun {
        actual: Actual::Answered { program: Box::new(program), expect, answer },
        notes: Vec::new(),
    }
}

/// Whether each CTI's pre-state is reachable within the triage depth, for a failed proof.
fn triage(
    program: &Program,
    report: &spock_smt::ProveReport,
    settings: &ProofSettings,
    context: &Context<'_>,
) -> Vec<Option<spock_smt::CtiReachability>> {
    if settings.triage_depth == 0
        || !matches!(report.outcome, spock_smt::ProveOutcome::Failed { .. })
    {
        return Vec::new();
    }
    let options = TriageOptions {
        solver: settings.solver,
        max_depth: settings.triage_depth,
        timeout: settings.timeout.clamp(Duration::from_secs(1), Duration::from_secs(2)),
    };
    let progress = |event| context.observer.triage_event(context.index, context.case, event);
    spock_smt::triage_failure_ctis_with_progress(program, report, &options, &progress)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Barrier;

    #[test]
    fn lanes_share_one_budget_continue_after_case_failures_and_keep_discovery_order() {
        let budget = WorkerBudget::new(NonZeroUsize::new(8).expect("positive"));
        let first_wave = Barrier::new(3);
        let assigned = AtomicUsize::new(0);
        let result = schedule(3, budget, &|index, share| {
            assigned.fetch_add(share.get(), Ordering::SeqCst);
            first_wave.wait();
            assert_eq!(assigned.load(Ordering::SeqCst), 8);
            if index == 0 { Err(index) } else { Ok(index) }
        });
        assert!(result.errors.is_empty());
        assert_eq!(result.slots, [Some(Err(0)), Some(Ok(1)), Some(Ok(2))]);
        let single_lane = WorkerBudget::new(NonZeroUsize::MIN);
        let continued = schedule(8, single_lane, &|index, share| {
            assert_eq!(share.get(), 1);
            if index == 0 { Err(index) } else { Ok(index) }
        });
        assert_eq!(continued.slots.len(), 8);
        assert_eq!(continued.slots[7], Some(Ok(7)));
    }

    #[test]
    fn panics_are_infrastructure_errors_and_missing_results_are_not_successes() {
        let result = schedule(3, WorkerBudget::new(NonZeroUsize::MIN), &|index, _| {
            assert_ne!(index, 0, "injected worker panic");
            index
        });
        assert_eq!(result.errors, ["suite worker panicked"]);
        assert!(result.slots.iter().all(Option::is_none));
        let empty = schedule(0, WorkerBudget::new(NonZeroUsize::MIN), &|_, _| unreachable!());
        assert!(empty.slots.is_empty());
        assert!(empty.errors.is_empty());
    }
}
