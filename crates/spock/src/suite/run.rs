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
        LazyLock, Mutex, OnceLock,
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
        prefer_cpu_for_tiny: bool,
        max_distinct: Option<u64>,
        max_memory_bytes: Option<u64>,
        max_duration: Option<Duration>,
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

impl ProofSettings {
    fn options(
        &self,
        program: &Program,
        lane: NonZeroUsize,
        cache: &CacheSettings,
    ) -> ProveOptions {
        ProveOptions {
            solver: self.solver,
            timeout: self.timeout,
            workers: self.solver.default_proof_workers(program, lane.get()),
            check_vacuity: self.check_vacuity,
            dump_smt: self.dump_smt,
            no_cache: !cache.enabled,
            cache_dir: cache.dir.clone(),
            ..ProveOptions::default()
        }
    }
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
    // The report cache answers an unchanged check before GPU or CPU exploration.
    // Metal/PTX archives are a compiler cache and do not replace that result.
    let cache = LazyLock::new(|| {
        config
            .cache
            .enabled
            .then(|| config.cache.dir.clone().or_else(Cache::default_path))
            .flatten()
            .and_then(|path| Cache::open(&path))
    });
    let cache_session = OnceLock::new();
    let cpu_cache = || cache_session.get_or_init(|| cache.as_ref().map(Cache::session)).as_ref();
    let work = |index, share| {
        let case = &cases[index];
        observer.started(index, case, share);
        let context = Context { index, case, observer };
        let run = run_case(&context, share, config, cpu_cache);
        observer.finished(index, case, &run);
        run
    };
    let scheduled = schedule(cases.len(), config.budget, &work);
    if let Some(Some(session)) = cache_session.into_inner() {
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

fn run_case<'a>(
    context: &Context<'_>,
    workers: NonZeroUsize,
    config: &RunConfig,
    cache: impl FnOnce() -> Option<&'a spock_check::Session<'a>>,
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
    // Resolve inheritance and validate the whole model first. The flag applies
    // to every suite engine, including automatic proofs of abstract models.
    if !loaded.check {
        return CaseRun { actual: Actual::Skipped { expect: loaded.expect }, notes: Vec::new() };
    }
    match &config.engine {
        Engine::Proof(settings) => prove(loaded, workers, settings, config, context),
        Engine::Symbolic(settings) => symbolic(loaded, settings, &config.cache),
        Engine::Explicit { proof, max_duration, .. } if is_abstract(&loaded.program) => {
            if has_proof_obligations(&loaded.program) {
                let mut run = prove(loaded, workers, proof, config, context);
                if max_duration.is_some() {
                    run.notes.push("spock: --max-seconds applies to explicit search only. This abstract model used the prover.".to_owned());
                }
                return run;
            }
            // Nothing to prove, and nothing to check finitely: the concrete loader says what
            // to bind.
            match load(case, model, Binding::Concrete, config.root.as_deref(), config.color) {
                Ok(_) => CaseRun::not_run(unbound_problem(case), NotRunCause::Source),
                Err(problem) => CaseRun::not_run(problem, NotRunCause::Source),
            }
        }
        Engine::Explicit {
            gpu,
            prefer_cpu_for_tiny,
            max_distinct,
            max_memory_bytes,
            max_duration,
            coi,
            por,
            auto_symmetry,
            ..
        } => {
            let options = Options {
                workers: workers.get(),
                progress: config.engine_progress,
                max_distinct: *max_distinct,
                max_generated: None,
                max_duration: *max_duration,
                max_memory_bytes: *max_memory_bytes,
                coi: *coi,
                por: *por,
                auto_symmetry: *auto_symmetry,
            };
            // A configured GPU is a preference. An explicit --gpu still exercises it.
            explicit(loaded, &options, cache, *gpu, *prefer_cpu_for_tiny, &config.cache)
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

fn explicit<'a>(
    loaded: Loaded,
    options: &Options,
    cache: impl FnOnce() -> Option<&'a spock_check::Session<'a>>,
    gpu: bool,
    prefer_cpu_for_tiny: bool,
    cache_settings: &CacheSettings,
) -> CaseRun {
    let mut notes = Vec::new();
    // Timed searches use this invocation's clock and are never stored. Every other
    // explicit check, including one the GPU completes, is answered from the report
    // cache when the key matches (RFD0002). GPU and CPU share that key.
    let session = if options.max_duration.is_none() { cache() } else { None };
    if let Some(hit) =
        session.and_then(|session| spock_check::cached_in(&loaded.program, options, session))
    {
        notes.extend(hit.source.note().map(|note| format!("spock: {note}")));
        let Loaded { program, expect, .. } = loaded;
        return CaseRun {
            actual: Actual::Answered {
                program: Box::new(program),
                expect,
                answer: Answer::Checked { report: hit.report, cached: true },
            },
            notes,
        };
    }
    // A configured GPU is a preference: a model the CPU finishes inside what a GPU launch
    // costs never earns that launch. Decided only after a cache miss, so a cached answer
    // never pays the probe, and only when the GPU is actually a candidate.
    let probe_report = probe_candidate(gpu, prefer_cpu_for_tiny, &loaded.program)
        .then(|| cpu_report_within_gpu_launch(&loaded.program, options))
        .flatten();
    if let Some(report) = probe_report {
        if let Some(session) = session {
            spock_check::remember(&loaded.program, options, session, &report);
        }
        let Loaded { program, expect, .. } = loaded;
        return CaseRun {
            actual: Actual::Answered {
                program: Box::new(program),
                expect,
                answer: Answer::Checked { report, cached: false },
            },
            notes,
        };
    }
    let tiny = gpu && prefer_cpu_for_tiny && tiny_state_space(&loaded.program);
    let gpu_report = (gpu && !tiny)
        .then(|| check_on_gpu(&loaded.program, options, cache_settings, &mut notes))
        .flatten();
    let (report, cached) = match gpu_report {
        Some(report) => {
            if let Some(session) = session {
                spock_check::remember(&loaded.program, options, session, &report);
            }
            (report, false)
        }
        None => {
            let checked = spock_check::check_in(&loaded.program, options, session);
            notes.extend(checked.source.note().map(|note| format!("spock: {note}")));
            (checked.report, matches!(checked.source, Source::Cache { .. }))
        }
    };
    let Loaded { program, expect, .. } = loaded;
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

/// Whether a configured GPU preference should first try the CPU inside a GPU launch.
///
/// An explicit `--gpu` clears `prefer_cpu_for_tiny`, so the caller's own request to exercise
/// the GPU is never probed away; a model the static budget already sizes as tiny skips the
/// probe too, since it is known to stay on the CPU.
fn probe_candidate(gpu: bool, prefer_cpu_for_tiny: bool, program: &Program) -> bool {
    gpu && prefer_cpu_for_tiny && !tiny_state_space(program)
}

/// Wall time a CPU search may spend before the GPU is worth trying. A GPU launch pays for a
/// device, a compiled kernel library and a pipeline (about 45 ms on an M1 Ultra, more on
/// CUDA) that a search finishing sooner never earns back.
const GPU_LAUNCH_BUDGET: Duration = Duration::from_millis(50);

/// The report of a CPU search that fits inside what a GPU launch costs, or `None` when the
/// search runs longer than that or the caller set a budget of its own.
///
/// A GPU launch pays for a device, a compiled kernel library and a pipeline (about 45 ms on
/// an M1 Ultra, more on CUDA) that a search finishing sooner never earns back. The probe runs
/// the caller's own search under that wall-time budget: a model that finishes inside it is
/// faster on the CPU than on the GPU, whatever its shape. Its report is the answer, since a
/// timed search that completes did the same work the caller asked for.
fn cpu_report_within_gpu_launch(
    program: &Program,
    options: &Options,
) -> Option<spock_engine::Report> {
    cpu_report_within_budget(program, options, GPU_LAUNCH_BUDGET)
}

fn cpu_report_within_budget(
    program: &Program,
    options: &Options,
    budget: Duration,
) -> Option<spock_engine::Report> {
    if options.max_distinct.is_some()
        || options.max_generated.is_some()
        || options.max_duration.is_some()
        || options.max_memory_bytes.is_some()
    {
        return None;
    }
    let probe = Options {
        workers: options.workers,
        progress: false,
        max_distinct: None,
        max_generated: None,
        max_duration: Some(budget),
        max_memory_bytes: None,
        coi: options.coi,
        por: options.por,
        auto_symmetry: options.auto_symmetry,
    };
    let report = spock_engine::check(program, &probe);
    // Only a search that ran to completion says the CPU is faster; the budget running out
    // says the opposite.
    match &report.outcome {
        spock_engine::Outcome::Error { message, .. } if message.starts_with("time limit ") => None,
        _ => Some(report),
    }
}

/// Budget at most 256 possible states for the CPU. Unknown sizes stay on the
/// normal path. This avoids a speculative search and preserves every limit.
fn tiny_state_space(program: &Program) -> bool {
    use spock_ir::{ConstId, ExprKind, Type, TypeDefKind};
    let TypeDefKind::Struct(fields) = &program.def(program.state).kind else { return false };
    let literal = |id: ConstId| match program.consts[id.index()].value.as_ref()?.kind {
        ExprKind::Int(n) => Some(n),
        _ => None,
    };
    let mut remaining = 256;
    for field in fields {
        let size = match *program.ty(field.ty) {
            Type::Bool => 2,
            Type::Range { lo, hi } => {
                let (Some(lo), Some(hi)) = (literal(lo), literal(hi)) else { return false };
                if hi < lo || hi.abs_diff(lo) >= 256 {
                    return false;
                }
                hi.abs_diff(lo) + 1
            }
            _ => return false,
        };
        remaining /= size;
        if remaining == 0 {
            return false;
        }
    }
    true
}

/// Where compiled GPU kernels live for this run. `--no-cache` skips the
/// answer cache (RFD0002), not the compiler cache: a model checked again
/// reuses its Metal archive or CUDA PTX instead of paying the JIT again.
/// `SPOCK_CUDA_NO_CACHE=1` and `SPOCK_NO_METAL_CACHE=1` still disable each
/// backend's compiler cache outright.
fn compiler_cache_root(cache: &CacheSettings) -> Option<PathBuf> {
    cache.dir.clone().or_else(Cache::default_path)
}

/// Keep full local execution available for older daemons, driver diagnostics
/// and interrupted requests. Ineligibility still uses the normal CPU path.
fn gpu_check(
    program: &Program,
    options: &Options,
    cache: &CacheSettings,
) -> (Result<spock_gpu::GpuCheckResult, String>, Option<u32>) {
    let root = compiler_cache_root(cache);
    #[cfg(all(target_os = "linux", not(target_env = "musl")))]
    if std::env::var_os("SPOCK_GPU_DAEMON").as_deref() != Some(std::ffi::OsStr::new("0"))
        && std::env::var_os("SPOCK_GPU_DEBUG").is_none()
        && std::env::var_os("SPOCK_CUDA_DEBUG").is_none()
        && let Ok((pid, result)) = spock_cli::daemon::cuda::check(program, options, root.clone())
    {
        return (Ok(result), Some(pid));
    }
    let backend = spock_gpu::Backend::Auto;
    let result = match root.as_deref() {
        Some(dir) => spock_gpu::check_with_cache(program, options, backend, Some(dir)),
        None => spock_gpu::check(program, options, backend),
    };
    (result, None)
}

/// The GPU's report when it checked the model; otherwise a note says why it didn't, and the
/// CPU engine checks it.
fn check_on_gpu(
    program: &Program,
    options: &Options,
    cache: &CacheSettings,
    notes: &mut Vec<String>,
) -> Option<spock_engine::Report> {
    let label = gpu_label();
    let (result, worker) = gpu_check(program, options, cache);
    match result {
        Ok(spock_gpu::GpuCheckResult::Checked { report, stats, int_bits, replayed_on_cpu }) => {
            if !report.outcome.is_out_of_memory() {
                let words = if stats.state_words == 1 { "word" } else { "words" };
                let worker =
                    worker.map(|pid| format!(", resident worker {pid}")).unwrap_or_default();
                notes.push(if replayed_on_cpu {
                    format!(
                        "spock: checked on {label} ({} {words}, {int_bits}b ints{worker}; replayed on CPU)",
                        stats.state_words
                    )
                } else {
                    format!(
                        "spock: checked on {label} ({} {words}, {int_bits}b ints, jit {:.1} ms, bfs {:.1} ms{worker})",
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

fn symbolic(loaded: Loaded, settings: &SymbolicSettings, cache: &CacheSettings) -> CaseRun {
    let options = SymbolicOptions {
        solver: settings.solver,
        depth: settings.depth,
        timeout: settings.timeout,
        dump_smt: settings.dump_smt,
    };
    let report = spock_smt::check_symbolic_with_cache(
        &loaded.program,
        &options,
        !cache.enabled,
        cache.dir.as_deref(),
    );
    let unchecked = spock_report::symbolic_unchecked(&loaded.program, &report);
    let Loaded { program, expect, .. } = loaded;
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
    config: &RunConfig,
    context: &Context<'_>,
) -> CaseRun {
    let options = settings.options(&loaded.program, workers, &config.cache);
    let progress = |event| context.observer.prove_event(context.index, context.case, event);
    let report = spock_smt::prove_with_progress(&loaded.program, &options, &progress);
    let triage = triage(&loaded.program, &report, settings, context);
    let unchecked = spock_report::prove_unchecked(&loaded.program, &report);
    let Loaded { program, expect, .. } = loaded;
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
    fn no_cache_still_reuses_compiled_gpu_kernels() {
        let dir = PathBuf::from("/tmp/spock-compiler-cache");
        let off = CacheSettings { enabled: false, dir: None };
        assert_eq!(compiler_cache_root(&off), Cache::default_path());
        let explicit = CacheSettings { enabled: false, dir: Some(dir.clone()) };
        assert_eq!(compiler_cache_root(&explicit), Some(dir));
    }

    #[test]
    fn a_model_the_cpu_finishes_inside_a_gpu_launch_stays_on_the_cpu() {
        let tiny = "struct State { sum: f32, steps: Int }
            impl State {
                action init() -> State { State { sum: 0.0f32, steps: 0 } }
                action next(self) -> State {
                    require self.steps < 10;
                    State { sum: self.sum + 0.1f32, steps: self.steps + 1 }
                }
            }
            model m { init = State::init; next = State::next; deadlock = false; }";
        let p = spock_types::load("tiny.spock", tiny, None).unwrap();
        assert!(!tiny_state_space(&p), "the static budget cannot size f32");
        let one = Options { workers: 1, ..Options::default() };
        assert!(
            cpu_report_within_budget(&p, &one, Duration::from_secs(5)).is_some(),
            "a 11-state float model must not build a GPU pipeline"
        );

        // A search that cannot finish inside a GPU launch stays on the GPU path.
        let growing = "struct State { xs: Seq<Int> }
            impl State {
                action init() -> State { State { xs: [] } }
                action next(self) -> State { State { xs: self.xs.push(1) } }
            }
            model m { init = State::init; next = State::next; deadlock = false; }";
        let g = spock_types::load("growing.spock", growing, None).unwrap();
        assert!(
            cpu_report_within_gpu_launch(&g, &one).is_none(),
            "a growing sequence cannot finish in 50 ms"
        );

        // Callers' own budgets keep the model on the path they chose.
        let budgeted = Options { max_distinct: Some(5), ..Options::default() };
        assert!(cpu_report_within_gpu_launch(&p, &budgeted).is_none());
    }

    #[test]
    fn a_tiny_rational_model_is_finished_on_the_cpu_inside_a_gpu_launch() {
        let tiny = "struct State { a: Rational, steps: Int }
            impl State {
                action init() -> State { State { a: Rational::new(0, 1), steps: 0 } }
                action next(self) -> State {
                    require self.steps < 5;
                    State { a: self.a + Rational::new(1, 3), steps: self.steps + 1 }
                }
            }
            model m { init = State::init; next = State::next; deadlock = false; }";
        let p = spock_types::load("tiny_rational.spock", tiny, None).unwrap();
        assert!(!tiny_state_space(&p), "the static budget cannot size a Rational");
        let one = Options { workers: 1, ..Options::default() };
        assert!(
            cpu_report_within_gpu_launch(&p, &one).is_some(),
            "a six-state rational model must not build a GPU pipeline"
        );
    }

    #[test]
    fn an_explicit_gpu_flag_is_never_probed_away() {
        let tiny = "struct State { sum: f32, steps: Int }
            impl State {
                action init() -> State { State { sum: 0.0f32, steps: 0 } }
                action next(self) -> State {
                    require self.steps < 10;
                    State { sum: self.sum + 0.1f32, steps: self.steps + 1 }
                }
            }
            model m { init = State::init; next = State::next; deadlock = false; }";
        let p = spock_types::load("tiny.spock", tiny, None).unwrap();
        // A configured GPU preference probes the CPU first ...
        assert!(probe_candidate(true, true, &p));
        // ... but an explicit --gpu sets prefer_cpu_for_tiny = false and is respected.
        assert!(!probe_candidate(true, false, &p));
        // Without a GPU there is nothing to probe for.
        assert!(!probe_candidate(false, true, &p));
    }

    #[test]
    fn tiny_budget_counts_the_product_and_leaves_unknowns_on_the_gpu_path() {
        for (ty, tiny) in [("0..=127", true), ("0..=128", false), ("Int", false)] {
            let source = format!(
                "struct State {{ f: Bool, x: {ty} }}
                impl State {{
                    action init() -> State {{ State {{ f: true, x: 0 }} }}
                    action next(self) -> State {{ self }}
                }}
                model m {{ init = State::init; next = State::next; }}"
            );
            let p = spock_types::load("test.spock", &source, None).unwrap();
            assert_eq!(tiny_state_space(&p), tiny, "{ty}");
        }
    }

    #[test]
    fn capping_a_suite_keeps_one_native_float_session_per_model() {
        let cache = CacheSettings { enabled: false, dir: None };
        let mut program = Program::default();
        program.tys.push(spock_ir::Type::Int);
        let native = ProofSettings { solver: Solver::Native, ..ProofSettings::default() };
        let budget = WorkerBudget::from_flag(Some(8)).unwrap();
        let lanes = budget.lanes(3);
        assert_eq!(lanes.len(), 3);
        for &lane in &lanes {
            assert_eq!(native.options(&program, lane, &cache).workers, lane.get());
        }
        program.tys.push(spock_ir::Type::Float(spock_ir::float::FloatType::F64));
        for lane in lanes.into_iter().chain(budget.lanes(1)) {
            assert_eq!(native.options(&program, lane, &cache).workers, 1);
            for solver in [Solver::Z3, Solver::Cvc5] {
                let external = ProofSettings { solver, ..native.clone() };
                assert_eq!(external.options(&program, lane, &cache).workers, lane.get());
            }
        }
    }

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
