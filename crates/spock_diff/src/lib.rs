//! Structural and behavioural semantic diff for Spock (`.spock`) and TLA+ (`.tla` + `.cfg`)
//! specifications (RFD0028).

pub mod bisim;
pub mod canonical;
pub mod format;
pub mod isomorphism;
pub mod load;
pub mod migrate_cache;
pub mod structural;
pub mod witness;

use std::{
    collections::BTreeMap,
    num::NonZeroUsize,
    path::{Path, PathBuf},
    time::{Duration, Instant},
};

use serde::{Deserialize, Serialize};
use spock_engine::{ExploredGraph, GraphOptions, explore_graph};
use spock_ir::Program;

pub use format::format_human;
pub use structural::{ActionChange, ActionsDiff, AddedRemovedDiff, NameChangeDiff, StructuralDiff};
pub use witness::{PropertyStatus, PropertyVerdict, Witness};

use crate::{
    bisim::{
        BisimOutcome, BisimResult, NonBisimAnalysis, QuotientGraph, SharedQuotients,
        analyze_bisimulation, check_bisimulation, check_completed_simulation_quotient,
    },
    canonical::{CommonFields, project_labels},
    isomorphism::{
        IsoBudget, IsoResult, check_isomorphism_with_budget, try_exact_state_isomorphism,
    },
    load::{
        InspectedSide, LoadedSource, git_changed_specs, git_repo_root, load_side_from_disk_cached,
        load_side_from_git_cached, lower_model, pair_models, resolve_git_base,
    },
    migrate_cache::LazyMigrateCache,
    witness::{
        compare_properties, evaluate_properties_with_workers, find_observable_trace_witness,
        find_structural_trace_witness, format_trace,
    },
};

/// Default per-side state exploration cap (`100_000`).
///
/// Peak RSS of `explore_graph` scales linearly with explored states (`~1–80 KB/state` across both
/// sides depending on state record size). `100_000` keeps worst-case complex specs (e.g. KRaft,
/// VSR) under ~8 GB RSS and ~12s while resolving ~59% of real-world specs out of the box.
pub const DEFAULT_MAX_STATES: u64 = 100_000;

/// Options controlling `spock diff`.
#[derive(Clone, Debug)]
pub struct DiffOptions {
    /// Maximum distinct states explored per side (default `100_000`).
    pub max_states: u64,
    /// Optional maximum BFS depth per side.
    pub depth: Option<u32>,
    /// Structural diff only (skip behavioural transition-system exploration).
    pub structural_only: bool,
    /// Optional model name filter.
    pub model: Option<String>,
    /// Worker budget for parallel exploration (`None` or `Some(0)` = auto
    /// `std::thread::available_parallelism()`, `Some(1)` = strictly sequential on the current
    /// thread). Split cleanly as `(ceil(N/2), floor(N/2))` across concurrent A || B sides when
    /// `N >= 2`, and passed in full to one-sided exploration and single-sided temporal rechecks.
    pub workers: Option<usize>,
    /// Bypass the on-disk TLA+/Quint migration cache (disables both reads and writes).
    pub no_cache: bool,
    /// Optional override for the base cache directory (defaults to `$SPOCK_CACHE_DIR` or platform
    /// cache directory).
    pub cache_dir: Option<PathBuf>,
}

impl Default for DiffOptions {
    fn default() -> Self {
        Self {
            max_states: DEFAULT_MAX_STATES,
            depth: None,
            structural_only: false,
            model: None,
            workers: None,
            no_cache: false,
            cache_dir: None,
        }
    }
}

/// Per-side worker budgets allocated from [`DiffOptions::workers`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SideWorkerBudgets {
    pub a: usize,
    pub b: usize,
}

impl DiffOptions {
    /// Resolves the effective worker budget (`>= 1`).
    pub fn effective_workers(&self) -> usize {
        match self.workers {
            Some(0) | None => {
                std::thread::available_parallelism().map(NonZeroUsize::get).unwrap_or(1)
            }
            Some(n) => n,
        }
    }

    /// Splits a multi-worker budget (`>= 2`) across concurrent sides A and B as
    /// `(ceil(N/2), floor(N/2))`. Returns `(1, 1)` when running sequentially.
    pub fn side_worker_budgets(&self) -> SideWorkerBudgets {
        let total = self.effective_workers();
        if total >= 2 {
            SideWorkerBudgets { a: total.div_ceil(2), b: total / 2 }
        } else {
            SideWorkerBudgets { a: 1, b: 1 }
        }
    }
}

/// Cache outcome for loading/migrating one side of a diff.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum MigrationCacheStatus {
    /// Native `.spock` or absent side; no migration was required.
    #[default]
    NotApplicable,
    /// Migrated output served from the content-addressed migration cache.
    Hit,
    /// Cache miss: migrated freshly (and committed to the cache when cacheable).
    Miss,
    /// Cache bypassed via `--no-cache` or `SPOCK_NO_CACHE=1`.
    Bypassed,
}

impl MigrationCacheStatus {
    pub fn as_str(self) -> &'static str {
        match self {
            MigrationCacheStatus::NotApplicable => "n/a",
            MigrationCacheStatus::Hit => "hit",
            MigrationCacheStatus::Miss => "miss",
            MigrationCacheStatus::Bypassed => "bypassed",
        }
    }
}

/// Phase timing for loading (and optionally migrating) one side.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SideLoadTiming {
    pub path: String,
    pub cache_status: MigrationCacheStatus,
    pub migrate_duration: Duration,
    pub total_load_duration: Duration,
}

/// Phase timings for one compared model pair.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ModelPairTiming {
    pub model_a: Option<String>,
    pub model_b: Option<String>,
    pub lower_duration: Duration,
    pub explore_a_duration: Duration,
    pub explore_b_duration: Duration,
    pub compare_duration: Duration,
}

/// End-to-end phase timings for a `spock diff` invocation (printed on `stderr` when
/// `SPOCK_TIMINGS=1` is set).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct DiffTimings {
    pub side_a_loads: Vec<SideLoadTiming>,
    pub side_b_loads: Vec<SideLoadTiming>,
    pub pairs: Vec<ModelPairTiming>,
    pub total_duration: Duration,
}

/// Combined reports and phase timings returned by `diff_*_with_timings`.
#[derive(Clone, Debug)]
pub struct DiffOutput {
    pub reports: Vec<DiffReport>,
    pub timings: DiffTimings,
}

/// Identifies one side in a JSON `DiffReport`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SideInfo {
    pub path: String,
    pub cfg: Option<String>,
    pub model: Option<String>,
}

/// Semantic comparison verdict between side A and side B.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Verdict {
    Identical,
    Bisimilar,
    #[serde(rename = "refines_a_b")]
    RefinesAB,
    #[serde(rename = "refines_b_a")]
    RefinesBA,
    Differs,
    Unknown,
    Error,
}

impl Verdict {
    pub fn as_str(self) -> &'static str {
        match self {
            Verdict::Identical => "identical",
            Verdict::Bisimilar => "bisimilar",
            Verdict::RefinesAB => "refines_a_b",
            Verdict::RefinesBA => "refines_b_a",
            Verdict::Differs => "differs",
            Verdict::Unknown => "unknown",
            Verdict::Error => "error",
        }
    }

    /// Exit code per RFD0028 contract:
    /// 0 identical; 1 bisimilar; 2 refines (one direction); 3 differs; 15 unknown; 150 error.
    pub fn exit_code(self) -> u8 {
        match self {
            Verdict::Identical => 0,
            Verdict::Bisimilar => 1,
            Verdict::RefinesAB | Verdict::RefinesBA => 2,
            Verdict::Differs => 3,
            Verdict::Unknown => 15,
            Verdict::Error => 150,
        }
    }

    /// Severity rank used to pick the worst verdict across multiple model pairs.
    pub fn severity(self) -> u8 {
        match self {
            Verdict::Identical => 0,
            Verdict::Bisimilar => 1,
            Verdict::RefinesAB | Verdict::RefinesBA => 2,
            Verdict::Differs => 3,
            Verdict::Unknown => 4,
            Verdict::Error => 5,
        }
    }
}

/// Worst exit code across a slice of `DiffReport`s (0 if empty).
pub fn worst_exit_code(reports: &[DiffReport]) -> u8 {
    reports.iter().map(|r| r.verdict).max_by_key(|v| v.severity()).map_or(0, Verdict::exit_code)
}

/// Exact behavioural statistics for one explored side.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct BehaviourSide {
    pub states: u64,
    pub depth: u32,
    pub deadlocks: u64,
    pub truncated: bool,
}

impl BehaviourSide {
    fn from_graph(g: &ExploredGraph) -> Self {
        Self {
            states: g.state_count() as u64,
            depth: g.depth,
            deadlocks: g.deadlocks,
            truncated: g.truncated,
        }
    }
}

/// Behavioural comparison statistics for both sides.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct BehaviourDiff {
    pub a: BehaviourSide,
    pub b: BehaviourSide,
}

/// One JSON line emitted by `spock diff --json` (and returned by `spock_diff` MCP tool).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct DiffReport {
    pub a: SideInfo,
    pub b: SideInfo,
    pub verdict: Verdict,
    pub structural: StructuralDiff,
    pub behaviour: Option<BehaviourDiff>,
    pub witness: Option<Witness>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub properties: Vec<PropertyVerdict>,
    pub notes: Vec<String>,
}

enum SideExploreError {
    SideA(String),
    SideB(String),
}

struct ExploredSides {
    a: ExploredGraph,
    b: ExploredGraph,
}

/// Explores side A and side B transition systems, running them concurrently under
/// `std::thread::scope` when `options.effective_workers() >= 2` with per-side worker budgets
/// `(ceil(N/2), floor(N/2))` passed into `GraphOptions::workers`, and strictly sequentially on
/// the current thread with `workers = 1` when `effective_workers <= 1`.
///
/// Always enforces deterministic A-first error precedence after joining both sides so errors
/// match sequential execution even if side B fails before side A in wall time.
fn explore_both_sides(
    prog_a: &Program,
    prog_b: &Program,
    base_opts: &GraphOptions,
    options: &DiffOptions,
    timing: &mut ModelPairTiming,
) -> Result<ExploredSides, SideExploreError> {
    let total = options.effective_workers();
    let sequential = |timing: &mut ModelPairTiming| -> Result<ExploredSides, SideExploreError> {
        let full_opts = GraphOptions { workers: total, ..base_opts.clone() };
        let t_a = Instant::now();
        let res_a = explore_graph(prog_a, &full_opts);
        timing.explore_a_duration = t_a.elapsed();
        let a = res_a.map_err(SideExploreError::SideA)?;
        let t_b = Instant::now();
        let res_b = explore_graph(prog_b, &full_opts);
        timing.explore_b_duration = t_b.elapsed();
        let b = res_b.map_err(SideExploreError::SideB)?;
        Ok(ExploredSides { a, b })
    };

    if total <= 1 {
        return sequential(timing);
    }

    let budgets = options.side_worker_budgets();
    let opts_a = GraphOptions { workers: budgets.a, ..base_opts.clone() };
    let opts_b = GraphOptions { workers: budgets.b, ..base_opts.clone() };

    std::thread::scope(|s| {
        let spawned =
            std::thread::Builder::new().name("spock-diff-b".into()).spawn_scoped(s, || {
                let t_b = Instant::now();
                let res = explore_graph(prog_b, &opts_b);
                (res, t_b.elapsed())
            });
        match spawned {
            Ok(handle_b) => {
                let t_a = Instant::now();
                let res_a = explore_graph(prog_a, &opts_a);
                timing.explore_a_duration = t_a.elapsed();
                let (res_b, dur_b) = handle_b.join().unwrap_or_else(|_| {
                    (Err("the engine panicked during graph exploration".to_owned()), Duration::ZERO)
                });
                timing.explore_b_duration = dur_b;
                // Enforce deterministic A-first error precedence regardless of thread completion order.
                let a = res_a.map_err(SideExploreError::SideA)?;
                let b = res_b.map_err(SideExploreError::SideB)?;
                Ok(ExploredSides { a, b })
            }
            Err(_) => sequential(timing),
        }
    })
}

type EvaluatedProperties = BTreeMap<String, (String, PropertyStatus)>;

struct EvaluatedSides {
    a: EvaluatedProperties,
    b: EvaluatedProperties,
}

/// Evaluates properties for both sides, running two-sided temporal/liveness rechecks concurrently
/// under `std::thread::scope` when `options.effective_workers() >= 2` and splitting the worker
/// budget `(ceil(N/2), floor(N/2))`. Preserves exact A-then-B result ordering.
fn evaluate_both_properties(
    prog_a: &Program,
    ga: &ExploredGraph,
    prog_b: &Program,
    gb: &ExploredGraph,
    options: &DiffOptions,
) -> EvaluatedSides {
    let total = options.effective_workers();
    let a_has_temporal = !ga.truncated && !prog_a.model.properties.is_empty();
    let b_has_temporal = !gb.truncated && !prog_b.model.properties.is_empty();

    if total >= 2 && a_has_temporal && b_has_temporal {
        let budgets = options.side_worker_budgets();
        return std::thread::scope(|s| {
            let spawned = std::thread::Builder::new()
                .name("spock-diff-props-b".into())
                .spawn_scoped(s, || {
                    evaluate_properties_with_workers(prog_b, gb, options.max_states, budgets.b)
                });
            match spawned {
                Ok(handle_b) => {
                    let a =
                        evaluate_properties_with_workers(prog_a, ga, options.max_states, budgets.a);
                    let b = handle_b.join().unwrap_or_else(|_| {
                        evaluate_properties_with_workers(prog_b, gb, options.max_states, 1)
                    });
                    EvaluatedSides { a, b }
                }
                Err(_) => EvaluatedSides {
                    a: evaluate_properties_with_workers(prog_a, ga, options.max_states, total),
                    b: evaluate_properties_with_workers(prog_b, gb, options.max_states, total),
                },
            }
        });
    }

    let per_side = if a_has_temporal || b_has_temporal { total } else { 1 };
    let a = evaluate_properties_with_workers(prog_a, ga, options.max_states, per_side);
    let b = evaluate_properties_with_workers(prog_b, gb, options.max_states, per_side);
    EvaluatedSides { a, b }
}

/// Maximum prefix size for the optional renaming-isomorphism hint on truncated pairs with
/// different schemas. Larger truncated prefixes use only the O(V + E) exact-state fast path.
const TRUNCATED_PREFIX_RENAME_LIMIT: usize = 4_096;

/// Tight budget for the optional small-prefix renaming-isomorphism hint on truncated pairs.
const TRUNCATED_PREFIX_RENAME_BUDGET: IsoBudget = IsoBudget {
    max_states: TRUNCATED_PREFIX_RENAME_LIMIT,
    max_search_nodes: 64,
    max_work_units: 256_000,
};

/// Diffs two already-lowered `spock_ir::Program`s with exact transition-system exploration.
pub fn diff_programs(
    info_a: SideInfo,
    prog_a: &Program,
    info_b: SideInfo,
    prog_b: &Program,
    options: &DiffOptions,
) -> DiffReport {
    diff_programs_with_iso_budget(info_a, prog_a, info_b, prog_b, options, IsoBudget::default())
}

/// Same as [`diff_programs`], with an explicit isomorphism resource budget.
pub fn diff_programs_with_iso_budget(
    info_a: SideInfo,
    prog_a: &Program,
    info_b: SideInfo,
    prog_b: &Program,
    options: &DiffOptions,
    iso_budget: IsoBudget,
) -> DiffReport {
    let mut timing = ModelPairTiming::default();
    diff_programs_with_iso_budget_timed(
        info_a,
        prog_a,
        info_b,
        prog_b,
        options,
        iso_budget,
        &mut timing,
    )
}

fn diff_programs_with_iso_budget_timed(
    info_a: SideInfo,
    prog_a: &Program,
    info_b: SideInfo,
    prog_b: &Program,
    options: &DiffOptions,
    iso_budget: IsoBudget,
    timing: &mut ModelPairTiming,
) -> DiffReport {
    let structural = structural::structural_diff(prog_a, prog_b);
    let mut notes = Vec::new();

    if options.structural_only {
        notes.push("structural-only mode (--structural): behavioural exploration skipped".into());
        return DiffReport {
            a: info_a,
            b: info_b,
            verdict: Verdict::Unknown,
            structural,
            behaviour: None,
            witness: None,
            properties: Vec::new(),
            notes,
        };
    }

    let graph_opts = GraphOptions {
        max_states: options.max_states,
        max_depth: options.depth,
        ..Default::default()
    };

    let ExploredSides { a: ga, b: gb } =
        match explore_both_sides(prog_a, prog_b, &graph_opts, options, timing) {
            Ok(sides) => sides,
            Err(err) => {
                match err {
                    SideExploreError::SideA(msg) => {
                        notes.push(format!("error exploring side a: {msg}"));
                    }
                    SideExploreError::SideB(msg) => {
                        notes.push(format!("error exploring side b: {msg}"));
                    }
                }
                return DiffReport {
                    a: info_a,
                    b: info_b,
                    verdict: Verdict::Error,
                    structural,
                    behaviour: None,
                    witness: None,
                    properties: Vec::new(),
                    notes,
                };
            }
        };

    let t_cmp = Instant::now();
    let report = move || -> DiffReport {
        if let Some(reason) = &ga.truncation_reason {
            notes.push(format!("side a truncated: {reason}"));
        }
        if let Some(reason) = &gb.truncation_reason {
            notes.push(format!("side b truncated: {reason}"));
        }

        let behaviour =
            BehaviourDiff { a: BehaviourSide::from_graph(&ga), b: BehaviourSide::from_graph(&gb) };

        // Per-property verdict table (recorded even when exploration stopped early).
        let EvaluatedSides { a: props_a, b: props_b } =
            evaluate_both_properties(prog_a, &ga, prog_b, &gb, options);
        let (properties, prop_witness) = compare_properties(&props_a, &props_b);

        // If either side stopped due to a post-violation runtime evaluation error, exploration is
        // incomplete: never claim `identical`, `bisimilar`, `refines_*`, or `differs` from a
        // stopped graph. Sound verdict is `unknown` (exit 15) with `truncated: true`.
        if ga.stopped_reason.is_some() || gb.stopped_reason.is_some() {
            return DiffReport {
                a: info_a,
                b: info_b,
                verdict: Verdict::Unknown,
                structural,
                behaviour: Some(behaviour),
                witness: None,
                properties,
                notes,
            };
        }

        if let Some(pw) = prop_witness {
            if let Witness::Property { formula, side } = &pw {
                let other = if side == "a" { "b" } else { "a" };
                notes.push(format!(
                    "property `{formula}` holds on side {side} and fails on side {other}"
                ));
            }
            return DiffReport {
                a: info_a,
                b: info_b,
                verdict: Verdict::Differs,
                structural,
                behaviour: Some(behaviour),
                witness: Some(pw),
                properties,
                notes,
            };
        }

        let common = CommonFields::compute(prog_a, prog_b);
        let projected = if !common.is_empty() {
            Some(project_labels(&common, prog_a, &ga, prog_b, &gb))
        } else {
            None
        };

        let both_complete = !ga.truncated && !gb.truncated;
        let mut deferred_bisim: Option<Box<NonBisimAnalysis<'_>>> = None;
        let mut iso_undecided = false;

        // 1. Proven isomorphism -> Identical.
        if both_complete {
            let exact_labels = projected
                .as_ref()
                .filter(|_| common.exact_schema_match)
                .map(|p| (p.a_labels.as_slice(), p.b_labels.as_slice()));
            match check_isomorphism_with_budget(&ga, &gb, exact_labels, iso_budget) {
                IsoResult::Isomorphic { exact_states } => {
                    if !exact_states {
                        notes.push(
                            "proven transition-system isomorphism up to field/value renaming"
                                .into(),
                        );
                    }
                    return DiffReport {
                        a: info_a,
                        b: info_b,
                        verdict: Verdict::Identical,
                        structural,
                        behaviour: Some(behaviour),
                        witness: None,
                        properties,
                        notes,
                    };
                }
                IsoResult::NotIsomorphic => {}
                IsoResult::Unknown(reason) => {
                    iso_undecided = true;
                    notes.push(format!("isomorphism undecided: {reason}"));
                }
            }

            // 2. Proven observable bisimulation / completed simulation (when common fields exist).
            if let Some(proj) = &projected {
                match analyze_bisimulation(&ga, &gb, Some((&proj.a_labels, &proj.b_labels))) {
                    BisimOutcome::Bisimilar => {
                        notes.push(format!(
                            "proven observable bisimulation over common field(s): {}",
                            common.names.join(", ")
                        ));
                        return DiffReport {
                            a: info_a,
                            b: info_b,
                            verdict: Verdict::Bisimilar,
                            structural,
                            behaviour: Some(behaviour),
                            witness: None,
                            properties,
                            notes,
                        };
                    }
                    BisimOutcome::NotBisimilar(analysis) => {
                        deferred_bisim = Some(analysis);
                    }
                    BisimOutcome::Unknown(reason) => {
                        notes.push(format!("bisimulation undecided: {reason}"));
                    }
                }

                let (a_refines_b, b_refines_a) = if ga.initial_count == 0 || gb.initial_count == 0 {
                    (Some(ga.initial_count == 0), Some(gb.initial_count == 0))
                } else {
                    let quots = deferred_bisim
                        .as_deref()
                        .and_then(NonBisimAnalysis::build_quotients)
                        .or_else(|| {
                            let qa = QuotientGraph::try_from_raw(&ga, &proj.a_labels)?;
                            let qb = QuotientGraph::try_from_raw(&gb, &proj.b_labels)?;
                            Some(SharedQuotients { qa, qb })
                        });
                    match quots {
                        Some(quots) => (
                            check_completed_simulation_quotient(
                                &quots.qa,
                                &quots.qb,
                                common.a_has_extra_fields,
                            ),
                            check_completed_simulation_quotient(
                                &quots.qb,
                                &quots.qa,
                                common.b_has_extra_fields,
                            ),
                        ),
                        None => (None, None),
                    }
                };
                match (a_refines_b, b_refines_a) {
                    (Some(true), Some(false)) => {
                        notes.push(format!(
                            "every observable behavior of a is simulated by b over field(s): {}",
                            common.names.join(", ")
                        ));
                        return DiffReport {
                            a: info_a,
                            b: info_b,
                            verdict: Verdict::RefinesAB,
                            structural,
                            behaviour: Some(behaviour),
                            witness: None,
                            properties,
                            notes,
                        };
                    }
                    (Some(false), Some(true)) => {
                        notes.push(format!(
                            "every observable behavior of b is simulated by a over field(s): {}",
                            common.names.join(", ")
                        ));
                        return DiffReport {
                            a: info_a,
                            b: info_b,
                            verdict: Verdict::RefinesBA,
                            structural,
                            behaviour: Some(behaviour),
                            witness: None,
                            properties,
                            notes,
                        };
                    }
                    _ => {}
                }
            }
        }

        // 3. Sound witness search for Differs (works under truncation too when within complete_depth).
        if let Some(proj) = &projected {
            let w_a = find_observable_trace_witness(
                prog_a,
                &ga,
                &proj.a_labels,
                &gb,
                &proj.b_labels,
                "a",
            );
            let w_b = find_observable_trace_witness(
                prog_b,
                &gb,
                &proj.b_labels,
                &ga,
                &proj.a_labels,
                "b",
            );
            let best = match (w_a, w_b) {
                (Some(wa), Some(wb)) => {
                    let la = match &wa {
                        Witness::Trace { trace, .. } => trace.len(),
                        _ => usize::MAX,
                    };
                    let lb = match &wb {
                        Witness::Trace { trace, .. } => trace.len(),
                        _ => usize::MAX,
                    };
                    if la <= lb { Some(wa) } else { Some(wb) }
                }
                (Some(wa), None) => Some(wa),
                (None, Some(wb)) => Some(wb),
                (None, None) => None,
            };
            if let Some(witness) = best {
                return DiffReport {
                    a: info_a,
                    b: info_b,
                    verdict: Verdict::Differs,
                    structural,
                    behaviour: Some(behaviour),
                    witness: Some(witness),
                    properties,
                    notes,
                };
            }
        }

        // 4. Renaming-invariant structural trace witness (complete graphs only).
        if let Some(witness) = find_structural_trace_witness(prog_a, &ga, prog_b, &gb) {
            return DiffReport {
                a: info_a,
                b: info_b,
                verdict: Verdict::Differs,
                structural,
                behaviour: Some(behaviour),
                witness: Some(witness),
                properties,
                notes,
            };
        }

        // 5. Verified distinguishing HML formula (lazily reconstructed only after trace search fails).
        if let (Some(analysis), Some(proj)) = (deferred_bisim, &projected) {
            let render_label =
                |id: u32| proj.render_predicate(id, &common, prog_a, &ga, prog_b, &gb);
            if let Some(hml) = analysis.synthesize_hml_witness_with(&render_label) {
                notes.push("distinguished by verified Hennessy-Milner modal formula".into());
                return DiffReport {
                    a: info_a,
                    b: info_b,
                    verdict: Verdict::Differs,
                    structural,
                    behaviour: Some(behaviour),
                    witness: Some(Witness::Property {
                        formula: hml.formula,
                        side: hml.side.to_owned(),
                    }),
                    properties,
                    notes,
                };
            }
        }
        if both_complete
            && projected.is_none()
            && let BisimResult::NotBisimilar { distinguishing: Some(hml) } =
                check_bisimulation(&ga, &gb, None)
        {
            notes.push("distinguished by verified Hennessy-Milner modal formula".into());
            return DiffReport {
                a: info_a,
                b: info_b,
                verdict: Verdict::Differs,
                structural,
                behaviour: Some(behaviour),
                witness: Some(Witness::Property {
                    formula: hml.formula,
                    side: hml.side.to_owned(),
                }),
                properties,
                notes,
            };
        }

        // 6. Sound fallback: never guess!
        if !both_complete {
            if ga.truncated
                && gb.truncated
                && ga.stopped_reason.is_none()
                && gb.stopped_reason.is_none()
                && !ga.is_empty()
                && ga.state_count() == gb.state_count()
                && ga.depth == gb.depth
                && ga.initial_count == gb.initial_count
                && ga.deadlocks == gb.deadlocks
                && ga.edge_count() == gb.edge_count()
            {
                let exact_prefix_iso =
                    projected.as_ref().filter(|_| common.exact_schema_match).is_some_and(|p| {
                        try_exact_state_isomorphism(&ga, &gb, &p.a_labels, &p.b_labels).is_some()
                    });
                let small_renamed_prefix_iso = !exact_prefix_iso
                    && !common.exact_schema_match
                    && ga.state_count() <= TRUNCATED_PREFIX_RENAME_LIMIT
                    && matches!(
                        check_isomorphism_with_budget(
                            &ga,
                            &gb,
                            None,
                            TRUNCATED_PREFIX_RENAME_BUDGET
                        ),
                        IsoResult::Isomorphic { .. }
                    );
                if exact_prefix_iso || small_renamed_prefix_iso {
                    notes.push(format!(
                    "explored prefixes ({} states each) are isomorphic up to renaming; verdict stays unknown — raise --max-states to prove",
                    ga.state_count()
                ));
                }
            }
            notes.push(
                "exploration truncated before proving equivalence or finding a verified witness"
                    .into(),
            );
        } else if iso_undecided {
            notes.push(
            "isomorphism could not be decided within budget and no verified witness could be constructed"
                .into(),
        );
        } else {
            notes.push(
            "transition systems are non-isomorphic by invariant/refinement search (no independent non-isomorphism certificate), but no verified witness could be constructed without a field mapping"
                .into(),
        );
        }
        DiffReport {
            a: info_a,
            b: info_b,
            verdict: Verdict::Unknown,
            structural,
            behaviour: Some(behaviour),
            witness: None,
            properties,
            notes,
        }
    };
    timing.compare_duration = t_cmp.elapsed();
    report()
}

/// Diffs two inspected sides across all paired models.
pub fn diff_inspected_sides(
    a: &InspectedSide,
    b: &InspectedSide,
    options: &DiffOptions,
) -> Vec<DiffReport> {
    let mut pair_timings = Vec::new();
    diff_inspected_sides_timed(a, b, options, &mut pair_timings)
}

fn diff_inspected_sides_timed(
    a: &InspectedSide,
    b: &InspectedSide,
    options: &DiffOptions,
    pair_timings: &mut Vec<ModelPairTiming>,
) -> Vec<DiffReport> {
    let pairs = match pair_models(a, b, options.model.as_deref()) {
        Ok(p) => p,
        Err(err) => {
            return vec![DiffReport {
                a: SideInfo { path: a.path.clone(), cfg: a.cfg.clone(), model: None },
                b: SideInfo { path: b.path.clone(), cfg: b.cfg.clone(), model: None },
                verdict: Verdict::Error,
                structural: StructuralDiff::default(),
                behaviour: None,
                witness: None,
                properties: Vec::new(),
                notes: vec![err],
            }];
        }
    };

    let mut reports = Vec::with_capacity(pairs.len());
    for (ma, mb) in pairs {
        let mut base_notes = Vec::new();
        base_notes.extend(a.notes.iter().cloned());
        base_notes.extend(b.notes.iter().cloned());

        match (ma, mb) {
            (Some(name_a), Some(name_b)) => {
                let mut timing = ModelPairTiming {
                    model_a: Some(name_a.clone()),
                    model_b: Some(name_b.clone()),
                    ..ModelPairTiming::default()
                };
                let info_a = SideInfo {
                    path: a.path.clone(),
                    cfg: a.cfg.clone(),
                    model: Some(name_a.clone()),
                };
                let info_b = SideInfo {
                    path: b.path.clone(),
                    cfg: b.cfg.clone(),
                    model: Some(name_b.clone()),
                };
                let t_lower = Instant::now();
                let loaded_a = lower_model(a, Some(&name_a));
                let loaded_b = lower_model(b, Some(&name_b));
                timing.lower_duration = t_lower.elapsed();
                match (loaded_a, loaded_b) {
                    (Ok(la), Ok(lb)) => {
                        let mut rep = diff_programs_with_iso_budget_timed(
                            info_a,
                            &la.program,
                            info_b,
                            &lb.program,
                            options,
                            IsoBudget::default(),
                            &mut timing,
                        );
                        if !base_notes.is_empty() {
                            base_notes.extend(rep.notes);
                            rep.notes = base_notes;
                        }
                        reports.push(rep);
                    }
                    (Err(ea), Err(eb)) => {
                        base_notes.push(format!("side a error: {ea}"));
                        base_notes.push(format!("side b error: {eb}"));
                        reports.push(error_report(info_a, info_b, base_notes));
                    }
                    (Err(ea), Ok(_)) => {
                        base_notes.push(format!("side a error: {ea}"));
                        reports.push(error_report(info_a, info_b, base_notes));
                    }
                    (Ok(_), Err(eb)) => {
                        base_notes.push(format!("side b error: {eb}"));
                        reports.push(error_report(info_a, info_b, base_notes));
                    }
                }
                pair_timings.push(timing);
            }
            (Some(name_a), None) => {
                let mut timing = ModelPairTiming {
                    model_a: Some(name_a.clone()),
                    model_b: None,
                    ..ModelPairTiming::default()
                };
                reports.push(diff_one_sided(a, &name_a, b, true, options, base_notes, &mut timing));
                pair_timings.push(timing);
            }
            (None, Some(name_b)) => {
                let mut timing = ModelPairTiming {
                    model_a: None,
                    model_b: Some(name_b.clone()),
                    ..ModelPairTiming::default()
                };
                reports.push(diff_one_sided(
                    b,
                    &name_b,
                    a,
                    false,
                    options,
                    base_notes,
                    &mut timing,
                ));
                pair_timings.push(timing);
            }
            (None, None) => {}
        }
    }
    reports
}

/// Handles a model present only on one side (e.g. added or removed file/model in git mode).
fn diff_one_sided(
    present: &InspectedSide,
    model_name: &str,
    absent: &InspectedSide,
    present_is_a: bool,
    options: &DiffOptions,
    mut notes: Vec<String>,
    timing: &mut ModelPairTiming,
) -> DiffReport {
    let present_info = SideInfo {
        path: present.path.clone(),
        cfg: present.cfg.clone(),
        model: Some(model_name.to_owned()),
    };
    let absent_info = SideInfo { path: absent.path.clone(), cfg: absent.cfg.clone(), model: None };
    let (info_a, info_b) =
        if present_is_a { (present_info, absent_info) } else { (absent_info, present_info) };

    let t_lower = Instant::now();
    let loaded = match lower_model(present, Some(model_name)) {
        Ok(l) => {
            timing.lower_duration = t_lower.elapsed();
            l
        }
        Err(err) => {
            timing.lower_duration = t_lower.elapsed();
            notes.push(format!("failed to load model `{model_name}`: {err}"));
            return error_report(info_a, info_b, notes);
        }
    };

    let empty_prog = Program::default();
    let structural = if present_is_a {
        structural::structural_diff(&loaded.program, &empty_prog)
    } else {
        structural::structural_diff(&empty_prog, &loaded.program)
    };

    notes.push(if present_is_a {
        format!("model `{model_name}` exists only in side a (removed)")
    } else {
        format!("model `{model_name}` exists only in side b (added)")
    });

    if options.structural_only {
        return DiffReport {
            a: info_a,
            b: info_b,
            verdict: Verdict::Unknown,
            structural,
            behaviour: None,
            witness: None,
            properties: Vec::new(),
            notes,
        };
    }

    let graph_opts = GraphOptions {
        max_states: options.max_states,
        max_depth: options.depth,
        workers: options.effective_workers(),
        ..Default::default()
    };
    let t_exp = Instant::now();
    let g = match explore_graph(&loaded.program, &graph_opts) {
        Ok(g) => {
            if present_is_a {
                timing.explore_a_duration = t_exp.elapsed();
            } else {
                timing.explore_b_duration = t_exp.elapsed();
            }
            g
        }
        Err(err) => {
            if present_is_a {
                timing.explore_a_duration = t_exp.elapsed();
            } else {
                timing.explore_b_duration = t_exp.elapsed();
            }
            notes.push(format!("error exploring `{model_name}`: {err}"));
            return error_report(info_a, info_b, notes);
        }
    };

    let t_cmp = Instant::now();
    let present_beh = BehaviourSide::from_graph(&g);
    let empty_beh = BehaviourSide::default();
    let behaviour = if present_is_a {
        BehaviourDiff { a: present_beh, b: empty_beh }
    } else {
        BehaviourDiff { a: empty_beh, b: present_beh }
    };

    let report = if g.initial_count > 0 {
        let side = if present_is_a { "a" } else { "b" };
        let trace = format_trace(&loaded.program, &g, &[0]);
        DiffReport {
            a: info_a,
            b: info_b,
            verdict: Verdict::Differs,
            structural,
            behaviour: Some(behaviour),
            witness: Some(Witness::Trace { side: side.to_owned(), trace }),
            properties: Vec::new(),
            notes,
        }
    } else if g.truncated {
        DiffReport {
            a: info_a,
            b: info_b,
            verdict: Verdict::Unknown,
            structural,
            behaviour: Some(behaviour),
            witness: None,
            properties: Vec::new(),
            notes,
        }
    } else {
        // Both sides have 0 reachable states.
        DiffReport {
            a: info_a,
            b: info_b,
            verdict: Verdict::Identical,
            structural,
            behaviour: Some(behaviour),
            witness: None,
            properties: Vec::new(),
            notes,
        }
    };
    timing.compare_duration = t_cmp.elapsed();
    report
}

fn error_report(a: SideInfo, b: SideInfo, notes: Vec<String>) -> DiffReport {
    DiffReport {
        a,
        b,
        verdict: Verdict::Error,
        structural: StructuralDiff::default(),
        behaviour: None,
        witness: None,
        properties: Vec::new(),
        notes,
    }
}

/// Pair mode entry point: diffs `(path_a, cfg_a)` against `(path_b, cfg_b)` on disk.
pub fn diff_pair_paths(
    path_a: &Path,
    cfg_a: Option<&Path>,
    path_b: &Path,
    cfg_b: Option<&Path>,
    options: &DiffOptions,
) -> Vec<DiffReport> {
    diff_pair_paths_with_timings(path_a, cfg_a, path_b, cfg_b, options).reports
}

/// Pair mode entry point returning both [`DiffReport`]s and per-phase [`DiffTimings`].
pub fn diff_pair_paths_with_timings(
    path_a: &Path,
    cfg_a: Option<&Path>,
    path_b: &Path,
    cfg_b: Option<&Path>,
    options: &DiffOptions,
) -> DiffOutput {
    let total_start = Instant::now();
    let mut cache = LazyMigrateCache::new(options.no_cache, options.cache_dir.as_deref());
    let loaded_a = load_side_from_disk_cached(path_a, cfg_a, &mut cache);
    let loaded_b = load_side_from_disk_cached(path_b, cfg_b, &mut cache);
    // Flush newly cached migration entries before exploring so concurrent readers see them.
    drop(cache);

    let mut timings = DiffTimings {
        side_a_loads: vec![loaded_a.timing],
        side_b_loads: vec![loaded_b.timing],
        pairs: Vec::new(),
        total_duration: Duration::ZERO,
    };
    let reports =
        diff_inspected_sides_timed(&loaded_a.side, &loaded_b.side, options, &mut timings.pairs);
    timings.total_duration = total_start.elapsed();
    DiffOutput { reports, timings }
}

/// Git mode entry point: discovers all changed spec files in the git repo containing `dir`
/// (compared against `base`, defaulting to `origin/main` else `HEAD`) and diffs each pair.
pub fn diff_git(
    dir: &Path,
    base: Option<&str>,
    options: &DiffOptions,
) -> Result<Vec<DiffReport>, String> {
    diff_git_with_timings(dir, base, options).map(|out| out.reports)
}

/// Git mode entry point returning both [`DiffReport`]s and per-phase [`DiffTimings`].
pub fn diff_git_with_timings(
    dir: &Path,
    base: Option<&str>,
    options: &DiffOptions,
) -> Result<DiffOutput, String> {
    let total_start = Instant::now();
    let repo_root = git_repo_root(dir)?;
    let rev = resolve_git_base(&repo_root, base)?;
    let changed = git_changed_specs(&repo_root, &rev)?;

    let mut cache = LazyMigrateCache::new(options.no_cache, options.cache_dir.as_deref());
    let mut timings = DiffTimings::default();
    let mut all_reports = Vec::new();
    for rel in changed {
        let loaded_a = load_side_from_git_cached(&repo_root, &rev, &rel, &mut cache);
        let worktree_path = repo_root.join(&rel);
        let loaded_b = if worktree_path.exists() {
            let mut l = load_side_from_disk_cached(&worktree_path, None, &mut cache);
            // Use repo-relative display path for cleaner git-mode output.
            l.side.path = rel.clone();
            l.timing.path = rel.clone();
            l
        } else {
            crate::load::LoadedSideWithTiming {
                side: InspectedSide {
                    path: rel.clone(),
                    cfg: None,
                    is_tla: rel.ends_with(".tla"),
                    notes: vec!["file deleted in working tree".into()],
                    models: Ok(Vec::new()),
                    source: LoadedSource::Absent,
                },
                timing: SideLoadTiming {
                    path: rel.clone(),
                    cache_status: MigrationCacheStatus::NotApplicable,
                    migrate_duration: Duration::ZERO,
                    total_load_duration: Duration::ZERO,
                },
            }
        };

        timings.side_a_loads.push(loaded_a.timing);
        timings.side_b_loads.push(loaded_b.timing);

        // Skip library-only `.spock` modules that declare no models on either side.
        if matches!(&loaded_a.side.models, Ok(m) if m.is_empty())
            && matches!(&loaded_b.side.models, Ok(m) if m.is_empty())
        {
            continue;
        }

        all_reports.extend(diff_inspected_sides_timed(
            &loaded_a.side,
            &loaded_b.side,
            options,
            &mut timings.pairs,
        ));
    }
    drop(cache);
    timings.total_duration = total_start.elapsed();
    Ok(DiffOutput { reports: all_reports, timings })
}

/// Convenience helper for in-memory `.spock` string comparison (primarily for tests).
pub fn diff_spock_strs(src_a: &str, src_b: &str, options: &DiffOptions) -> Vec<DiffReport> {
    let make = |name: &str, src: &str| -> InspectedSide {
        let models = spock_syntax::parse(src)
            .map(|f| spock_types::models(&f))
            .map_err(|d| spock_report::diagnostics(&[d], name, src, false));
        InspectedSide {
            path: name.to_owned(),
            cfg: None,
            is_tla: false,
            notes: Vec::new(),
            models,
            source: LoadedSource::MigratedTla { source: src.to_owned(), notes: Vec::new() },
        }
    };
    let a = make("a.spock", src_a);
    let b = make("b.spock", src_b);
    diff_inspected_sides(&a, &b, options)
}
