//! `spock x fuzz`: AFL-style coverage-guided greybox differential fuzzer for Spock.
//!
//! Combines:
//! - **AFL / AFLFast 64 KiB edge-coverage feedback** driven by real runtime VM PC/opcode edges
//!   (`spock_engine::check_vm_with_coverage`), IR/type/temporal structural edges, and oracle
//!   outcome edges — with hit-count bucketing, virgin-bits novelty detection, `top_rated` favored
//!   corpus selection, and exponential rarity power scheduling.
//! - **Full-language `.spock` archetypes** (contracts, atoms, maps, sets, seqs,
//!   bitvecs `u8..i64`, floats `f8/f16/f32/f64`, exact `Rational`, Unicode `Char`/`String`, LTL,
//!   weak/strong fairness, `terminal`, branching/bounded/past/probabilistic properties, HOFs,
//!   `enabled`, generics, traits, `#ghost`, COI, `view`, `constraints`, `assumptions`, `inductive`,
//!   and RFD0026 actors/mailboxes/faults) **plus a true type-directed random expression/action/struct generator**.
//! - **Multi-stage AFL mutator, crossover splice, metamorphic transforms, parser havoc, and DDMIN
//!   delta shrinking**.
//! - **11 differential & soundness oracles**:
//!   1. Cranelift JIT (`MachineCode`) vs bytecode VM (`Vm`, simultaneously collecting AFL edges)
//!   2. 1-worker vs N-worker parallel BFS
//!   3. `--exact` (no COI/POR) vs default COI + POR reductions
//!   4. `spock fmt` roundtrip & idempotence (`fmt(fmt(s)) == fmt(s)` + identical checking semantics)
//!   5. Counterexample trace round-trip (`spock_report::show::trace` -> `spock_types::trace` -> `Session::validate`)
//!   6. Metamorphic equivalence (`--metamorphic`: semantics-preserving transforms must agree)
//!   7. Optional GPU (`--gpu`, Metal / CUDA) vs exact CPU
//!   8. Optional bounded SMT (`--smt`, Z3 / cvc5) vs exact CPU
//!   9. Optional inductive proofs (`--prove`: `Proved` must never contradict a CPU violation)
//!  10. Optional reverse migration (`--migrate`: `.spock` -> TLA+ / Quint) & live TLC parity (`--tlc`)
//!  11. Optional `--lint` and `--lsp` (`spock_types::author`) panic checks.

pub mod checklist;
pub mod cov;
pub mod mutate;
pub mod synth;

use std::fs;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::time::{Duration, Instant};

use serde::Serialize;
use spock_engine::{Backend, Options, Outcome, Report};
use spock_gpu::{GpuCheckResult, GpuOptions};
use spock_ir::Program;
use spock_lint::LintOptions;
use spock_migrate::{ExportOptions, ExportTarget, export_spock_str};
use spock_smt::{ProveOptions, ProveOutcome, Solver, SymbolicOptions, SymbolicOutcome};

use crate::prove::SolverArg;

use self::checklist::{SemanticChecklist, SemanticReport};
use self::cov::{AflQueue, TraceBits};
use self::mutate::{delta_shrink, metamorphic_equivalent, mutate_spec, parser_havoc, splice_specs};
use self::synth::{NUM_ARCHETYPES, synthesize_spec};

#[derive(clap::Args)]
pub struct FuzzArgs {
    /// Optional `.spock` files or directories to seed the AFL coverage-guided corpus.
    /// When omitted (or combined with synthesis), `spock x fuzz` seeds all language archetypes
    /// and evolves the highest-energy coverage-increasing specs.
    #[arg(value_name = "PATH")]
    pub paths: Vec<PathBuf>,

    /// Starting PRNG seed for reproducible fuzzing runs (decimal or `0x`-prefixed hex).
    #[arg(long, default_value_t = 0x590C_F022, value_parser = parse_seed)]
    pub seed: u64,

    /// Maximum number of fuzz iterations (0 = unlimited until `--seconds`).
    #[arg(long, default_value_t = 200)]
    pub count: usize,

    /// Optional wall-clock time budget in seconds (0 = unlimited, bounded by `--count`).
    #[arg(long, default_value_t = 0)]
    pub seconds: u64,

    /// Maximum distinct states per model check to keep fuzzing fast.
    #[arg(long, default_value_t = 2_000)]
    pub max_distinct: u64,

    /// Worker count for the multi-worker differential oracle (compared against 1 worker).
    #[arg(long, default_value_t = 4)]
    pub workers: usize,

    /// Disable JIT vs VM cross-checking (note: VM also feeds AFL runtime edge coverage).
    #[arg(long)]
    pub no_vm: bool,

    /// Disable 1-worker vs N-worker cross-checking.
    #[arg(long)]
    pub no_workers: bool,

    /// Disable `--exact` vs COI+POR cross-checking.
    #[arg(long)]
    pub no_reduce: bool,

    /// Disable `spock fmt` roundtrip & idempotence checking.
    #[arg(long)]
    pub no_fmt: bool,

    /// Disable in-process counterexample trace replay round-trip checking.
    #[arg(long)]
    pub no_trace: bool,

    /// Also check semantics-preserving metamorphic rewrites for exact equivalence.
    #[arg(long)]
    pub metamorphic: bool,

    /// Also fuzz `spock_syntax::parse` + `format` + `lower` with raw token/byte AFL havoc.
    #[arg(long)]
    pub parser_havoc: bool,

    /// Also cross-check GPU-eligible models against CPU (Metal / CUDA).
    #[arg(long)]
    pub gpu: bool,

    /// Also cross-check bounded symbolic model checking (SMT) against explicit-state BFS.
    #[arg(long)]
    pub smt: bool,

    /// Also cross-check `spock prove` inductive proof soundness against explicit-state BFS.
    #[arg(long)]
    pub prove: bool,

    /// Also run `spock_lint` on every checked model to catch panics in lint analyses.
    #[arg(long)]
    pub lint: bool,

    /// Also run `spock_types::author` (the LSP hover/inlay-hints engine) on every spec and havoc input.
    #[arg(long)]
    pub lsp: bool,

    /// Also fuzz reverse `spock migrate` export (`.spock` -> TLA+ and Quint) for panics.
    #[arg(long)]
    pub migrate: bool,

    /// Also run real TLC on warning-free exported `.tla`/`.cfg` specs for live Spock-vs-TLC parity
    /// (implies `--migrate`; uses `~/.cache/spock/tlc-deps/tools/tla2tools.jar`).
    #[arg(long)]
    pub tlc: bool,

    /// Unrolling depth for `--smt` differential checking.
    #[arg(long, default_value_t = 6)]
    pub smt_depth: usize,

    /// SMT solver to use with `--smt` / `--prove`.
    #[arg(long, value_enum, default_value_t = SolverArg::Z3)]
    pub solver: SolverArg,

    /// Directory to write minimized `.spock` + `.json` reproducers whenever a bug is found.
    #[arg(long, value_name = "DIR")]
    pub out: Option<PathBuf>,

    /// Optional directory to persist every coverage-increasing spec discovered by AFL.
    #[arg(long, value_name = "DIR")]
    pub save_corpus: Option<PathBuf>,

    /// Stop immediately on the first differential bug found.
    #[arg(long)]
    pub fail_fast: bool,

    /// Skip automatic counterexample spec shrinking when saving reproducers.
    #[arg(long)]
    pub no_shrink: bool,

    /// Skip the initial unmodified sweep of user corpus files and jump straight to AFL evolution.
    #[arg(long)]
    pub no_sweep: bool,

    /// Print the detailed semantic coverage scoreboard, including every uncovered IR/language item.
    #[arg(long)]
    pub coverage: bool,

    /// Emit JSON lines (one per bug found, plus a final summary object).
    #[arg(long)]
    pub json: bool,

    /// Suppress per-iteration progress output.
    #[arg(long, short)]
    pub quiet: bool,
}

fn parse_seed(raw: &str) -> Result<u64, String> {
    let trimmed = raw.trim().replace('_', "");
    if let Some(hex) = trimmed.strip_prefix("0x").or_else(|| trimmed.strip_prefix("0X")) {
        u64::from_str_radix(hex, 16).map_err(|e| format!("invalid hex seed `{raw}`: {e}"))
    } else {
        trimmed.parse::<u64>().map_err(|e| format!("invalid seed `{raw}`: {e}"))
    }
}

#[derive(Debug, Clone, Serialize)]
struct FuzzFinding {
    iteration: usize,
    seed: u64,
    origin: String,
    model: String,
    oracle: String,
    reason: String,
    lhs: OutcomeSummary,
    rhs: OutcomeSummary,
    #[serde(skip_serializing_if = "Option::is_none")]
    repro_path: Option<String>,
    shrunk_lines: Option<(usize, usize)>,
}

#[derive(Debug, Clone, Serialize)]
struct OutcomeSummary {
    engine: String,
    kind: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    name: Option<String>,
    distinct: u64,
    depth: u32,
    trace_len: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    error: Option<String>,
}

#[derive(Debug, Default, Serialize)]
struct FuzzSummary {
    kind: &'static str,
    seed: u64,
    iterations: usize,
    models_checked: usize,
    compile_rejected: usize,
    vm_checks: usize,
    worker_checks: usize,
    reduce_checks: usize,
    fmt_checks: usize,
    trace_checks: usize,
    metamorphic_checks: usize,
    parser_havoc_checks: usize,
    gpu_checks: usize,
    gpu_ineligible: usize,
    smt_checks: usize,
    smt_skipped: usize,
    prove_checks: usize,
    prove_skipped: usize,
    lint_checks: usize,
    lsp_checks: usize,
    migrate_checks: usize,
    tlc_checks: usize,
    tlc_skipped: usize,
    afl_edges: usize,
    afl_buckets: usize,
    afl_density_pct: f64,
    afl_corpus: usize,
    afl_favored: usize,
    semantic_coverage: SemanticReport,
    findings: usize,
    elapsed_secs: f64,
}

#[derive(Debug)]
struct Disagreement {
    oracle: &'static str,
    reason: String,
    lhs: OutcomeSummary,
    rhs: OutcomeSummary,
}

/// SplitMix64 deterministic PRNG.
#[derive(Clone, Copy, Debug)]
pub struct Rng(u64);

impl Rng {
    pub fn new(seed: u64) -> Self {
        Self(seed.wrapping_add(0x9E37_79B9_7F4A_7C15))
    }

    pub fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    pub fn usize(&mut self, bound: usize) -> usize {
        if bound <= 1 { 0 } else { (self.next_u64() as usize) % bound }
    }

    pub fn range(&mut self, lo: i64, hi_inclusive: i64) -> i64 {
        let span = (hi_inclusive - lo + 1).max(1) as u64;
        lo + (self.next_u64() % span) as i64
    }

    pub fn chance(&mut self, pct: u64) -> bool {
        (self.next_u64() % 100) < pct
    }

    pub fn pick<'a, T>(&mut self, items: &'a [T]) -> &'a T {
        &items[self.usize(items.len())]
    }
}

pub fn run(args: FuzzArgs) -> ExitCode {
    let started = Instant::now();
    let deadline = if args.seconds > 0 { Some(Duration::from_secs(args.seconds)) } else { None };
    let max_iters = if args.count == 0 && deadline.is_some() { usize::MAX } else { args.count };

    let disk_corpus = match collect_corpus(&args.paths) {
        Ok(c) => c,
        Err(msg) => {
            eprintln!("spock x fuzz: {msg}");
            return ExitCode::from(crate::SPEC_ERROR);
        }
    };

    let mut summary = FuzzSummary { kind: "summary", seed: args.seed, ..Default::default() };
    let mut findings: Vec<FuzzFinding> = Vec::new();
    let mut rng = Rng::new(args.seed);
    let mut queue = AflQueue::default();
    let mut trace = TraceBits::default();
    let mut checklist = SemanticChecklist::default();

    let out_dir = args.out.clone().unwrap_or_else(|| PathBuf::from(".spock-fuzz"));

    // Phase 1: Seed the AFL corpus queue from user-provided files (if any).
    if !disk_corpus.is_empty() {
        for (path, source) in &disk_corpus {
            if let Some(limit) = deadline
                && started.elapsed() >= limit
            {
                break;
            }
            let origin = path.display().to_string();
            if args.no_sweep {
                // Keep seed in queue without checking unmodified first.
                trace.clear();
                trace.record_feature(99, origin.len() as u64);
                queue.ingest(origin, source.clone(), &mut trace, 0, true);
                continue;
            }
            summary.iterations += 1;
            log_input(&args, summary.iterations, &origin);
            trace.clear();
            let valid = fuzz_one_source(
                &origin,
                source,
                summary.iterations,
                args.seed,
                &args,
                &out_dir,
                &mut trace,
                &mut checklist,
                &mut summary,
                &mut findings,
            );
            if valid {
                let nov = queue.ingest(
                    origin.clone(),
                    source.clone(),
                    &mut trace,
                    summary.iterations,
                    true,
                );
                if nov.is_interesting()
                    && let Some(dir) = &args.save_corpus
                {
                    save_corpus_item(dir, queue.entries.len(), &origin, source);
                }
            }
            if !args.json
                && !args.quiet
                && (summary.iterations.is_multiple_of(25) || summary.iterations == 1)
            {
                eprintln!(
                    "spock x fuzz: sweep {}/{} ({} models, {} AFL edges [{:.2}%], {} corpus, {} findings, {:.1}s)",
                    summary.iterations,
                    disk_corpus.len(),
                    summary.models_checked,
                    queue.total_edges,
                    queue.bitmap_density_pct(),
                    queue.entries.len(),
                    summary.findings,
                    started.elapsed().as_secs_f64(),
                );
            }
            if args.fail_fast && !findings.is_empty() {
                break;
            }
        }
    }

    // Phase 2: AFL coverage-guided greybox fuzzing loop!
    // Alternates between:
    //   - Fresh full-language synthesis across all archetypes (ensuring 100% seed coverage
    //     early and continuous exploration when AFL coverage plateaus)
    //   - AFLFast energy-weighted mutation & crossover splice of favored corpus entries
    //   - Optional raw token/byte parser havoc (`--parser-havoc`)
    for iter in 0..max_iters {
        if args.fail_fast && !findings.is_empty() {
            break;
        }
        if let Some(limit) = deadline
            && started.elapsed() >= limit
        {
            break;
        }

        let iter_seed = rng.next_u64();
        let mut irng = Rng::new(iter_seed);

        // Optional raw parser/formatter/lowerer havoc stress pass (never pollutes semantic corpus).
        if args.parser_havoc && !queue.entries.is_empty() && irng.chance(30) {
            summary.parser_havoc_checks += 1;
            let base_idx = irng.usize(queue.entries.len());
            let havoc_src = parser_havoc(&queue.entries[base_idx].source, &mut irng);
            let havoc_origin = format!("havoc:seed-{iter_seed:016x}");
            log_input(&args, summary.iterations + 1, &havoc_origin);
            fuzz_parser_havoc(
                &havoc_origin,
                &havoc_src,
                summary.iterations + 1,
                iter_seed,
                &args,
                &out_dir,
                &mut summary,
                &mut findings,
            );
            if args.fail_fast && !findings.is_empty() {
                break;
            }
        }

        // Decide generation vs AFL-guided mutation/splice:
        // - If no disk corpus: first cover every archetype at least once (iters 0..NUM_ARCHETYPES),
        //   then 45% fresh synthesis (including random AST generator) + 55% AFLFast queue mutation/splice.
        // - If disk corpus: 80% AFLFast queue mutation/splice + 20% fresh full-language synthesis.
        let do_synth = if disk_corpus.is_empty() {
            iter < NUM_ARCHETYPES || queue.entries.is_empty() || irng.chance(45)
        } else {
            queue.entries.is_empty() || irng.chance(20)
        };

        let (origin, source) = if do_synth {
            let archetype = if iter < NUM_ARCHETYPES {
                iter
            } else if irng.chance(25) {
                // Boost the type-directed random program generator.
                NUM_ARCHETYPES - 1
            } else {
                irng.usize(NUM_ARCHETYPES)
            };
            (
                format!("synth:arch-{archetype}:seed-{iter_seed:016x}"),
                synthesize_spec(archetype, &mut irng),
            )
        } else {
            let idx = queue.pick_weighted(irng.next_u64()).expect("non-empty queue");
            let base_origin = queue.entries[idx].origin.clone();
            let base_src = queue.entries[idx].source.clone();
            if queue.entries.len() >= 2 && irng.chance(25) {
                let donor_idx = irng.usize(queue.entries.len());
                let spliced = splice_specs(&base_src, &queue.entries[donor_idx].source, &mut irng);
                (format!("splice:{base_origin}:seed-{iter_seed:016x}"), spliced)
            } else {
                let mutated = mutate_spec(&base_src, &mut irng);
                (format!("mutate:{base_origin}:seed-{iter_seed:016x}"), mutated)
            }
        };

        summary.iterations += 1;
        log_input(&args, summary.iterations, &origin);
        trace.clear();
        let valid = fuzz_one_source(
            &origin,
            &source,
            summary.iterations,
            iter_seed,
            &args,
            &out_dir,
            &mut trace,
            &mut checklist,
            &mut summary,
            &mut findings,
        );

        if valid {
            let nov =
                queue.ingest(origin.clone(), source.clone(), &mut trace, summary.iterations, false);
            if nov.is_interesting()
                && let Some(dir) = &args.save_corpus
            {
                save_corpus_item(dir, queue.entries.len(), &origin, &source);
            }
        }

        if !args.json
            && !args.quiet
            && (summary.iterations.is_multiple_of(25) || summary.iterations == 1)
        {
            eprintln!(
                "spock x fuzz: {} iters, {} models | AFL {} edges ({:.2}%), {} buckets, {} corpus ({} favored) | vm {} nw {} red {} fmt {} tr {} gpu {} smt {} prove {} mig {} tlc {} lsp {} | {} findings ({:.1}s)",
                summary.iterations,
                summary.models_checked,
                queue.total_edges,
                queue.bitmap_density_pct(),
                queue.total_buckets,
                queue.entries.len(),
                queue.favored_count(),
                summary.vm_checks,
                summary.worker_checks,
                summary.reduce_checks,
                summary.fmt_checks,
                summary.trace_checks,
                summary.gpu_checks,
                summary.smt_checks,
                summary.prove_checks,
                summary.migrate_checks,
                summary.tlc_checks,
                summary.lsp_checks,
                summary.findings,
                started.elapsed().as_secs_f64(),
            );
        }
    }

    summary.afl_edges = queue.total_edges;
    summary.afl_buckets = queue.total_buckets;
    summary.afl_density_pct = (queue.bitmap_density_pct() * 100.0).round() / 100.0;
    summary.afl_corpus = queue.entries.len();
    summary.afl_favored = queue.favored_count();
    summary.semantic_coverage = checklist.report();
    summary.elapsed_secs = started.elapsed().as_secs_f64();

    if args.json {
        println!("{}", serde_json::to_string(&summary).expect("serialize fuzz summary"));
    } else if !args.quiet || !findings.is_empty() {
        let term = crate::ui::Term::stdout();
        let sc = &summary.semantic_coverage;
        if findings.is_empty() {
            println!(
                "{} {} iterations, {} models checked | AFL {} edges ({:.2}%), {} buckets, {} corpus ({} favored) | vm {}, workers {}, reduce {}, fmt {}, trace {}, meta {}, gpu {}, smt {}, prove {}, lint {}, lsp {}, migrate {}, tlc {} in {:.2}s — 0 disagreements",
                term.green("spock x fuzz: ok"),
                summary.iterations,
                summary.models_checked,
                summary.afl_edges,
                summary.afl_density_pct,
                summary.afl_buckets,
                summary.afl_corpus,
                summary.afl_favored,
                summary.vm_checks,
                summary.worker_checks,
                summary.reduce_checks,
                summary.fmt_checks,
                summary.trace_checks,
                summary.metamorphic_checks,
                summary.gpu_checks,
                summary.smt_checks,
                summary.prove_checks,
                summary.lint_checks,
                summary.lsp_checks,
                summary.migrate_checks,
                summary.tlc_checks,
                summary.elapsed_secs,
            );
            println!(
                "  semantic coverage: {}/{} ({:.1}%) — types {}/{}, exprs {}/{}, ops {}/{}, steps {}/{}, patterns {}/{}, builtins {}/{}, temporal {}/{}, model {}/{}",
                sc.hit,
                sc.total,
                sc.pct,
                sc.types.hit,
                sc.types.total,
                sc.exprs.hit,
                sc.exprs.total,
                sc.ops.hit,
                sc.ops.total,
                sc.steps.hit,
                sc.steps.total,
                sc.patterns.hit,
                sc.patterns.total,
                sc.builtins.hit,
                sc.builtins.total,
                sc.temporal.hit,
                sc.temporal.total,
                sc.model.hit,
                sc.model.total,
            );
            if args.coverage {
                print_missing_coverage(sc);
            }
        } else {
            println!(
                "{} {} finding(s) across {} iterations ({} models checked, {} AFL edges) in {:.2}s",
                term.red("spock x fuzz: FAILED"),
                findings.len(),
                summary.iterations,
                summary.models_checked,
                summary.afl_edges,
                summary.elapsed_secs,
            );
            for f in &findings {
                println!(
                    "  [{}] {} ({}) :: {} — {}{}",
                    f.oracle,
                    f.origin,
                    f.model,
                    f.reason,
                    f.repro_path.as_deref().unwrap_or("(not written)"),
                    f.shrunk_lines
                        .map(|(a, b)| format!(" (shrunk {a} -> {b} lines)"))
                        .unwrap_or_default(),
                );
            }
        }
    }

    if findings.is_empty() { ExitCode::SUCCESS } else { ExitCode::FAILURE }
}

/// Says which input is about to run, so that a run that stalls or dies has named it.
fn log_input(args: &FuzzArgs, iteration: usize, origin: &str) {
    if !args.json && !args.quiet {
        eprintln!("spock x fuzz: input {iteration}: {origin}");
    }
}

fn print_missing_coverage(sc: &SemanticReport) {
    let cats = [
        ("types", &sc.types),
        ("exprs", &sc.exprs),
        ("ops", &sc.ops),
        ("steps", &sc.steps),
        ("patterns", &sc.patterns),
        ("builtins", &sc.builtins),
        ("temporal", &sc.temporal),
        ("model", &sc.model),
    ];
    for (name, cat) in cats {
        if !cat.missing.is_empty() {
            println!("  uncovered {name} ({}): {}", cat.missing.len(), cat.missing.join(", "));
        }
    }
}

fn save_corpus_item(dir: &Path, id: usize, origin: &str, source: &str) {
    if fs::create_dir_all(dir).is_ok() {
        let path = dir.join(format!("id_{id:05}.spock"));
        let _ = fs::write(path, format!("// origin: {origin}\n{source}"));
    }
}

/// Fuzzes `spock_syntax::parse`, `spock_syntax::format`, and `spock_types::lower` with corrupted
/// token/byte havoc: errors are expected, panics or formatter-breaks-parsing are bugs!
#[allow(clippy::too_many_arguments)]
fn fuzz_parser_havoc(
    origin: &str,
    source: &str,
    iteration: usize,
    iter_seed: u64,
    args: &FuzzArgs,
    out_dir: &Path,
    summary: &mut FuzzSummary,
    findings: &mut Vec<FuzzFinding>,
) {
    let parsed = match catch_unwind(AssertUnwindSafe(|| spock_syntax::parse(source))) {
        Ok(Ok(file)) => file,
        Ok(Err(_)) => return,
        Err(payload) => {
            let msg = panic_message(&payload);
            record_finding(
                origin,
                source,
                "<parse>",
                iteration,
                iter_seed,
                Disagreement {
                    oracle: "parse_panic",
                    reason: format!("panic in spock_syntax::parse: {msg}"),
                    lhs: OutcomeSummary::panic("spock_syntax::parse", msg),
                    rhs: OutcomeSummary::expected_ok(),
                },
                args,
                out_dir,
                summary,
                findings,
            );
            return;
        }
    };

    if let Err(payload) = catch_unwind(AssertUnwindSafe(|| spock_syntax::format(source))) {
        let msg = panic_message(&payload);
        record_finding(
            origin,
            source,
            "<fmt>",
            iteration,
            iter_seed,
            Disagreement {
                oracle: "fmt_panic",
                reason: format!("panic in spock_syntax::format: {msg}"),
                lhs: OutcomeSummary::panic("spock_syntax::format", msg),
                rhs: OutcomeSummary::expected_ok(),
            },
            args,
            out_dir,
            summary,
            findings,
        );
        return;
    }

    if let Err(payload) =
        catch_unwind(AssertUnwindSafe(|| spock_types::lower(&parsed, "<havoc>.spock", None)))
    {
        let msg = panic_message(&payload);
        record_finding(
            origin,
            source,
            "<lower>",
            iteration,
            iter_seed,
            Disagreement {
                oracle: "lower_panic",
                reason: format!("panic in spock_types::lower under havoc: {msg}"),
                lhs: OutcomeSummary::panic("spock_types::lower", msg),
                rhs: OutcomeSummary::expected_ok(),
            },
            args,
            out_dir,
            summary,
            findings,
        );
        return;
    }

    if args.lsp {
        summary.lsp_checks += 1;
        if let Err(payload) = catch_unwind(AssertUnwindSafe(|| {
            let root = spock_syntax::SourceRoot::new(".");
            let entry = spock_types::Entry {
                path: "<havoc>.spock",
                source,
                root: &root,
                files: &spock_types::Disk,
            };
            spock_types::author(&parsed, entry)
        })) {
            let msg = panic_message(&payload);
            record_finding(
                origin,
                source,
                "<lsp>",
                iteration,
                iter_seed,
                Disagreement {
                    oracle: "lsp_panic",
                    reason: format!("panic in spock_types::author under havoc: {msg}"),
                    lhs: OutcomeSummary::panic("spock_types::author", msg),
                    rhs: OutcomeSummary::expected_ok(),
                },
                args,
                out_dir,
                summary,
                findings,
            );
        }
    }
}

/// Returns `true` if at least one model parsed and lowered cleanly (eligible for the AFL queue).
#[allow(clippy::too_many_arguments)]
fn fuzz_one_source(
    origin: &str,
    source: &str,
    iteration: usize,
    iter_seed: u64,
    args: &FuzzArgs,
    out_dir: &Path,
    trace: &mut TraceBits,
    checklist: &mut SemanticChecklist,
    summary: &mut FuzzSummary,
    findings: &mut Vec<FuzzFinding>,
) -> bool {
    let parsed = match catch_unwind(AssertUnwindSafe(|| spock_syntax::parse(source))) {
        Ok(Ok(file)) => file,
        Ok(Err(_)) => {
            summary.compile_rejected += 1;
            return false;
        }
        Err(payload) => {
            let msg = panic_message(&payload);
            record_finding(
                origin,
                source,
                "<parse>",
                iteration,
                iter_seed,
                Disagreement {
                    oracle: "parse_panic",
                    reason: format!("panic during parsing: {msg}"),
                    lhs: OutcomeSummary::panic("spock_syntax::parse", msg),
                    rhs: OutcomeSummary::expected_ok(),
                },
                args,
                out_dir,
                summary,
                findings,
            );
            return false;
        }
    };

    let model_names: Vec<String> = parsed
        .items
        .iter()
        .filter_map(|item| match item {
            spock_syntax::ast::Item::Model(m) => Some(m.name.text.clone()),
            _ => None,
        })
        .collect();
    if model_names.is_empty() {
        summary.compile_rejected += 1;
        return false;
    }

    let is_synthetic_or_mutated = origin.starts_with("synth:")
        || origin.starts_with("mutate:")
        || origin.starts_with("splice:");
    let path_for_lower = if is_synthetic_or_mutated { "<fuzz>.spock" } else { origin };

    // Oracle: `spock fmt` roundtrip & idempotence on the source file.
    let mut formatted_source: Option<String> = None;
    if !args.no_fmt {
        summary.fmt_checks += 1;
        match catch_unwind(AssertUnwindSafe(|| spock_syntax::format(source))) {
            Ok(Ok(fmt1)) => match catch_unwind(AssertUnwindSafe(|| spock_syntax::format(&fmt1))) {
                Ok(Ok(fmt2)) => {
                    if fmt1 != fmt2 {
                        record_finding(
                            origin,
                            source,
                            "<fmt>",
                            iteration,
                            iter_seed,
                            Disagreement {
                                oracle: "fmt_idempotence",
                                reason: "spock fmt is not idempotent: fmt(fmt(src)) != fmt(src)"
                                    .to_owned(),
                                lhs: OutcomeSummary::panic("fmt1", format!("{} bytes", fmt1.len())),
                                rhs: OutcomeSummary::panic("fmt2", format!("{} bytes", fmt2.len())),
                            },
                            args,
                            out_dir,
                            summary,
                            findings,
                        );
                        if args.fail_fast {
                            return false;
                        }
                    } else {
                        formatted_source = Some(fmt1);
                    }
                }
                Ok(Err(e)) => {
                    record_finding(
                        origin,
                        source,
                        "<fmt>",
                        iteration,
                        iter_seed,
                        Disagreement {
                            oracle: "fmt_roundtrip",
                            reason: format!("formatted output failed to re-parse: {}", e.message),
                            lhs: OutcomeSummary::panic("fmt", e.message),
                            rhs: OutcomeSummary::expected_ok(),
                        },
                        args,
                        out_dir,
                        summary,
                        findings,
                    );
                    if args.fail_fast {
                        return false;
                    }
                }
                Err(payload) => {
                    let msg = panic_message(&payload);
                    record_finding(
                        origin,
                        source,
                        "<fmt>",
                        iteration,
                        iter_seed,
                        Disagreement {
                            oracle: "fmt_panic",
                            reason: format!("panic formatting already-formatted spec: {msg}"),
                            lhs: OutcomeSummary::panic("spock_syntax::format", msg),
                            rhs: OutcomeSummary::expected_ok(),
                        },
                        args,
                        out_dir,
                        summary,
                        findings,
                    );
                    if args.fail_fast {
                        return false;
                    }
                }
            },
            Ok(Err(e)) => {
                record_finding(
                    origin,
                    source,
                    "<fmt>",
                    iteration,
                    iter_seed,
                    Disagreement {
                        oracle: "fmt_error",
                        reason: format!("parsed spec failed spock_syntax::format: {}", e.message),
                        lhs: OutcomeSummary::panic("fmt", e.message),
                        rhs: OutcomeSummary::expected_ok(),
                    },
                    args,
                    out_dir,
                    summary,
                    findings,
                );
                if args.fail_fast {
                    return false;
                }
            }
            Err(payload) => {
                let msg = panic_message(&payload);
                record_finding(
                    origin,
                    source,
                    "<fmt>",
                    iteration,
                    iter_seed,
                    Disagreement {
                        oracle: "fmt_panic",
                        reason: format!("panic in spock_syntax::format: {msg}"),
                        lhs: OutcomeSummary::panic("spock_syntax::format", msg),
                        rhs: OutcomeSummary::expected_ok(),
                    },
                    args,
                    out_dir,
                    summary,
                    findings,
                );
                if args.fail_fast {
                    return false;
                }
            }
        }
    }

    let mut any_lowered = false;
    for model_name in model_names {
        let lowered = catch_unwind(AssertUnwindSafe(|| {
            spock_types::lower(&parsed, path_for_lower, Some(&model_name))
        }));
        let program = match lowered {
            Ok(Ok(prog)) => prog,
            Ok(Err(_)) => {
                summary.compile_rejected += 1;
                continue;
            }
            Err(panic_payload) => {
                let msg = panic_message(&panic_payload);
                record_finding(
                    origin,
                    source,
                    &model_name,
                    iteration,
                    iter_seed,
                    Disagreement {
                        oracle: "lower_panic",
                        reason: format!("panic during lowering: {msg}"),
                        lhs: OutcomeSummary::panic("spock_types::lower", msg),
                        rhs: OutcomeSummary::expected_ok(),
                    },
                    args,
                    out_dir,
                    summary,
                    findings,
                );
                if args.fail_fast {
                    return false;
                }
                continue;
            }
        };

        any_lowered = true;
        trace.record_program(&program);
        checklist.record_program(&program);
        summary.models_checked += 1;

        if let Some(bug) = check_program_differentially(
            &program,
            source,
            path_for_lower,
            &model_name,
            formatted_source.as_deref(),
            iter_seed,
            args,
            trace,
            summary,
        ) {
            record_finding(
                origin,
                source,
                &model_name,
                iteration,
                iter_seed,
                bug,
                args,
                out_dir,
                summary,
                findings,
            );
            if args.fail_fast {
                return any_lowered;
            }
        }
    }
    any_lowered
}

#[allow(clippy::too_many_arguments)]
fn record_finding(
    origin: &str,
    source: &str,
    model_name: &str,
    iteration: usize,
    iter_seed: u64,
    bug: Disagreement,
    args: &FuzzArgs,
    out_dir: &Path,
    summary: &mut FuzzSummary,
    findings: &mut Vec<FuzzFinding>,
) {
    let orig_lines = source.lines().count();
    let shrinkable = !args.no_shrink
        && (origin.starts_with("synth:")
            || origin.starts_with("mutate:")
            || origin.starts_with("splice:"))
        && !matches!(
            bug.oracle,
            "parse_panic" | "lower_panic" | "fmt_panic" | "fmt_error" | "fmt_roundtrip"
        );
    let (final_src, shrunk_lines) = if shrinkable {
        let shrunk = shrink_spec(source, model_name, bug.oracle, iter_seed, args);
        let new_lines = shrunk.lines().count();
        (shrunk, Some((orig_lines, new_lines)))
    } else {
        (source.to_owned(), None)
    };

    let repro_path = write_repro(out_dir, iter_seed, model_name, &bug, &final_src);

    let finding = FuzzFinding {
        iteration,
        seed: iter_seed,
        origin: origin.to_owned(),
        model: model_name.to_owned(),
        oracle: bug.oracle.to_owned(),
        reason: bug.reason,
        lhs: bug.lhs,
        rhs: bug.rhs,
        repro_path,
        shrunk_lines,
    };

    if args.json {
        println!("{}", serde_json::to_string(&finding).expect("serialize finding"));
    } else if !args.quiet {
        eprintln!(
            "BUG [{}] {} ({}) — {} -> {}",
            finding.oracle,
            finding.origin,
            finding.model,
            finding.reason,
            finding.repro_path.as_deref().unwrap_or("(repro write failed)"),
        );
    }

    summary.findings += 1;
    findings.push(finding);
}

fn write_repro(
    out_dir: &Path,
    seed: u64,
    model: &str,
    bug: &Disagreement,
    source: &str,
) -> Option<String> {
    if fs::create_dir_all(out_dir).is_err() {
        return None;
    }
    let stem = format!("repro-{}-{seed:016x}-{}", bug.oracle, sanitize_filename(model));
    let spock_path = out_dir.join(format!("{stem}.spock"));
    let json_path = out_dir.join(format!("{stem}.json"));
    let header = format!(
        "// spock x fuzz reproducer\n// oracle: {}\n// seed: 0x{seed:016x}\n// model: {model}\n// reason: {}\n\n",
        bug.oracle, bug.reason
    );
    fs::write(&spock_path, format!("{header}{source}")).ok()?;
    let meta = serde_json::json!({
        "oracle": bug.oracle,
        "seed": format!("0x{seed:016x}"),
        "model": model,
        "reason": bug.reason,
        "lhs": bug.lhs,
        "rhs": bug.rhs,
    });
    let _ = fs::write(&json_path, serde_json::to_string_pretty(&meta).unwrap_or_default());
    Some(spock_path.display().to_string())
}

fn sanitize_filename(s: &str) -> String {
    s.chars().map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' }).collect()
}

#[allow(clippy::too_many_arguments)]
fn check_program_differentially(
    program: &Program,
    source: &str,
    path_for_lower: &str,
    model_name: &str,
    formatted_source: Option<&str>,
    iter_seed: u64,
    args: &FuzzArgs,
    trace: &mut TraceBits,
    summary: &mut FuzzSummary,
) -> Option<Disagreement> {
    // Baseline: Cranelift JIT, 1 worker, exact (no COI/POR).
    let exact_1w = Options {
        workers: 1,
        progress: false,
        max_distinct: Some(args.max_distinct),
        max_generated: None,
        max_duration: None,
        max_memory_bytes: None,
        coi: false,
        por: false,
        auto_symmetry: false,
    };
    let jit_1w = match run_engine_safe(program, &exact_1w, Backend::MachineCode, "jit-1w-exact") {
        Ok(r) => r,
        Err(bug) => return Some(*bug),
    };
    record_report_coverage(trace, 20, &jit_1w);

    if jit_1w.outcome.is_engine_failure() {
        return Some(Disagreement {
            oracle: "engine_failure",
            reason: format!("JIT engine failure: {:?}", jit_1w.outcome),
            lhs: summarize("jit-1w-exact", &jit_1w),
            rhs: OutcomeSummary::expected_ok(),
        });
    }

    // 1. JIT vs VM (exact, 1 worker) — VM simultaneously populates the AFL 64 KiB edge bitmap!
    if !args.no_vm {
        summary.vm_checks += 1;
        let vm_1w = match run_vm_with_afl_cov(program, &exact_1w, &mut trace.bits) {
            Ok(r) => r,
            Err(bug) => return Some(*bug),
        };
        if vm_1w.outcome.is_engine_failure() {
            return Some(Disagreement {
                oracle: "engine_failure",
                reason: format!("VM engine failure: {:?}", vm_1w.outcome),
                lhs: summarize("jit-1w-exact", &jit_1w),
                rhs: summarize("vm-1w-exact", &vm_1w),
            });
        }
        if let Some(reason) = compare_strict(&jit_1w, &vm_1w, true) {
            return Some(Disagreement {
                oracle: "jit_vs_vm",
                reason,
                lhs: summarize("jit-1w-exact", &jit_1w),
                rhs: summarize("vm-1w-exact", &vm_1w),
            });
        }
    }

    // 2. 1-worker vs N-worker (exact, JIT)
    if !args.no_workers && args.workers > 1 {
        summary.worker_checks += 1;
        let exact_nw = Options { workers: args.workers, ..exact_1w };
        let jit_nw = match run_engine_safe(program, &exact_nw, Backend::MachineCode, "jit-nw-exact")
        {
            Ok(r) => r,
            Err(bug) => return Some(*bug),
        };
        if jit_nw.outcome.is_engine_failure() {
            return Some(Disagreement {
                oracle: "engine_failure",
                reason: format!("multi-worker engine failure: {:?}", jit_nw.outcome),
                lhs: summarize("jit-1w-exact", &jit_1w),
                rhs: summarize("jit-nw-exact", &jit_nw),
            });
        }
        if let Some(reason) = compare_strict(&jit_1w, &jit_nw, false) {
            return Some(Disagreement {
                oracle: "workers",
                reason,
                lhs: summarize("jit-1w-exact", &jit_1w),
                rhs: summarize("jit-nw-exact", &jit_nw),
            });
        }
    }

    // 3. Exact vs COI+POR reductions (JIT, 1w)
    if !args.no_reduce {
        summary.reduce_checks += 1;
        let reduced_opts = Options { coi: true, por: true, ..exact_1w };
        let reduced =
            match run_engine_safe(program, &reduced_opts, Backend::MachineCode, "jit-1w-reduced") {
                Ok(r) => r,
                Err(bug) => return Some(*bug),
            };
        // Feed COI/POR effectiveness into AFL coverage so fuzzer seeks reduction-triggering specs!
        if reduced.distinct < jit_1w.distinct {
            trace.record_feature(21, 1);
        }
        if reduced.outcome.is_engine_failure() {
            return Some(Disagreement {
                oracle: "engine_failure",
                reason: format!("reduced engine failure: {:?}", reduced.outcome),
                lhs: summarize("jit-1w-exact", &jit_1w),
                rhs: summarize("jit-1w-reduced", &reduced),
            });
        }
        if let Some(reason) = compare_exact_vs_reduced(&jit_1w, &reduced) {
            return Some(Disagreement {
                oracle: "exact_vs_reduce",
                reason,
                lhs: summarize("jit-1w-exact", &jit_1w),
                rhs: summarize("jit-1w-reduced", &reduced),
            });
        }
    }

    // 4. Formatted source semantic preservation (only when formatter actually changed whitespace/AST).
    if let Some(fmt_src) = formatted_source
        && fmt_src != source
        && let Ok(fmt_file) = spock_syntax::parse(fmt_src)
    {
        match spock_types::lower(&fmt_file, path_for_lower, Some(model_name)) {
            Ok(fmt_prog) => {
                if let Ok(fmt_rep) =
                    run_engine_safe(&fmt_prog, &exact_1w, Backend::MachineCode, "fmt-jit")
                    && let Some(reason) = compare_strict(&jit_1w, &fmt_rep, true)
                {
                    return Some(Disagreement {
                        oracle: "fmt_semantics",
                        reason: format!("formatted spec changed checking semantics: {reason}"),
                        lhs: summarize("orig", &jit_1w),
                        rhs: summarize("formatted", &fmt_rep),
                    });
                }
            }
            Err(errs) => {
                let msg = errs.into_iter().map(|d| d.message).collect::<Vec<_>>().join("; ");
                return Some(Disagreement {
                    oracle: "fmt_semantics",
                    reason: format!("formatted spec failed to lower: {msg}"),
                    lhs: summarize("orig", &jit_1w),
                    rhs: OutcomeSummary::panic("fmt-lower", msg),
                });
            }
        }
    }

    // 5. Optional metamorphic equivalence (semantics-preserving rewrites must produce identical result).
    if args.metamorphic {
        let mut mrng = Rng::new(iter_seed ^ 0xA5A5_5A5A);
        if let Some(meta_src) = metamorphic_equivalent(source, &mut mrng)
            && let Ok(meta_file) = spock_syntax::parse(&meta_src)
            && let Ok(meta_prog) = spock_types::lower(&meta_file, path_for_lower, Some(model_name))
        {
            summary.metamorphic_checks += 1;
            if let Ok(meta_rep) =
                run_engine_safe(&meta_prog, &exact_1w, Backend::MachineCode, "metamorphic")
                && let Some(reason) = compare_strict(&jit_1w, &meta_rep, false)
            {
                return Some(Disagreement {
                    oracle: "metamorphic",
                    reason: format!("semantics-preserving rewrite diverged: {reason}"),
                    lhs: summarize("orig", &jit_1w),
                    rhs: summarize("metamorphic", &meta_rep),
                });
            }
        }
    }

    // 6. Optional GPU vs exact CPU
    if args.gpu {
        let gpu_res = catch_unwind(AssertUnwindSafe(|| {
            spock_gpu::check_with_options(
                program,
                &exact_1w,
                GpuOptions::default(),
                spock_gpu::Backend::Auto,
            )
        }));
        match gpu_res {
            Ok(Ok(GpuCheckResult::Ineligible(_))) => {
                summary.gpu_ineligible += 1;
            }
            Ok(Ok(GpuCheckResult::Checked { report: gpu_report, .. })) => {
                summary.gpu_checks += 1;
                trace.record_feature(22, 1 + (gpu_report.distinct.min(16)));
                if let Some(reason) = compare_strict(&jit_1w, &gpu_report, false) {
                    return Some(Disagreement {
                        oracle: "cpu_vs_gpu",
                        reason,
                        lhs: summarize("cpu-exact", &jit_1w),
                        rhs: summarize("gpu", &gpu_report),
                    });
                }
            }
            Ok(Err(err)) => {
                if err.contains("no native GPU") || err.contains("Metal") || err.contains("CUDA") {
                    summary.gpu_ineligible += 1;
                } else {
                    return Some(Disagreement {
                        oracle: "gpu_error",
                        reason: format!("GPU error: {err}"),
                        lhs: summarize("cpu-exact", &jit_1w),
                        rhs: OutcomeSummary::panic("gpu", err),
                    });
                }
            }
            Err(payload) => {
                let msg = panic_message(&payload);
                return Some(Disagreement {
                    oracle: "gpu_panic",
                    reason: format!("GPU panic: {msg}"),
                    lhs: summarize("cpu-exact", &jit_1w),
                    rhs: OutcomeSummary::panic("gpu", msg),
                });
            }
        }
    }

    // 7. Optional bounded SMT vs exact CPU
    if args.smt {
        if !program.model.properties.is_empty()
            || !program.model.constraints.is_empty()
            || !program.model.step_constraints.is_empty()
            || !program.model.symmetry.is_empty()
            || program.model.view.is_some()
        {
            summary.smt_skipped += 1;
        } else {
            let smt_opts = SymbolicOptions {
                solver: match args.solver {
                    SolverArg::Native => Solver::Native,
                    SolverArg::Z3 => Solver::Z3,
                    SolverArg::Cvc5 => Solver::Cvc5,
                },
                depth: args.smt_depth,
                timeout: Duration::from_secs(10),
                dump_smt: false,
            };
            let smt_res =
                catch_unwind(AssertUnwindSafe(|| spock_smt::check_symbolic(program, &smt_opts)));
            match smt_res {
                // The shortest-counterexample comparison requires a complete
                // witness. A decoded prefix can end before the failing state.
                Ok(report) if report.trace_decode_error.is_some() => {
                    summary.smt_skipped += 1;
                }
                Ok(smt_report) => match &smt_report.outcome {
                    SymbolicOutcome::Unknown { .. } | SymbolicOutcome::Error { .. } => {
                        summary.smt_skipped += 1;
                    }
                    _ => {
                        summary.smt_checks += 1;
                        trace.record_feature(23, 1);
                        if let Some(bug) =
                            compare_cpu_vs_smt(&jit_1w, &smt_report.outcome, args.smt_depth)
                        {
                            return Some(bug);
                        }
                    }
                },
                Err(payload) => {
                    let msg = panic_message(&payload);
                    return Some(Disagreement {
                        oracle: "smt_panic",
                        reason: format!("SMT panic: {msg}"),
                        lhs: summarize("cpu-exact", &jit_1w),
                        rhs: OutcomeSummary::panic("smt", msg),
                    });
                }
            }
        }
    }

    // 8. Optional inductive proof soundness oracle (`--prove`):
    //    If `spock prove` returns `ProveOutcome::Proved`, exact BFS MUST NEVER report an
    //    invariant, contract or step-property violation!
    if args.prove {
        if !program.model.properties.is_empty()
            || !program.model.constraints.is_empty()
            || !program.model.step_constraints.is_empty()
            || (program.model.invariants.is_empty()
                && program.model.step_properties.is_empty()
                && !program.has_contracts())
        {
            summary.prove_skipped += 1;
        } else {
            let prove_opts = ProveOptions {
                solver: match args.solver {
                    SolverArg::Native => Solver::Native,
                    SolverArg::Z3 => Solver::Z3,
                    SolverArg::Cvc5 => Solver::Cvc5,
                },
                timeout: Duration::from_secs(8),
                workers: 1,
                check_vacuity: true,
                dump_smt: false,
                no_cache: true,
                cache_dir: None,
                ..ProveOptions::default()
            };
            match catch_unwind(AssertUnwindSafe(|| spock_smt::prove(program, &prove_opts))) {
                Ok(rep) => match rep.outcome {
                    ProveOutcome::Proved => {
                        summary.prove_checks += 1;
                        trace.record_feature(24, 1);
                        if matches!(
                            jit_1w.outcome,
                            Outcome::InvariantViolated { .. }
                                | Outcome::PropertyViolated { .. }
                                | Outcome::ContractViolated { .. }
                        ) {
                            return Some(Disagreement {
                                oracle: "prove_unsound",
                                reason: "CRITICAL: spock prove returned Proved, but exact BFS found a safety counterexample!".to_owned(),
                                lhs: summarize("cpu-exact", &jit_1w),
                                rhs: OutcomeSummary {
                                    engine: "prove".to_owned(),
                                    kind: "proved".to_owned(),
                                    name: None,
                                    distinct: 0,
                                    depth: 0,
                                    trace_len: 0,
                                    error: None,
                                },
                            });
                        }
                    }
                    ProveOutcome::Failed { .. } => {
                        summary.prove_checks += 1;
                        trace.record_feature(24, 2);
                    }
                    ProveOutcome::Unknown { .. }
                    | ProveOutcome::Aborted { .. }
                    | ProveOutcome::Error { .. } => {
                        summary.prove_skipped += 1;
                    }
                },
                Err(payload) => {
                    let msg = panic_message(&payload);
                    return Some(Disagreement {
                        oracle: "prove_panic",
                        reason: format!("spock_smt::prove panicked: {msg}"),
                        lhs: summarize("cpu-exact", &jit_1w),
                        rhs: OutcomeSummary::panic("prove", msg),
                    });
                }
            }
        }
    }

    // 9. Optional `spock_lint` panic check (`--lint`).
    if args.lint {
        summary.lint_checks += 1;
        let lopts = LintOptions {
            max_distinct: args.max_distinct.min(500),
            measure: None,
            no_search: true,
            root: None,
        };
        if let Err(payload) = catch_unwind(AssertUnwindSafe(|| {
            spock_lint::lint(path_for_lower, source, program, &lopts)
        })) {
            let msg = panic_message(&payload);
            return Some(Disagreement {
                oracle: "lint_panic",
                reason: format!("spock_lint::lint panicked: {msg}"),
                lhs: summarize("cpu-exact", &jit_1w),
                rhs: OutcomeSummary::panic("lint", msg),
            });
        }
    }

    // 10. Counterexample trace round-trip validation (on by default; disable with `--no-trace`).
    //     Any counterexample trace printed by Spock (without symmetry/view quotienting) MUST parse
    //     back cleanly and validate via `spock_engine::trace::Session`, reproducing the exact same
    //     invariant/step-property failure without diverging or erroring!
    if !args.no_trace
        && !jit_1w.outcome.trace().is_empty()
        && program.model.symmetry.is_empty()
        && program.model.view.is_none()
        && program.model.constraints.is_empty()
        && program.model.step_constraints.is_empty()
        && !matches!(program.probability_model(), Ok(true))
    {
        summary.trace_checks += 1;
        let trace_res = catch_unwind(AssertUnwindSafe(|| {
            let printed = spock_report::show::trace(program, jit_1w.outcome.trace());
            let parsed_trace =
                spock_types::trace(program, "<fuzz-trace>", &printed).map_err(|diags| {
                    let msg = diags.into_iter().map(|d| d.message).collect::<Vec<_>>().join("; ");
                    format!("printed counterexample failed to parse back: {msg}")
                })?;
            let topts = spock_engine::trace::Options::default();
            let mut session = spock_engine::trace::Session::open(program, &topts)
                .map_err(|o| format!("failed to open trace session: {o:?}"))?;
            Ok::<_, String>(session.validate(&parsed_trace))
        }));
        match trace_res {
            Ok(Ok(trep)) => {
                trace.record_feature(25, 1);
                if let Some(reason) = compare_trace_roundtrip(&jit_1w, &trep) {
                    return Some(Disagreement {
                        oracle: "trace_roundtrip",
                        reason,
                        lhs: summarize("cpu-exact", &jit_1w),
                        rhs: OutcomeSummary::panic("trace", format!("{:?}", trep.outcome)),
                    });
                }
            }
            Ok(Err(msg)) => {
                // Trace validation intentionally declines branching/probabilistic/past temporal models.
                if msg.contains("does not check branching")
                    || msg.contains("does not check probabilistic")
                    || msg.contains("does not check")
                    || msg.contains("does not support")
                {
                    // Expected unsupported trace-session kind; skip.
                } else {
                    return Some(Disagreement {
                        oracle: "trace_roundtrip",
                        reason: msg.clone(),
                        lhs: summarize("cpu-exact", &jit_1w),
                        rhs: OutcomeSummary::panic("trace", msg),
                    });
                }
            }
            Err(payload) => {
                let msg = panic_message(&payload);
                return Some(Disagreement {
                    oracle: "trace_panic",
                    reason: format!("trace round-trip panicked: {msg}"),
                    lhs: summarize("cpu-exact", &jit_1w),
                    rhs: OutcomeSummary::panic("trace", msg),
                });
            }
        }
    }

    // 11. Optional LSP authoring + hover/definition/inlay/lint check (`--lsp`).
    if args.lsp {
        summary.lsp_checks += 1;
        if let Err(payload) = catch_unwind(AssertUnwindSafe(|| {
            spock_lsp::smoke_check(path_for_lower, source);
        })) {
            let msg = panic_message(&payload);
            return Some(Disagreement {
                oracle: "lsp_panic",
                reason: format!("spock_lsp::smoke_check panicked: {msg}"),
                lhs: summarize("cpu-exact", &jit_1w),
                rhs: OutcomeSummary::panic("spock_lsp", msg),
            });
        }
    }

    // 12. Optional reverse migration + round-trip re-import (`--migrate`) & live TLC parity (`--tlc`).
    if args.migrate || args.tlc {
        summary.migrate_checks += 1;
        let opts = ExportOptions {
            model: Some(model_name.to_owned()),
            module_name: Some("FuzzSpec".to_owned()),
        };
        let tla_res =
            catch_unwind(AssertUnwindSafe(|| export_spock_str(source, ExportTarget::Tla, &opts)));
        let qnt_res =
            catch_unwind(AssertUnwindSafe(|| export_spock_str(source, ExportTarget::Quint, &opts)));
        match &qnt_res {
            Err(payload) => {
                let msg = panic_message(payload);
                return Some(Disagreement {
                    oracle: "migrate_quint_panic",
                    reason: format!("export_spock_str(Quint) panicked: {msg}"),
                    lhs: summarize("cpu-exact", &jit_1w),
                    rhs: OutcomeSummary::panic("migrate-quint", msg),
                });
            }
            Ok(Ok(exp)) if args.migrate => {
                // Round-trip re-import: exported Quint must never panic `migrate_quint_str`.
                if let Err(payload) = catch_unwind(AssertUnwindSafe(|| {
                    spock_migrate::migrate_quint_str(
                        &exp.code,
                        &spock_migrate::MigrateOptions::default(),
                    )
                })) {
                    let msg = panic_message(&payload);
                    return Some(Disagreement {
                        oracle: "migrate_quint_reimport_panic",
                        reason: format!("migrate_quint_str panicked on exported Quint: {msg}"),
                        lhs: summarize("cpu-exact", &jit_1w),
                        rhs: OutcomeSummary::panic("migrate-quint-reimport", msg),
                    });
                }
            }
            Ok(_) => {}
        }
        match tla_res {
            Err(payload) => {
                let msg = panic_message(&payload);
                return Some(Disagreement {
                    oracle: "migrate_tla_panic",
                    reason: format!("export_spock_str(Tla) panicked: {msg}"),
                    lhs: summarize("cpu-exact", &jit_1w),
                    rhs: OutcomeSummary::panic("migrate-tla", msg),
                });
            }
            Ok(Ok(exp)) => {
                if args.migrate {
                    // Round-trip re-import: exported TLA+ + .cfg must never panic `migrate_str`.
                    if let Err(payload) = catch_unwind(AssertUnwindSafe(|| {
                        spock_migrate::migrate_str(
                            &exp.code,
                            exp.cfg.as_deref(),
                            &spock_migrate::MigrateOptions::default(),
                        )
                    })) {
                        let msg = panic_message(&payload);
                        return Some(Disagreement {
                            oracle: "migrate_tla_reimport_panic",
                            reason: format!("migrate_str panicked on exported TLA+: {msg}"),
                            lhs: summarize("cpu-exact", &jit_1w),
                            rhs: OutcomeSummary::panic("migrate-tla-reimport", msg),
                        });
                    }
                }
                if args.tlc
                    && exp.warnings.is_empty()
                    && jit_1w.distinct < args.max_distinct
                    && program.model.symmetry.is_empty()
                    && program.model.view.is_none()
                    && program.model.properties.is_empty()
                    && program.model.step_properties.is_empty()
                    && program.model.constraints.is_empty()
                    && program.model.step_constraints.is_empty()
                    && program.model.terminal.is_none()
                {
                    if let Some(cfg) = &exp.cfg {
                        match run_tlc_check(&exp.code, cfg, program.model.deadlock, iter_seed) {
                            TlcRun::Skipped => summary.tlc_skipped += 1,
                            TlcRun::Done(tlc) => {
                                summary.tlc_checks += 1;
                                trace.record_feature(26, 1);
                                if let Some(bug) = compare_spock_vs_tlc(&jit_1w, &tlc) {
                                    return Some(bug);
                                }
                            }
                        }
                    }
                } else if args.tlc {
                    summary.tlc_skipped += 1;
                }
            }
            Ok(Err(_)) if args.tlc => summary.tlc_skipped += 1,
            Ok(Err(_)) => {}
        }
    }

    None
}

fn compare_trace_roundtrip(check: &Report, trep: &spock_engine::trace::Report) -> Option<String> {
    use spock_engine::trace::Outcome as TO;
    match (&check.outcome, &trep.outcome) {
        (Outcome::InvariantViolated { name, .. }, TO::InvariantViolated { name: tname, .. }) => {
            if name == tname {
                None
            } else {
                Some(format!(
                    "trace replay violated different invariant: check={name}, trace={tname}"
                ))
            }
        }
        (Outcome::InvariantViolated { name, .. }, TO::Error { message, .. })
            if message.contains("outside its type") && message.contains(name.as_str()) =>
        {
            // Type-range invariants (e.g. `State.x: 0..=CAP`) are reported by `spock trace` as
            // an outside-its-type error naming the same field and type.
            None
        }
        (Outcome::InvariantViolated { name, .. }, other) => {
            Some(format!("check violated invariant `{name}`, but trace replay returned {other:?}"))
        }
        (Outcome::PropertyViolated { name, .. }, TO::PropertyViolated { name: tname, .. }) => {
            if name == tname {
                None
            } else {
                Some(format!(
                    "trace replay violated different step property: check={name}, trace={tname}"
                ))
            }
        }
        (Outcome::PropertyViolated { name, .. }, other) => Some(format!(
            "check violated step property `{name}`, but trace replay returned {other:?}"
        )),
        (Outcome::Error { message: m1, .. }, TO::Error { message: m2, .. }) if m1 == m2 => None,
        (_, TO::Diverges { at, .. }) => {
            Some(format!("counterexample trace diverged during replay at event #{at}"))
        }
        (_, TO::Error { message, .. }) => {
            Some(format!("counterexample trace replay errored: {message}"))
        }
        _ => None,
    }
}

#[derive(Debug)]
struct TlcVerdict {
    kind: String,
    distinct: Option<u64>,
}

enum TlcRun {
    Skipped,
    Done(TlcVerdict),
}

fn find_java_and_tlc() -> Option<(PathBuf, PathBuf)> {
    let home = std::env::var_os("HOME")?;
    let jar = PathBuf::from(home).join(".cache/spock/tlc-deps/tools/tla2tools.jar");
    if !jar.is_file() {
        return None;
    }
    let brew_java = PathBuf::from("/opt/homebrew/opt/openjdk/bin/java");
    let java = if brew_java.is_file() { brew_java } else { PathBuf::from("java") };
    Some((java, jar))
}

fn run_tlc_check(tla_code: &str, cfg_code: &str, deadlock: bool, seed: u64) -> TlcRun {
    let Some((java, jar)) = find_java_and_tlc() else {
        return TlcRun::Skipped;
    };
    let dir =
        std::env::temp_dir().join(format!("spock_fuzz_tlc_{}_{seed:016x}", std::process::id()));
    if fs::create_dir_all(&dir).is_err() {
        return TlcRun::Skipped;
    }
    let tla_path = dir.join("FuzzSpec.tla");
    let cfg_path = dir.join("FuzzSpec.cfg");
    if fs::write(&tla_path, tla_code).is_err() || fs::write(&cfg_path, cfg_code).is_err() {
        let _ = fs::remove_dir_all(&dir);
        return TlcRun::Skipped;
    }

    let mut cmd = Command::new(java);
    cmd.arg("-XX:+UseParallelGC")
        .arg("-cp")
        .arg(jar)
        .arg("tlc2.TLC")
        .arg("-workers")
        .arg("1")
        .arg("-cleanup");
    if !deadlock {
        cmd.arg("-deadlock");
    }
    cmd.arg("-config").arg(&cfg_path).arg(&tla_path).current_dir(&dir);

    let out = cmd.output();
    let _ = fs::remove_dir_all(&dir);
    let Ok(out) = out else {
        return TlcRun::Skipped;
    };
    let text = format!(
        "{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );

    // Parse distinct state count: "<N> states generated, <M> distinct states found"
    let distinct = text.lines().rev().find_map(|line| {
        let idx = line.find(" distinct states found")?;
        let before = line[..idx].trim();
        let num = before.rsplit(|c: char| !c.is_ascii_digit()).next()?;
        num.parse::<u64>().ok()
    });

    let kind = if text.contains("Model checking completed. No error has been found.") {
        "ok".to_owned()
    } else if text.contains("Invariant ") && text.contains(" is violated.") {
        "invariant".to_owned()
    } else if text.contains("Deadlock reached.") {
        "deadlock".to_owned()
    } else {
        // Parse/semantic error in TLC (e.g. approximate TLA+ export); skip rather than false-positive.
        return TlcRun::Skipped;
    };

    TlcRun::Done(TlcVerdict { kind, distinct })
}

fn compare_spock_vs_tlc(spock: &Report, tlc: &TlcVerdict) -> Option<Disagreement> {
    let spock_kind = match &spock.outcome {
        Outcome::Ok => "ok",
        Outcome::InvariantViolated { .. } => "invariant",
        Outcome::Deadlock { .. } => "deadlock",
        _ => return None,
    };
    if spock_kind != tlc.kind {
        return Some(Disagreement {
            oracle: "spock_vs_tlc",
            reason: format!("outcome mismatch: spock={spock_kind}, tlc={}", tlc.kind),
            lhs: summarize("spock-exact", spock),
            rhs: OutcomeSummary {
                engine: "tlc".to_owned(),
                kind: tlc.kind.clone(),
                name: None,
                distinct: tlc.distinct.unwrap_or(0),
                depth: 0,
                trace_len: 0,
                error: None,
            },
        });
    }
    if spock_kind == "ok"
        && let Some(td) = tlc.distinct
        && spock.distinct != td
    {
        return Some(Disagreement {
            oracle: "spock_vs_tlc",
            reason: format!(
                "distinct state count mismatch on ok model: spock={}, tlc={td}",
                spock.distinct
            ),
            lhs: summarize("spock-exact", spock),
            rhs: OutcomeSummary {
                engine: "tlc".to_owned(),
                kind: tlc.kind.clone(),
                name: None,
                distinct: td,
                depth: 0,
                trace_len: 0,
                error: None,
            },
        });
    }
    None
}

fn record_report_coverage(trace: &mut TraceBits, domain: u16, r: &Report) {
    let outcome_id: u64 = match &r.outcome {
        Outcome::Ok => 1,
        Outcome::AssumptionViolated { .. } => 2,
        Outcome::InvariantViolated { .. } => 3,
        Outcome::PropertyViolated { .. } => 4,
        Outcome::TemporalViolated { .. } => 5,
        Outcome::Deadlock { .. } => 6,
        Outcome::Error { .. } => 7,
        Outcome::ContractViolated { .. } => 8,
    };
    let distinct_bucket = (64 - r.distinct.leading_zeros()) as u64;
    let depth_bucket = (32 - r.depth.leading_zeros()) as u64;
    trace.record_feature(domain, outcome_id | (distinct_bucket << 4) | (depth_bucket << 10));
}

fn run_engine_safe(
    program: &Program,
    opts: &Options,
    backend: Backend,
    label: &str,
) -> Result<Report, Box<Disagreement>> {
    catch_unwind(AssertUnwindSafe(|| spock_engine::check_on(program, opts, backend))).map_err(
        |payload| {
            let msg = panic_message(&payload);
            Box::new(Disagreement {
                oracle: "engine_panic",
                reason: format!("{label} panicked: {msg}"),
                lhs: OutcomeSummary::panic(label, msg),
                rhs: OutcomeSummary::expected_ok(),
            })
        },
    )
}

fn run_vm_with_afl_cov(
    program: &Program,
    opts: &Options,
    bitmap: &mut [u8; spock_engine::cov::MAP_SIZE],
) -> Result<Report, Box<Disagreement>> {
    catch_unwind(AssertUnwindSafe(|| spock_engine::check_vm_with_coverage(program, opts, bitmap)))
        .map_err(|payload| {
            let msg = panic_message(&payload);
            Box::new(Disagreement {
                oracle: "engine_panic",
                reason: format!("vm-1w-exact panicked: {msg}"),
                lhs: OutcomeSummary::panic("vm-1w-exact", msg),
                rhs: OutcomeSummary::expected_ok(),
            })
        })
}

fn outcome_tag(o: &Outcome) -> &'static str {
    match o {
        Outcome::Ok => "ok",
        Outcome::AssumptionViolated { .. } => "assumption",
        Outcome::InvariantViolated { .. } => "invariant",
        Outcome::PropertyViolated { .. } => "step_property",
        Outcome::TemporalViolated { .. } => "temporal",
        Outcome::Deadlock { .. } => "deadlock",
        Outcome::Error { .. } => "error",
        Outcome::ContractViolated { .. } => "contract",
    }
}

fn is_budget_stop(o: &Outcome) -> bool {
    matches!(
        o,
        Outcome::Error { message, .. }
            if message.contains("state limit")
                || message.contains("max_distinct")
                || message.contains("distinct states")
                || message == spock_engine::memory::OUT_OF_MEMORY
    )
}

/// Strict equivalence check (JIT vs VM, 1w vs Nw, CPU vs GPU, orig vs fmt/metamorphic).
fn compare_strict(lhs: &Report, rhs: &Report, same_worker_count: bool) -> Option<String> {
    let lt = outcome_tag(&lhs.outcome);
    let rt = outcome_tag(&rhs.outcome);
    if lt != rt {
        if !same_worker_count && (is_budget_stop(&lhs.outcome) || is_budget_stop(&rhs.outcome)) {
            return None;
        }
        return Some(format!("outcome kind differs: {lt} vs {rt}"));
    }

    match (&lhs.outcome, &rhs.outcome) {
        (Outcome::Ok, Outcome::Ok) => {
            if lhs.distinct != rhs.distinct {
                return Some(format!(
                    "distinct count differs: {} vs {}",
                    lhs.distinct, rhs.distinct
                ));
            }
            if lhs.depth != rhs.depth {
                return Some(format!("depth differs: {} vs {}", lhs.depth, rhs.depth));
            }
        }
        (Outcome::AssumptionViolated { name: a }, Outcome::AssumptionViolated { name: b }) => {
            if same_worker_count && a != b {
                return Some(format!("assumption name differs: {a} vs {b}"));
            }
        }
        (
            Outcome::InvariantViolated { trace: a, .. },
            Outcome::InvariantViolated { trace: b, .. },
        )
        | (
            Outcome::ContractViolated { trace: a, .. },
            Outcome::ContractViolated { trace: b, .. },
        )
        | (
            Outcome::PropertyViolated { trace: a, .. },
            Outcome::PropertyViolated { trace: b, .. },
        )
        | (Outcome::Deadlock { trace: a }, Outcome::Deadlock { trace: b }) => {
            if a.len() != b.len() {
                return Some(format!("shortest trace length differs: {} vs {}", a.len(), b.len()));
            }
        }
        (Outcome::TemporalViolated { .. }, Outcome::TemporalViolated { .. }) => {
            if lhs.distinct != rhs.distinct {
                return Some(format!(
                    "distinct count differs on temporal check: {} vs {}",
                    lhs.distinct, rhs.distinct
                ));
            }
        }
        (Outcome::Error { .. }, Outcome::Error { .. }) => {}
        _ => {}
    }

    None
}

/// Soundness comparison between exact BFS (`coi=false, por=false`) and reduced (`coi=true, por=true`).
fn compare_exact_vs_reduced(exact: &Report, reduced: &Report) -> Option<String> {
    if is_budget_stop(&exact.outcome) || is_budget_stop(&reduced.outcome) {
        return None;
    }

    let et = outcome_tag(&exact.outcome);
    let rt = outcome_tag(&reduced.outcome);
    if et != rt {
        return Some(format!("exact vs reduced verdict differs: {et} vs {rt}"));
    }

    match (&exact.outcome, &reduced.outcome) {
        (Outcome::Ok, Outcome::Ok) => {
            if reduced.distinct > exact.distinct {
                return Some(format!(
                    "reduced explored MORE states than exact: {} > {}",
                    reduced.distinct, exact.distinct
                ));
            }
        }
        (
            Outcome::InvariantViolated { trace: a, .. },
            Outcome::InvariantViolated { trace: b, .. },
        )
        | (
            Outcome::ContractViolated { trace: a, .. },
            Outcome::ContractViolated { trace: b, .. },
        )
        | (
            Outcome::PropertyViolated { trace: a, .. },
            Outcome::PropertyViolated { trace: b, .. },
        )
        | (Outcome::Deadlock { trace: a }, Outcome::Deadlock { trace: b })
            if a.len() != b.len() =>
        {
            return Some(format!(
                "reduced shortest counterexample length differs from exact: {} vs {}",
                b.len(),
                a.len()
            ));
        }
        _ => {}
    }
    None
}

fn compare_cpu_vs_smt(
    cpu: &Report,
    smt: &SymbolicOutcome,
    smt_depth: usize,
) -> Option<Disagreement> {
    if is_budget_stop(&cpu.outcome) {
        return None;
    }
    let smt_sum = match smt {
        SymbolicOutcome::Ok => OutcomeSummary {
            engine: "smt".to_owned(),
            kind: "ok".to_owned(),
            name: None,
            distinct: 0,
            depth: smt_depth as u32,
            trace_len: 0,
            error: None,
        },
        SymbolicOutcome::AssumptionViolated { name } => OutcomeSummary {
            engine: "smt".to_owned(),
            kind: "assumption".to_owned(),
            name: Some(name.clone()),
            distinct: 0,
            depth: 0,
            trace_len: 0,
            error: None,
        },
        SymbolicOutcome::ContractViolated { name, trace, .. } => OutcomeSummary {
            engine: "smt".to_owned(),
            kind: "contract".to_owned(),
            name: Some(name.clone()),
            distinct: 0,
            depth: trace.len() as u32,
            trace_len: trace.len(),
            error: None,
        },
        SymbolicOutcome::InvariantViolated { name, trace } => OutcomeSummary {
            engine: "smt".to_owned(),
            kind: "invariant".to_owned(),
            name: Some(name.clone()),
            distinct: 0,
            depth: trace.len() as u32,
            trace_len: trace.len(),
            error: None,
        },
        SymbolicOutcome::PropertyViolated { name, trace } => OutcomeSummary {
            engine: "smt".to_owned(),
            kind: "step_property".to_owned(),
            name: Some(name.clone()),
            distinct: 0,
            depth: trace.len() as u32,
            trace_len: trace.len(),
            error: None,
        },
        SymbolicOutcome::Unknown { .. } | SymbolicOutcome::Error { .. } => return None,
    };

    let max_trace_len = smt_depth.saturating_add(1);
    let reason: Option<String> = match (&cpu.outcome, smt) {
        (Outcome::Ok, SymbolicOutcome::Ok) => None,
        (Outcome::Ok, SymbolicOutcome::AssumptionViolated { name }) => {
            Some(format!("CPU ok, but SMT reported assumption violation `{name}`"))
        }
        (Outcome::Ok, SymbolicOutcome::ContractViolated { name, .. }) => {
            Some(format!("SMT found a contract failure in {name} but explicit search passed"))
        }
        // A contract trace ends at the calling state. SMT checks outgoing
        // calls at the final unrolled state too, including at depth zero.
        (Outcome::ContractViolated { name, trace, .. }, SymbolicOutcome::Ok) => {
            (trace.len() <= max_trace_len).then(|| format!(
                "explicit search found a contract failure in {name} at len {} but SMT passed through depth {smt_depth}",
                trace.len()
            ))
        }
        (Outcome::Ok, SymbolicOutcome::InvariantViolated { name, trace }) => Some(format!(
            "CPU ok, but SMT reported invariant violation `{name}` at len {}",
            trace.len()
        )),
        (Outcome::Ok, SymbolicOutcome::PropertyViolated { name, trace }) => Some(format!(
            "CPU ok, but SMT reported step property violation `{name}` at len {}",
            trace.len()
        )),
        (Outcome::AssumptionViolated { .. }, SymbolicOutcome::AssumptionViolated { .. }) => None,
        (Outcome::AssumptionViolated { name }, _) => {
            Some(format!("CPU failed assumption `{name}`, but SMT reported {}", smt_sum.kind))
        }
        (Outcome::InvariantViolated { trace, .. }, SymbolicOutcome::Ok) => {
            if trace.len() <= max_trace_len {
                Some(format!(
                    "CPU found invariant violation at len {} (<= smt_depth+1={max_trace_len}), but SMT reported ok",
                    trace.len()
                ))
            } else {
                None
            }
        }
        (Outcome::PropertyViolated { trace, .. }, SymbolicOutcome::Ok) => {
            if trace.len() <= max_trace_len {
                Some(format!(
                    "CPU found step property violation at len {} (<= smt_depth+1={max_trace_len}), but SMT reported ok",
                    trace.len()
                ))
            } else {
                None
            }
        }
        // Bounded symbolic checking checks invariants & step properties, not deadlocks.
        (Outcome::Deadlock { .. }, SymbolicOutcome::Ok) => None,
        (
            Outcome::ContractViolated { trace: ct, .. },
            SymbolicOutcome::ContractViolated { trace: st, .. },
        )
        | (
            Outcome::InvariantViolated { trace: ct, .. },
            SymbolicOutcome::InvariantViolated { trace: st, .. },
        )
        | (
            Outcome::PropertyViolated { trace: ct, .. },
            SymbolicOutcome::PropertyViolated { trace: st, .. },
        ) => {
            if ct.len() != st.len() {
                Some(format!(
                    "CPU vs SMT shortest counterexample length differs: {} vs {}",
                    ct.len(),
                    st.len()
                ))
            } else {
                None
            }
        }
        (Outcome::Error { .. }, _) => None,
        (cpu_o, _) => Some(format!(
            "CPU outcome {} disagrees with SMT outcome {}",
            outcome_tag(cpu_o),
            smt_sum.kind
        )),
    };

    reason.map(|reason| Disagreement {
        oracle: "cpu_vs_smt",
        reason,
        lhs: summarize("cpu-exact", cpu),
        rhs: smt_sum,
    })
}

fn summarize(engine: &str, r: &Report) -> OutcomeSummary {
    let (name, trace_len, error) = match &r.outcome {
        Outcome::Ok => (None, 0, None),
        Outcome::AssumptionViolated { name } => (Some(name.clone()), 0, None),
        Outcome::ContractViolated { name, trace, .. }
        | Outcome::InvariantViolated { name, trace }
        | Outcome::PropertyViolated { name, trace } => (Some(name.clone()), trace.len(), None),
        Outcome::TemporalViolated { name, .. } => (Some(name.clone()), 0, None),
        Outcome::Deadlock { trace } => (None, trace.len(), None),
        Outcome::Error { message, .. } => (None, 0, Some(message.clone())),
    };
    OutcomeSummary {
        engine: engine.to_owned(),
        kind: outcome_tag(&r.outcome).to_owned(),
        name,
        distinct: r.distinct,
        depth: r.depth,
        trace_len,
        error,
    }
}

impl OutcomeSummary {
    fn panic(engine: &str, msg: String) -> Self {
        Self {
            engine: engine.to_owned(),
            kind: "panic".to_owned(),
            name: None,
            distinct: 0,
            depth: 0,
            trace_len: 0,
            error: Some(msg),
        }
    }

    fn expected_ok() -> Self {
        Self {
            engine: "expected".to_owned(),
            kind: "no_error".to_owned(),
            name: None,
            distinct: 0,
            depth: 0,
            trace_len: 0,
            error: None,
        }
    }
}

fn panic_message(payload: &Box<dyn std::any::Any + Send>) -> String {
    if let Some(s) = payload.downcast_ref::<&str>() {
        (*s).to_owned()
    } else if let Some(s) = payload.downcast_ref::<String>() {
        s.clone()
    } else {
        "unknown panic payload".to_owned()
    }
}

fn shrink_spec(
    source: &str,
    model_name: &str,
    target_oracle: &str,
    iter_seed: u64,
    args: &FuzzArgs,
) -> String {
    delta_shrink(source, |cand| {
        let Ok(file) = spock_syntax::parse(cand) else { return false };
        let Ok(Ok(prog)) = catch_unwind(AssertUnwindSafe(|| {
            spock_types::lower(&file, "<shrink>.spock", Some(model_name))
        })) else {
            return false;
        };
        let mut dummy_summary = FuzzSummary::default();
        let mut dummy_trace = TraceBits::default();
        matches!(
            check_program_differentially(
                &prog,
                cand,
                "<shrink>.spock",
                model_name,
                None,
                iter_seed,
                args,
                &mut dummy_trace,
                &mut dummy_summary,
            ),
            Some(d) if d.oracle == target_oracle
        )
    })
}

fn collect_corpus(paths: &[PathBuf]) -> Result<Vec<(PathBuf, String)>, String> {
    let mut out = Vec::new();
    for path in paths {
        collect_path(path, &mut out)?;
    }
    out.sort_by(|a, b| a.0.cmp(&b.0));
    Ok(out)
}

fn collect_path(path: &Path, out: &mut Vec<(PathBuf, String)>) -> Result<(), String> {
    if path.is_file() {
        if path.extension().and_then(|e| e.to_str()) == Some("spock") {
            let content = fs::read_to_string(path)
                .map_err(|e| format!("failed to read {}: {e}", path.display()))?;
            out.push((path.to_path_buf(), content));
        }
        return Ok(());
    }
    if path.is_dir() {
        let mut entries: Vec<PathBuf> = fs::read_dir(path)
            .map_err(|e| format!("failed to read dir {}: {e}", path.display()))?
            .filter_map(|e| e.ok().map(|e| e.path()))
            .collect();
        entries.sort();
        for entry in entries {
            let name = entry.file_name().and_then(|n| n.to_str()).unwrap_or("");
            if name.starts_with('.') || name == "target" || name == "node_modules" {
                continue;
            }
            collect_path(&entry, out)?;
        }
        return Ok(());
    }
    Err(format!("path does not exist: {}", path.display()))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn test_args() -> FuzzArgs {
        FuzzArgs {
            paths: Vec::new(),
            seed: 42,
            count: 26,
            seconds: 0,
            max_distinct: 1_000,
            workers: 2,
            no_vm: false,
            no_workers: false,
            no_reduce: false,
            no_fmt: false,
            no_trace: false,
            metamorphic: true,
            parser_havoc: false,
            gpu: false,
            smt: false,
            prove: false,
            lint: true,
            lsp: true,
            migrate: true,
            tlc: false,
            smt_depth: 4,
            solver: SolverArg::Z3,
            out: None,
            save_corpus: None,
            fail_fast: true,
            no_shrink: true,
            no_sweep: false,
            coverage: false,
            json: false,
            quiet: true,
        }
    }

    #[test]
    fn all_archetypes_parse_lower_fmt_and_agree_across_engines_with_afl_cov() {
        let args = test_args();
        let mut rng = Rng::new(2026);
        let mut summary = FuzzSummary::default();
        let mut queue = AflQueue::default();
        let mut trace = TraceBits::default();

        let mut coverage = SemanticChecklist::default();
        let missing_contracts = |coverage: &SemanticChecklist| {
            coverage
                .report()
                .builtins
                .missing
                .iter()
                .filter(|item| item.starts_with("Contract::"))
                .count()
        };
        assert_eq!(missing_contracts(&coverage), 4);
        for archetype in 0..NUM_ARCHETYPES {
            for trial in 0..2 {
                let src = synthesize_spec(archetype, &mut rng);
                let parsed = spock_syntax::parse(&src).unwrap_or_else(|e| {
                    panic!("archetype {archetype} (trial {trial}) failed to parse:\n{src}\n{e:?}")
                });
                let fmt1 = spock_syntax::format(&src).unwrap_or_else(|e| {
                    panic!("archetype {archetype} failed to format:\n{src}\n{e:?}")
                });
                let fmt2 = spock_syntax::format(&fmt1).expect("fmt2");
                assert_eq!(fmt1, fmt2, "archetype {archetype} fmt not idempotent");

                let prog = spock_types::lower(&parsed, "<unit-fuzz>.spock", Some("m"))
                    .unwrap_or_else(|e| {
                        panic!(
                            "archetype {archetype} (trial {trial}) failed to lower:\n{src}\n{e:?}"
                        )
                    });

                trace.clear();
                coverage.record_program(&prog);
                trace.record_program(&prog);
                if let Some(bug) = check_program_differentially(
                    &prog,
                    &src,
                    "<unit-fuzz>.spock",
                    "m",
                    Some(&fmt1),
                    (archetype * 10 + trial) as u64,
                    &args,
                    &mut trace,
                    &mut summary,
                ) {
                    panic!(
                        "archetype {archetype} found unexpected disagreement: {:?}\nspec:\n{src}",
                        bug
                    );
                }
                queue.ingest(
                    format!("arch-{archetype}-{trial}"),
                    src,
                    &mut trace,
                    archetype * 2 + trial,
                    false,
                );
            }
        }

        assert_eq!(missing_contracts(&coverage), 0);
        assert_eq!(summary.vm_checks, NUM_ARCHETYPES * 2);
        assert_eq!(summary.worker_checks, NUM_ARCHETYPES * 2);
        assert_eq!(summary.reduce_checks, NUM_ARCHETYPES * 2);
        assert_eq!(summary.lint_checks, NUM_ARCHETYPES * 2);
        // Real AFL VM + IR edge bitmap must discover hundreds of distinct edges!
        assert!(
            queue.total_edges >= 150,
            "expected rich AFL edge coverage across the language archetypes, got only {} edges",
            queue.total_edges
        );
        assert!(
            queue.entries.len() >= 10,
            "expected AFL queue to retain diverse interesting specs"
        );
    }

    #[test]
    fn mutate_metamorphic_havoc_and_shrink_work() {
        let base = "const MAX = 3;\nstruct S { x: 0..=3 }\nimpl S {\n    action init() -> S { S { x: 0 } }\n    action inc(self) -> S {\n        require self.x < MAX;\n        Self { x: self.x + 1 }\n    }\n    action dec(self) -> S {\n        require self.x > 0;\n        Self { x: self.x - 1 }\n    }\n    action next(self) -> S { any { self.inc(), self.dec() } }\n}\nmodel m { init = S::init; next = S::next; deadlock = false; }\n";
        let mut rng = Rng::new(99);
        assert!((0..10).any(|_| mutate_spec(base, &mut rng) != base));
        assert!(metamorphic_equivalent(base, &mut Rng::new(0)).is_some());
        let havoc = parser_havoc(base, &mut rng);
        assert!(!havoc.is_empty());
        let shrunk = delta_shrink(base, |s| s.contains("action next"));
        assert!(shrunk.lines().count() < base.lines().count());
    }

    #[test]
    fn contract_oracles_compare_calling_prefixes_within_the_unrolled_depth() {
        let source = r#"
struct S { x: Int }
impl S {
    action init() -> S { S { x: 2 } }
    action next(self) -> S ensures result.x > 0 { S { x: self.x - 1 } }
}
model m { init = S::init; next = S::next; }
"#;
        let program = spock_types::load("contract.spock", source, None).unwrap();
        let opts =
            Options { workers: 1, progress: false, max_distinct: Some(5), ..Options::exact() };
        let cpu = spock_engine::check_on(&program, &opts, Backend::Vm);
        let Outcome::ContractViolated { trace, name, .. } = &cpu.outcome else {
            panic!("{:?}", cpu.outcome);
        };
        assert_eq!(trace.len(), 2);
        assert!(compare_cpu_vs_smt(&cpu, &SymbolicOutcome::Ok, 0).is_none());
        assert!(compare_cpu_vs_smt(&cpu, &SymbolicOutcome::Ok, 1).is_some());
        let smt = SymbolicOutcome::ContractViolated {
            name: name.clone(),
            post: true,
            span: None,
            trace: vec![spock_smt::DecodedState { fields: vec![], action: None, args: vec![] }; 2],
        };
        assert!(compare_cpu_vs_smt(&cpu, &smt, 1).is_none());
        let earlier = source.replace("x: 2", "x: 1");
        let earlier = spock_types::load("contract.spock", &earlier, None).unwrap();
        let shorter = spock_engine::check_on(&earlier, &opts, Backend::Vm);
        assert!(compare_cpu_vs_smt(&shorter, &SymbolicOutcome::Ok, 0).is_some());
        assert!(compare_cpu_vs_smt(&shorter, &smt, 1).is_some());
        assert!(compare_strict(&cpu, &shorter, true).is_some());
        assert!(compare_exact_vs_reduced(&cpu, &shorter).is_some());
    }

    #[test]
    fn compare_oracles_catch_disagreements_and_allow_sound_reductions() {
        let mk_ok = |distinct: u64, depth: u32| Report {
            outcome: Outcome::Ok,
            distinct,
            generated: distinct * 2,
            depth,
            elapsed: Duration::from_millis(1),
            unchecked: Vec::new(),
            witnesses: Vec::new(),
            distinct_by_depth: Vec::new(),
        };
        assert!(compare_strict(&mk_ok(10, 3), &mk_ok(10, 3), true).is_none());
        assert!(compare_strict(&mk_ok(10, 3), &mk_ok(11, 3), true).is_some());
        assert!(compare_strict(&mk_ok(10, 3), &mk_ok(10, 4), true).is_some());
        assert!(compare_exact_vs_reduced(&mk_ok(20, 4), &mk_ok(12, 4)).is_none());
        assert!(compare_exact_vs_reduced(&mk_ok(20, 4), &mk_ok(21, 4)).is_some());
    }
}
