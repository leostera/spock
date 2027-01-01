//! The `spock` command. `check` (also bare `spock`) and `prove` run the same model suite
//! (RFD0021): recursive `./spec` discovery or explicit paths, selection, one worker budget,
//! and typed expectation assessment. `--ignore-expect` gives raw actual-outcome exits.
//! `--json` keeps each engine's actual report as JSON lines on stdout. Notes are
//! separate JSON lines on stderr (`kind` is `note`) and are not part of the report.
//! `trace` never grades conformance by model expectations.

mod cloud_cmd;
mod cloud_node;
mod config;
mod daemon_cmd;
mod diff;
mod diff_cmd;
mod dst_wasm;
mod fmt_cmd;
mod fuzz;
mod init_cmd;
mod lint_cmd;
mod mcp_cmd;
mod migrate_cmd;
mod proof_progress;
mod prove;
mod source;
mod specs;
mod suite;
mod test_cmd;
mod trace;
mod types_cmd;
mod ui;
mod upgrade_cmd;
mod x_cmd;

use std::process::ExitCode;

use clap::Parser as _;
use spock_ir::Program;
use spock_report::{Sources, json};
use spock_syntax::Span;

// Concurrent native float proofs allocate many short-lived circuit nodes.
// Use thread-local heaps on musl Linux to avoid allocator contention across models.
// Keep this in the binary so embedding applications choose their own allocator.
#[cfg(all(target_os = "linux", target_env = "musl"))]
#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;

/// The exit code for an error in the spec, as TLC's.
const SPEC_ERROR: u8 = 150;

/// spock's skill for coding agents, which `spock skill` prints.
const SKILL: &str = include_str!("../SKILL.md");

/// 🖖 Spock: a modern, statically typed, natively compiled model checking and proof language.
///
/// With no subcommand, runs `spock check` with the same arguments: every model under `./spec`,
/// or the paths and options passed directly, as `spock`, `spock specs/`, or `spock --filter foo`.
#[derive(clap::Parser)]
#[command(name = "spock", version, args_conflicts_with_subcommands = true)]
struct Cli {
    #[command(subcommand)]
    command: Option<Command>,
    #[command(flatten)]
    check: CheckArgs,
}

#[derive(clap::Subcommand)]
enum Command {
    /// Create a commented spock.toml without replacing an existing file.
    Init(init_cmd::Args),
    /// Check every selected model against its expectation; defaults to recursive ./spec.
    ///
    /// Runs compiled explicit-state search by default (with automatic COI + POR reductions;
    /// pass --exact for 1:1 unreduced state counts, --gpu for Metal/CUDA acceleration, or
    /// --symbolic for bounded SMT checking). Abstract models are proved automatically.
    Check(CheckArgs),
    /// Prove every selected model by induction via SMT; defaults to recursive ./spec.
    ///
    /// Reports obligations, counterexamples-to-induction (CTIs), and assesses each model's
    /// expectation.
    Prove(prove::ProveArgs),
    /// Run `test name { .. }` blocks against real code (WASI DST or model-driven testing).
    ///
    /// Defaults to recursive `./spec`. Supports `mode = dst` (universal deterministic WASI P1/P2
    /// simulation built into `spock` for Rust, Go, Python, Ruby, TypeScript, BEAM, Zig, and C,
    /// plus native runtimes) and `mode = drive` (closed-loop model-driven testing over
    /// JSON stdio with automatic ddmin counterexample shrinking).
    Test(test_cmd::TestArgs),
    /// Validate or generate implementation traces against a `.spock` model.
    ///
    /// Pass `spock trace <spec> <trace>` (or `-` for stdin) to validate NDJSON traces emitted
    /// by your test suite, or `spock trace gen <spec>` to generate valid concrete traces.
    Trace(trace::TraceArgs),
    /// Find modeling bugs and state-space bloat, with concrete fixes and verification hints.
    Lint(lint_cmd::LintArgs),
    /// Compare two specs (`.spock`/`.tla`) or changed specs in git structurally and behaviourally.
    ///
    /// Explores both sides exactly (COI+POR disabled), proves state-graph isomorphism up to
    /// renaming, checks bisimulation/refinement, and emits verified trace or formula witnesses.
    Diff(diff_cmd::DiffArgs),
    /// Migrate between TLA+ (.tla + .cfg), Quint (.qnt), and statically typed `.spock`.
    ///
    /// Converts `.tla`/`.qnt` -> `.spock` with static type inference and optimizations, or
    /// exports `.spock` -> TLA+ (`--to tla`) / Quint (`--to quint`).
    Migrate(migrate_cmd::MigrateArgs),
    /// Format .spock files; without paths, recursively format ./spec.
    ///
    /// Use --check for CI, or - to format stdin to stdout. Invalid source is never written.
    Fmt(fmt_cmd::Args),
    /// Manage the local Spock daemon (warm JIT cache, file-watching pre-warmer, OOM watchdog).
    Daemon(daemon_cmd::DaemonArgs),
    /// Serve the Model Context Protocol (MCP) over stdio (23 tools, interactive model REPL, resources).
    Mcp(mcp_cmd::McpArgs),
    /// Serve the language server (LSP) on stdin/stdout for editor integration.
    Lsp,
    /// Print Spock's SKILL.md guide for coding agents.
    ///
    /// Install: mkdir -p ~/.agents/skills/spock && spock skill > ~/.agents/skills/spock/SKILL.md
    Skill,
    /// Developer and diagnostic utilities (IR inspection, TS trace types, SMT dumps, host memory).
    #[command(hide = true)]
    X(x_cmd::XArgs),
    /// Connect to and manage a remote `spock cloud` deployment.
    #[command(hide = true)]
    Cloud(cloud_cmd::CloudArgs),
    /// Upgrade `spock` to the latest GitHub Release (verifies SHA-256 checksums).
    Upgrade(upgrade_cmd::UpgradeArgs),
}

#[derive(clap::Args)]
struct CheckArgs {
    #[command(flatten)]
    suite: suite::SuiteArgs,
    #[command(flatten)]
    config: config::Args,
    #[command(flatten)]
    cloud: cloud_cmd::CloudTargetArgs,
    /// Stop with an error once N distinct states are found.
    #[arg(long, value_name = "N")]
    max_distinct: Option<u64>,
    /// Stop each explicit CPU search after SECS, polled during initialization and BFS.
    /// Timed checks bypass the result cache. This is not a process or solver deadline.
    #[arg(long, value_name = "SECS", conflicts_with = "symbolic")]
    max_seconds: Option<u64>,
    /// Stop cleanly with "Out of available memory" if memory exceeds SIZE (e.g. `16G`, `4096M`,
    /// `75%`; host available-RAM safety reserve is always enforced).
    #[arg(long, value_name = "SIZE")]
    max_memory: Option<String>,
    /// Run GPU-accelerated bit-packed model checking when eligible, falling back to CPU.
    #[arg(long, conflicts_with_all = ["symbolic", "no_gpu"])]
    gpu: bool,
    /// Use CPU checking even when spock.toml requests GPU acceleration.
    #[arg(long)]
    no_gpu: bool,
    /// Disable automatic COI + POR reductions for exact unreduced BFS counts (1:1 with TLC).
    #[arg(long, conflicts_with = "symbolic")]
    exact: bool,
    /// Run bounded symbolic model checking via SMT instead of explicit-state search.
    #[arg(long)]
    symbolic: bool,
    /// Maximum step depth for `--symbolic`.
    #[arg(long, value_name = "N", default_value_t = 10)]
    depth: usize,
    /// SMT solver for `--symbolic` (`native`, `z3`, or `cvc5`).
    #[arg(long, value_enum, default_value_t = prove::SolverArg::Native)]
    solver: prove::SolverArg,
    /// Per-query solver timeout in seconds for `--symbolic`.
    #[arg(long, value_name = "SECS", default_value_t = 30, requires = "symbolic")]
    timeout: u64,
    /// Print the SMT-LIB2 transcript when running `--symbolic`.
    #[arg(long, hide = true)]
    dump_smt: bool,
    /// Disable Cone-of-Influence dead-field projection.
    #[arg(long, hide = true, conflicts_with = "symbolic")]
    no_coi: bool,
    /// Disable BFS Ample-Set Partial-Order Reduction.
    #[arg(long, hide = true, conflicts_with = "symbolic")]
    no_por: bool,
    /// Enable type-driven automatic symmetry reduction for provably equivariant atom types.
    #[arg(long, conflicts_with = "symbolic", conflicts_with = "exact")]
    auto_symmetry: bool,
}

fn main() -> ExitCode {
    let cli = Cli::parse();
    match cli.command {
        Some(Command::Init(args)) => init_cmd::run(args),
        Some(Command::Check(args)) => check(args),
        Some(Command::Prove(args)) => prove::run(args),
        Some(Command::Test(args)) => test_cmd::run(args),
        Some(Command::Trace(args)) => trace::run(args),
        Some(Command::Lint(args)) => lint_cmd::run(args),
        Some(Command::Diff(args)) => diff_cmd::run(args),
        Some(Command::Migrate(args)) => migrate_cmd::run(args),
        Some(Command::Fmt(args)) => fmt_cmd::run(args),
        Some(Command::Daemon(args)) => daemon_cmd::run(args),
        Some(Command::Mcp(args)) => mcp_cmd::run(args),
        Some(Command::Lsp) => spock_lsp::serve_stdio(),
        Some(Command::Skill) => {
            print!("{SKILL}");
            ExitCode::SUCCESS
        }
        Some(Command::X(args)) => x_cmd::run(args),
        Some(Command::Cloud(args)) => cloud_cmd::run(args),
        Some(Command::Upgrade(args)) => upgrade_cmd::run(args),
        None => check(cli.check),
    }
}

/// A spec that didn't load: what to print for people, and the first error, for a report.
struct NotLoaded {
    /// Every error, rendered.
    text: String,
    message: String,
    location: Option<json::Location>,
}

/// Single-model tools use the same fixed import-root policy as suites (RFD0020).
fn load_with_root(
    spec: &str,
    model: Option<&str>,
    root: Option<&std::path::Path>,
    color: bool,
) -> Result<(String, Program), NotLoaded> {
    let source = std::fs::read_to_string(spec).map_err(|err| NotLoaded {
        text: format!("{spec}: {err}\n"),
        message: err.to_string(),
        location: None,
    })?;
    let root = match root {
        Some(dir) => spock_types::SourceRoot::new(dir),
        None => spock_types::SourceRoot::infer_on_disk(spec).map_err(|error| NotLoaded {
            text: format!("{spec}: {error}\n"),
            message: error.to_string(),
            location: None,
        })?,
    };
    let constants = spock_types::Constants::Bound;
    let loaded = spock_types::load_entry(
        spock_types::Entry { path: spec, source: &source, root: &root, files: &spock_report::Disk },
        model,
        constants,
    )
    .map(|loaded| loaded.program);
    let diagnostics = match loaded {
        Ok(program) => return Ok((source, program)),
        Err(diagnostics) => diagnostics,
    };
    let text = spock_report::diagnostics(&diagnostics, spec, &source, color);
    // A report has one outcome, the first error; the text has every one.
    let Some(first) = diagnostics.first() else {
        return Err(NotLoaded {
            text: format!("{spec}: model loading failed without a diagnostic\n"),
            message: "model loading failed without a diagnostic".to_owned(),
            location: None,
        });
    };
    let location = Some(match &first.file {
        Some(path) if path != spec => {
            location(path, &std::fs::read_to_string(path).unwrap_or_default(), first.span)
        }
        _ => location(spec, &source, first.span),
    });
    Err(NotLoaded { text, message: first.message.clone(), location })
}

fn check(args: CheckArgs) -> ExitCode {
    let defaults = match config::load(&args.config) {
        Ok(defaults) => defaults,
        Err(error) => {
            if args.suite.json {
                eprintln!("{}", json_stderr_error(&error.to_string()));
            } else {
                eprintln!("error: {error}");
            }
            return ExitCode::from(SPEC_ERROR);
        }
    };

    let max_memory_bytes = match args.max_memory.as_deref() {
        Some(raw) => match spock_engine::memory::parse_size(raw) {
            Ok(bytes) => Some(bytes),
            Err(error) => {
                if args.suite.json {
                    eprintln!("{}", json_stderr_error(&error));
                } else {
                    eprintln!("error: invalid --max-memory: {error}");
                }
                return ExitCode::from(SPEC_ERROR);
            }
        },
        None => None,
    };

    match cloud_cmd::resolve_target(args.cloud) {
        Ok(cloud_cmd::Target::Cloud(cfg)) => {
            return cloud_cmd::execute_check(
                &cfg,
                &args.suite,
                cloud_cmd::CloudCheckOptions {
                    max_distinct: args.max_distinct.or(defaults.max_distinct),
                    max_memory: args.max_memory.clone(),
                    max_seconds: args.max_seconds,
                    symbolic: args.symbolic,
                    depth: args.depth,
                    solver: args.solver.as_str(),
                    timeout: args.timeout,
                    dump_smt: args.dump_smt,
                    no_coi: args.no_coi,
                    no_por: args.no_por,
                    exact: args.exact,
                    auto_symmetry: args.auto_symmetry && !args.exact,
                },
            );
        }
        Ok(cloud_cmd::Target::Local) => {}
        Err(error) => {
            if args.suite.json {
                eprintln!("{}", json_stderr_error(&error));
            } else {
                eprintln!("error: {error}");
            }
            return ExitCode::from(SPEC_ERROR);
        }
    }
    let engine = if args.symbolic {
        suite::run::Engine::Symbolic(suite::run::SymbolicSettings {
            solver: args.solver.into(),
            depth: args.depth,
            timeout: std::time::Duration::from_secs(args.timeout),
            dump_smt: args.dump_smt,
        })
    } else {
        suite::run::Engine::Explicit {
            gpu: defaults.gpu(args.gpu, args.no_gpu, args.symbolic),
            prefer_cpu_for_tiny: !args.gpu,
            max_distinct: args.max_distinct.or(defaults.max_distinct),
            max_memory_bytes,
            max_duration: args.max_seconds.map(std::time::Duration::from_secs),
            coi: !args.no_coi && !args.exact,
            por: !args.no_por && !args.exact,
            auto_symmetry: args.auto_symmetry && !args.exact,
            proof: suite::run::ProofSettings::default(),
        }
    };
    suite::execute(args.suite, engine, suite::CommandKind::Check)
}

/// Where `span` is in the spec or a file it uses, for a report.
fn span_location(sources: &Sources, span: spock_ir::Span) -> Option<json::Location> {
    let (path, source) = sources.source(span)?;
    Some(location(&path, &source, Span { lo: span.lo, hi: span.hi }))
}

/// Whether to print to `stream` in color: when it's a terminal, unless `NO_COLOR` is set.
fn in_color(stream: &impl std::io::IsTerminal) -> bool {
    stream.is_terminal() && std::env::var_os("NO_COLOR").is_none()
}

fn location(path: &str, source: &str, span: Span) -> json::Location {
    json::Location::at(path, source, span.lo)
}

/// Structured single-line JSON records emitted on stderr when `--json` is active, so callers
/// that merge stdout and stderr (such as BEAM ports) still receive valid JSON lines.
pub(crate) fn json_stderr_error(message: &str) -> String {
    serde_json::json!({
        "version": 1,
        "kind": "error",
        "message": message,
    })
    .to_string()
}

/// One stderr JSON line for a `--json` note. Callers that merge stdout and stderr
/// must parse JSON lines and ignore `kind: note`. The actual report is the unique
/// remaining object; it is not concatenated with this line.
pub(crate) fn json_stderr_note(spec: &str, model: Option<&str>, message: &str) -> String {
    serde_json::json!({
        "version": 1,
        "kind": "note",
        "spec": spec,
        "model": model,
        "message": message,
    })
    .to_string()
}

pub(crate) fn json_stderr_diagnostic(
    spec: &str,
    model: Option<&str>,
    message: &str,
    detail: &str,
) -> String {
    serde_json::json!({
        "version": 1,
        "kind": "diagnostic",
        "spec": spec,
        "model": model,
        "message": message,
        "detail": detail,
    })
    .to_string()
}
