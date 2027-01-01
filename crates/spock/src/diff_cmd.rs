//! The `spock diff` subcommand (RFD0028).

use std::{
    path::{Path, PathBuf},
    process::ExitCode,
    time::Duration,
};

use crate::diff::{
    DEFAULT_MAX_STATES, DiffOptions, DiffTimings, diff_git_with_timings,
    diff_pair_paths_with_timings, format_human, worst_exit_code,
};

/// Exit code for CLI usage errors.
const USAGE_ERROR: u8 = 2;
/// Exit code for spec/runtime errors.
const SPEC_ERROR: u8 = 150;

#[derive(clap::Args)]
#[command(
    after_help = "Environment:\n  SPOCK_WORKERS      default for --workers\n  SPOCK_NO_CACHE=1   equivalent to --no-cache\n  SPOCK_CACHE_DIR    cache root containing migrate/v2\n  SPOCK_TIMINGS=1    print per-phase timings on stderr"
)]
pub struct DiffArgs {
    /// Pair mode: `A B`, `a.tla a.cfg b.spock`, `a.spock b.tla b.cfg`, or `a.tla a.cfg b.tla b.cfg`.
    /// Omit all positional arguments for git mode (diff changed specs vs `--base`).
    #[arg(value_name = "FILE")]
    files: Vec<PathBuf>,

    /// Emit one JSON object per model pair per line on stdout.
    #[arg(long)]
    json: bool,

    /// Base git revision for git mode (default: `origin/main` if present, else `HEAD`).
    #[arg(long, value_name = "REV")]
    base: Option<String>,

    /// Compare only the named model.
    #[arg(long, value_name = "NAME")]
    model: Option<String>,

    /// Maximum distinct states explored per side (exact BFS, COI+POR disabled).
    #[arg(long, value_name = "N", default_value_t = DEFAULT_MAX_STATES)]
    max_states: u64,

    /// Maximum BFS exploration depth per side.
    #[arg(long, value_name = "K")]
    depth: Option<u32>,

    /// Structural diff only (skip behavioural transition-system exploration).
    #[arg(long)]
    structural: bool,

    /// Worker thread budget for parallel exploration [default: $SPOCK_WORKERS, else one per core].
    #[arg(long, value_name = "N", value_parser = clap::value_parser!(u64).range(1..))]
    workers: Option<u64>,

    /// Suppress human-readable output (still exits with the semantic verdict exit code).
    #[arg(long)]
    quiet: bool,

    /// Bypass the on-disk TLA+/Quint migration cache (disables reads and writes;
    /// also controlled by `SPOCK_NO_CACHE=1`).
    #[arg(long)]
    no_cache: bool,
}

fn timings_enabled() -> bool {
    matches!(
        std::env::var("SPOCK_TIMINGS").ok().as_deref(),
        Some("1" | "true" | "TRUE" | "yes" | "YES")
    )
}

fn fmt_ms(d: Duration) -> String {
    format!("{:.2}ms", d.as_secs_f64() * 1_000.0)
}

fn print_timings(timings: &DiffTimings) {
    eprintln!("[spock diff timings]");
    for (side, loads) in [("a", &timings.side_a_loads), ("b", &timings.side_b_loads)] {
        for load in loads {
            eprintln!(
                "  load side {side} ({}): migrate={} (cache={}), total={}",
                load.path,
                fmt_ms(load.migrate_duration),
                load.cache_status.as_str(),
                fmt_ms(load.total_load_duration),
            );
        }
    }
    for pair in &timings.pairs {
        let ma = pair.model_a.as_deref().unwrap_or("-");
        let mb = pair.model_b.as_deref().unwrap_or("-");
        eprintln!(
            "  pair ({ma} vs {mb}): lower={}, explore_a={}, explore_b={}, compare={}",
            fmt_ms(pair.lower_duration),
            fmt_ms(pair.explore_a_duration),
            fmt_ms(pair.explore_b_duration),
            fmt_ms(pair.compare_duration),
        );
    }
    eprintln!("  total: {}", fmt_ms(timings.total_duration));
}

fn is_cfg(path: &Path) -> bool {
    path.extension().and_then(|e| e.to_str()).is_some_and(|e| e.eq_ignore_ascii_case("cfg"))
}

struct PairArgs<'a> {
    a: &'a Path,
    a_cfg: Option<&'a Path>,
    b: &'a Path,
    b_cfg: Option<&'a Path>,
}

fn parse_pair_args(files: &[PathBuf]) -> Result<PairArgs<'_>, String> {
    match files {
        [a, b] => {
            if is_cfg(a) || is_cfg(b) {
                return Err(
                    "expected two spec files (`A B`), or `a.tla a.cfg b.spock` when passing a `.cfg`"
                        .into(),
                );
            }
            Ok(PairArgs { a, a_cfg: None, b, b_cfg: None })
        }
        [p0, p1, p2] => {
            if is_cfg(p1) && !is_cfg(p0) && !is_cfg(p2) {
                Ok(PairArgs { a: p0, a_cfg: Some(p1), b: p2, b_cfg: None })
            } else if is_cfg(p2) && !is_cfg(p0) && !is_cfg(p1) {
                Ok(PairArgs { a: p0, a_cfg: None, b: p1, b_cfg: Some(p2) })
            } else {
                Err(
                    "expected `a.tla a.cfg b.spock` (or `a.spock b.tla b.cfg`) when passing 3 files"
                        .into(),
                )
            }
        }
        [p0, p1, p2, p3] => {
            if is_cfg(p1) && is_cfg(p3) && !is_cfg(p0) && !is_cfg(p2) {
                Ok(PairArgs { a: p0, a_cfg: Some(p1), b: p2, b_cfg: Some(p3) })
            } else {
                Err("expected `a.tla a.cfg b.tla b.cfg` when passing 4 files".into())
            }
        }
        _ => Err(
            "usage: `spock diff` (git mode), `spock diff A B`, `spock diff a.tla a.cfg b.spock`, or `spock diff a.tla a.cfg b.tla b.cfg`"
                .into(),
        ),
    }
}

pub fn run(args: DiffArgs) -> ExitCode {
    let workers = match crate::suite::budget::WorkerBudget::from_flag(args.workers) {
        Ok(budget) => budget.total().get(),
        Err(err) => {
            eprintln!("spock diff: {err}");
            return ExitCode::from(USAGE_ERROR);
        }
    };

    let opts = DiffOptions {
        max_states: args.max_states,
        depth: args.depth,
        structural_only: args.structural,
        model: args.model.clone(),
        workers: Some(workers),
        no_cache: args.no_cache,
        ..Default::default()
    };

    let output = if args.files.is_empty() {
        let cwd = match std::env::current_dir() {
            Ok(d) => d,
            Err(err) => {
                eprintln!("spock diff: cannot determine current directory: {err}");
                return ExitCode::from(SPEC_ERROR);
            }
        };
        match diff_git_with_timings(&cwd, args.base.as_deref(), &opts) {
            Ok(out) => out,
            Err(err) => {
                eprintln!("spock diff: {err}");
                return ExitCode::from(SPEC_ERROR);
            }
        }
    } else {
        if args.base.is_some() {
            eprintln!("spock diff: `--base` is only valid in git mode (no positional files)");
            return ExitCode::from(USAGE_ERROR);
        }
        let pair = match parse_pair_args(&args.files) {
            Ok(parsed) => parsed,
            Err(msg) => {
                eprintln!("spock diff: {msg}");
                return ExitCode::from(USAGE_ERROR);
            }
        };
        diff_pair_paths_with_timings(pair.a, pair.a_cfg, pair.b, pair.b_cfg, &opts)
    };

    if timings_enabled() {
        print_timings(&output.timings);
    }

    let reports = output.reports;

    if args.json {
        for report in &reports {
            match serde_json::to_string(report) {
                Ok(line) => println!("{line}"),
                Err(err) => {
                    eprintln!("spock diff: failed to serialize JSON report: {err}");
                    return ExitCode::from(SPEC_ERROR);
                }
            }
        }
    } else if !args.quiet {
        if reports.is_empty() {
            println!("No spec models changed.");
        } else {
            for (i, report) in reports.iter().enumerate() {
                if i > 0 {
                    println!();
                }
                print!("{}", format_human(report));
            }
        }
    }

    ExitCode::from(worst_exit_code(&reports))
}
