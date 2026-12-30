//! The `spock diff` subcommand (RFD0028).

use std::{
    path::{Path, PathBuf},
    process::ExitCode,
};

use spock_diff::{
    DEFAULT_MAX_STATES, DiffOptions, diff_git, diff_pair_paths, format_human, worst_exit_code,
};

/// Exit code for CLI usage errors.
const USAGE_ERROR: u8 = 2;
/// Exit code for spec/runtime errors.
const SPEC_ERROR: u8 = 150;

#[derive(clap::Args)]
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

    #[expect(clippy::needless_update)]
    let opts = DiffOptions {
        max_states: args.max_states,
        depth: args.depth,
        structural_only: args.structural,
        model: args.model.clone(),
        workers: Some(workers),
        ..Default::default()
    };

    let reports = if args.files.is_empty() {
        let cwd = match std::env::current_dir() {
            Ok(d) => d,
            Err(err) => {
                eprintln!("spock diff: cannot determine current directory: {err}");
                return ExitCode::from(SPEC_ERROR);
            }
        };
        match diff_git(&cwd, args.base.as_deref(), &opts) {
            Ok(r) => r,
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
        diff_pair_paths(pair.a, pair.a_cfg, pair.b, pair.b_cfg, &opts)
    };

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
