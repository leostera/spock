//! One suite core for `check` (which bare `spock` runs) and `prove` (RFD0021).

pub(crate) mod assess;
pub(crate) mod budget;
pub(crate) mod load;
pub(crate) mod report;
pub(crate) mod run;
pub(crate) mod select;

use std::{
    io::{self, Write},
    path::PathBuf,
    process::ExitCode,
    time::Instant,
};

use assess::{Grading, Verdict};
use budget::WorkerBudget;
use report::{Output, Presentation, Reporter};
use run::{CacheSettings, CaseRun, Engine, RunConfig};

/// Selection, grading, parallelism and presentation are the same for all suite commands.
#[derive(clap::Args)]
pub(crate) struct SuiteArgs {
    /// `.spock` files or directories to search recursively [default: ./spec].
    pub(crate) paths: Vec<PathBuf>,
    /// Run only models with exactly this name, across all selected files.
    #[arg(long, value_name = "NAME")]
    pub(crate) model: Option<String>,
    /// Run only models whose `FILE MODEL` contains SUBSTR.
    #[arg(long, value_name = "SUBSTR")]
    pub(crate) filter: Option<String>,
    /// Total search/solver worker budget across all models [default: $SPOCK_WORKERS, else one per core].
    #[arg(long, value_name = "N", value_parser = clap::value_parser!(u64).range(1..))]
    pub(crate) workers: Option<u64>,
    /// Print one machine-readable report per model, as JSON lines.
    #[arg(long, conflicts_with = "quiet")]
    pub(crate) json: bool,
    /// Print completion dots/E, then unexpected details and the summary. Does not change grading.
    #[arg(long)]
    pub(crate) quiet: bool,
    /// Grade actual outcomes, ignoring `expect` for pass/fail and exit codes (for debuggers/oracles).
    #[arg(long, hide = true)]
    pub(crate) ignore_expect: bool,
    /// Check without the answer cache. Compiled GPU kernels are still reused.
    #[arg(long)]
    pub(crate) no_cache: bool,
    /// Keep the cache in DIR [default: $SPOCK_CACHE_DIR, else the user's cache directory].
    #[arg(long, value_name = "DIR")]
    pub(crate) cache_dir: Option<PathBuf>,
    /// Resolve every `use` from DIR (also select DIR when no paths are given).
    /// Otherwise use the containing spec root, else entry directory.
    #[arg(long, value_name = "DIR")]
    pub(crate) root: Option<PathBuf>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum CommandKind {
    Check,
    Prove,
}

/// Discover, run, assess and report the selected suite, regardless of the command spelling.
pub(crate) fn execute(args: SuiteArgs, engine: Engine, command: CommandKind) -> ExitCode {
    let start = Instant::now();
    let paths = selection_paths(args.paths, args.root.as_deref());
    let selection = select::Selection {
        paths,
        root: args.root.clone(),
        model: args.model,
        filter: args.filter,
    };
    let color = !args.json && crate::in_color(&io::stdout());
    let cases = match select::select(&selection, color) {
        Ok(cases) => cases,
        Err(error) => {
            write_stderr_error(args.json, &error.to_string());
            return ExitCode::from(crate::SPEC_ERROR);
        }
    };
    let grading = if args.ignore_expect { Grading::ActualOutcomes } else { Grading::Expectations };
    let output = match (args.json, args.quiet) {
        (true, _) => Output::JsonLines,
        (_, true) => Output::Quiet,
        _ => Output::Full,
    };
    let reporter =
        Reporter::new(Presentation { output, grading, proof: command == CommandKind::Prove });
    let budget = match WorkerBudget::from_flag(args.workers) {
        Ok(budget) => budget,
        Err(error) => {
            write_stderr_error(args.json, &error.to_string());
            return ExitCode::from(crate::SPEC_ERROR);
        }
    };
    let config = RunConfig {
        engine,
        cache: CacheSettings { enabled: !args.no_cache, dir: args.cache_dir },
        budget,
        color,
        // The suite's model-scoped observer owns progress; engine stdout/stderr mustn't
        // interleave with a completion block or quiet line.
        engine_progress: false,
        root: args.root,
    };
    let result = reporter.watch(|| run::run(&cases, &config, &reporter));
    let runs = &result.runs;
    for error in &result.infrastructure_errors {
        write_stderr_error(args.json, error);
    }
    if let Err(error) = reporter.finish(&cases, runs, start.elapsed().as_secs_f64()) {
        write_stderr_error(args.json, &format!("couldn't write suite report: {error}"));
        return ExitCode::from(crate::SPEC_ERROR);
    }
    if result.infrastructure_errors.is_empty() {
        ExitCode::from(exit_code(runs, grading))
    } else {
        ExitCode::from(crate::SPEC_ERROR)
    }
}

/// Default check/prove: source/checker errors first, unexpected semantic answers next, then
/// unknown/incomplete work. Raw mode uses actual exits: 150 first, otherwise first failure in discovery order.
fn exit_code(runs: &[CaseRun], grading: Grading) -> u8 {
    let grades: Vec<_> = runs.iter().map(|run| run.actual.assess()).collect();
    // A suite of only trace models did no verification, including on cloud
    // workers where the process exit is the caller's success signal.
    if grades.iter().all(|grade| grade.verdict == Verdict::Skipped) {
        return 15;
    }
    if grading == Grading::ActualOutcomes {
        if grades.iter().any(|grade| grade.raw_exit == crate::SPEC_ERROR) {
            return crate::SPEC_ERROR;
        }
        return grades.iter().find(|grade| grade.raw_exit != 0).map_or(0, |grade| grade.raw_exit);
    }
    if grades.iter().any(|grade| grade.verdict == Verdict::Error) {
        return crate::SPEC_ERROR;
    }
    if grades.iter().any(|grade| grade.verdict == Verdict::Mismatch) {
        return 1;
    }
    if grades.iter().any(|grade| grade.verdict == Verdict::Incomplete) {
        return 15;
    }
    0
}

fn write_stderr_error(json: bool, message: &str) {
    let mut err = io::stderr().lock();
    if json {
        let _ = writeln!(err, "{}", crate::json_stderr_error(message));
    } else {
        let _ = writeln!(err, "error: {message}");
    }
}

/// An explicit root without paths is itself the suite directory; there is no search fallback.
fn selection_paths(paths: Vec<PathBuf>, root: Option<&std::path::Path>) -> Vec<PathBuf> {
    if paths.is_empty() {
        root.map(|root| vec![root.to_path_buf()]).unwrap_or_default()
    } else {
        paths
    }
}

/// `--ir` is inspection, not a check: select the same suite and lower it without executing.
pub(crate) fn inspect(args: SuiteArgs, allow_abstract: bool) -> ExitCode {
    let paths = selection_paths(args.paths, args.root.as_deref());
    let selection = select::Selection {
        paths,
        root: args.root.clone(),
        model: args.model,
        filter: args.filter,
    };
    let cases = match select::select(&selection, crate::in_color(&io::stderr())) {
        Ok(cases) => cases,
        Err(error) => {
            let _ = writeln!(io::stderr().lock(), "error: {error}");
            return ExitCode::from(crate::SPEC_ERROR);
        }
    };
    let binding =
        if allow_abstract { load::Binding::AllowAbstract } else { load::Binding::Concrete };
    let mut failed = false;
    for case in &cases {
        let result = match &case.subject {
            select::Subject::File(problem) => Err(problem.clone()),
            select::Subject::Model(model) => load::load(
                case,
                model,
                binding,
                args.root.as_deref(),
                crate::in_color(&io::stderr()),
            ),
        };
        let write = match result {
            Ok(loaded) => write_capped_ir(&mut io::stdout().lock(), &loaded.program),
            Err(problem) => {
                failed = true;
                write!(io::stderr().lock(), "{}", problem.detail)
            }
        };
        if write.is_err() {
            failed = true;
        }
    }
    if failed { ExitCode::from(crate::SPEC_ERROR) } else { ExitCode::SUCCESS }
}

/// Writes `{program:#?}` while capping per-line leading indentation so deeply nested IR trees do
/// not blow up into O(n^2) whitespace output (issue #9).
fn write_capped_ir(out: &mut dyn io::Write, program: &spock_ir::Program) -> io::Result<()> {
    use std::fmt::Write as _;

    struct Capped<'a> {
        out: &'a mut dyn io::Write,
        at_line_start: bool,
        indent_emitted: usize,
        err: Option<io::Error>,
    }

    const MAX_INDENT: usize = 32;

    impl std::fmt::Write for Capped<'_> {
        fn write_str(&mut self, s: &str) -> std::fmt::Result {
            if self.err.is_some() {
                return Err(std::fmt::Error);
            }
            for chunk in s.split_inclusive('\n') {
                let mut rest = chunk;
                if self.at_line_start {
                    let spaces = rest.bytes().take_while(|&b| b == b' ').count();
                    let keep = spaces.min(MAX_INDENT.saturating_sub(self.indent_emitted));
                    if keep > 0
                        && let Err(e) = self.out.write_all(&rest.as_bytes()[..keep])
                    {
                        self.err = Some(e);
                        return Err(std::fmt::Error);
                    }
                    self.indent_emitted += keep;
                    rest = &rest[spaces..];
                    if !rest.is_empty() {
                        self.at_line_start = false;
                    }
                }
                if !rest.is_empty() {
                    if let Err(e) = self.out.write_all(rest.as_bytes()) {
                        self.err = Some(e);
                        return Err(std::fmt::Error);
                    }
                    if rest.ends_with('\n') {
                        self.at_line_start = true;
                        self.indent_emitted = 0;
                    }
                }
            }
            Ok(())
        }
    }

    let mut w = Capped { out, at_line_start: true, indent_emitted: 0, err: None };
    let _ = writeln!(w, "{program:#?}");
    match w.err {
        Some(e) => Err(e),
        None => Ok(()),
    }
}
