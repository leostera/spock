//! `spock migrate`: bidirectional specification migration:
//! - TLA+ (`.tla` + `.cfg`) or Quint (`.qnt`) -> statically typed Spock (`.spock`)
//! - Spock (`.spock`) -> TLA+ (`.tla` + `.cfg`) or Quint (`.qnt`)

mod recording_verdict;

use std::path::PathBuf;
use std::process::ExitCode;

use spock_migrate::{ExportOptions, ExportTarget, MigrateOptions, export_spock_file, migrate_file};

#[derive(clap::ValueEnum, Clone, Copy, Debug, PartialEq, Eq)]
pub enum MigrateTargetArg {
    /// Emit statically typed Spock (`.spock`) from `.tla` or `.qnt`.
    Spock,
    /// Export a `.spock` model to TLA+ (`.tla` + TLC `.cfg`).
    Tla,
    /// Export a `.spock` model to Quint (`.qnt`).
    Quint,
}

#[derive(clap::Args)]
pub struct MigrateArgs {
    /// Path to the input `.tla`, `.qnt`, or `.spock` specification file.
    pub input: PathBuf,
    /// Optional path to the `.cfg` file (for `.tla` inputs; defaults to `<input>.cfg` if present).
    pub cfg: Option<PathBuf>,
    /// Target format (`spock`, `tla`, or `quint`). Inferred from input / `-o` extension when omitted.
    #[arg(long, value_enum)]
    pub to: Option<MigrateTargetArg>,
    /// Write migrated output to this file instead of stdout (for `--to tla`, also writes `<stem>.cfg`).
    #[arg(short, long, value_name = "FILE")]
    pub output: Option<PathBuf>,
    /// Optional path to write the TLC `.cfg` file when exporting `.spock` -> TLA+.
    #[arg(long, value_name = "FILE")]
    pub cfg_output: Option<PathBuf>,
    /// Model name (generated model name for TLA+/Quint->Spock, or selected model for Spock->TLA+/Quint).
    #[arg(long, value_name = "NAME")]
    pub model: Option<String>,
    /// Disable Spock-specific optimizations when migrating into Spock (keep raw 1:1 translation).
    #[arg(long)]
    pub no_opt: bool,
    /// Keep `TypeOK` in `invariants = [...]` even when statically enforced by `State` types.
    #[arg(long)]
    pub keep_typeok: bool,
    /// Migrate and verify a completed TraceKit recording in memory. Asserts the file is final;
    /// no generated model or event contents are written. Requires a TLA+ input and its config.
    #[arg(long, value_name="NDJSON", conflicts_with_all=["output","cfg_output","model","no_opt","keep_typeok"])]
    pub completed_recording: Option<PathBuf>,
    /// Emit machine-readable JSON report.
    #[arg(long)]
    pub json: bool,
}

pub fn run(args: MigrateArgs) -> ExitCode {
    let input_ext = args.input.extension().and_then(|e| e.to_str()).unwrap_or("");
    let output_ext =
        args.output.as_ref().and_then(|p| p.extension()).and_then(|e| e.to_str()).unwrap_or("");

    let target = match args.to {
        Some(t) => t,
        None if input_ext.eq_ignore_ascii_case("spock") => {
            if output_ext.eq_ignore_ascii_case("qnt") {
                MigrateTargetArg::Quint
            } else {
                MigrateTargetArg::Tla
            }
        }
        None => MigrateTargetArg::Spock,
    };

    if let Some(recording) = &args.completed_recording {
        if !input_ext.eq_ignore_ascii_case("tla") || target != MigrateTargetArg::Spock {
            eprintln!("error: --completed-recording requires a TLA+ input and Spock target");
            return ExitCode::FAILURE;
        }
        return run_recording(&args, recording);
    }

    if input_ext.eq_ignore_ascii_case("spock") {
        let export_target = match target {
            MigrateTargetArg::Tla => ExportTarget::Tla,
            MigrateTargetArg::Quint => ExportTarget::Quint,
            MigrateTargetArg::Spock => {
                eprintln!("error: input is already `.spock`; pass `--to tla` or `--to quint`");
                return ExitCode::FAILURE;
            }
        };
        return run_export(args, export_target);
    }

    if target != MigrateTargetArg::Spock {
        eprintln!(
            "error: `--to {:?}` requires a `.spock` input file (got `{}`)",
            target,
            args.input.display()
        );
        return ExitCode::FAILURE;
    }

    run_import(args)
}

fn run_export(args: MigrateArgs, target: ExportTarget) -> ExitCode {
    let module_name =
        args.output.as_ref().and_then(|p| p.file_stem()).and_then(|s| s.to_str()).map(String::from);
    let opts = ExportOptions { model: args.model.clone(), module_name };

    let res = match export_spock_file(&args.input, target, &opts) {
        Ok(r) => r,
        Err(err) => {
            eprintln!("error: {err}");
            return ExitCode::FAILURE;
        }
    };

    let mut cfg_written: Option<PathBuf> = None;
    if let Some(out_path) = &args.output {
        if let Err(err) = std::fs::write(out_path, &res.code) {
            eprintln!("error: {}: {err}", out_path.display());
            return ExitCode::FAILURE;
        }
        if let Some(cfg_src) = &res.cfg {
            let cfg_path =
                args.cfg_output.clone().unwrap_or_else(|| out_path.with_extension("cfg"));
            if let Err(err) = std::fs::write(&cfg_path, cfg_src) {
                eprintln!("error: {}: {err}", cfg_path.display());
                return ExitCode::FAILURE;
            }
            cfg_written = Some(cfg_path);
        }
    } else if let Some(cfg_path) = &args.cfg_output
        && let Some(cfg_src) = &res.cfg
    {
        if let Err(err) = std::fs::write(cfg_path, cfg_src) {
            eprintln!("error: {}: {err}", cfg_path.display());
            return ExitCode::FAILURE;
        }
        cfg_written = Some(cfg_path.clone());
    }

    if args.json {
        let payload = serde_json::json!({
            "target": match target { ExportTarget::Tla => "tla", ExportTarget::Quint => "quint" },
            "module": res.module_name,
            "model": res.model_name,
            "warnings": res.warnings,
            "code": res.code,
            "cfg": res.cfg,
            "cfg_path": cfg_written.as_ref().map(|p| p.display().to_string()),
        });
        println!("{}", serde_json::to_string_pretty(&payload).unwrap_or_default());
    } else {
        if args.output.is_none() {
            print!("{}", res.code);
            if let Some(cfg_src) = &res.cfg
                && cfg_written.is_none()
            {
                eprintln!("--- {}.cfg ---\n{cfg_src}", res.module_name);
            }
        }
        if !res.warnings.is_empty() {
            eprintln!("warnings:");
            for w in &res.warnings {
                eprintln!("  - {w}");
            }
        }
        if let Some(out_path) = &args.output {
            match (&cfg_written, target) {
                (Some(cfg_p), ExportTarget::Tla) => {
                    eprintln!(
                        "exported: {} + {} (verify with `tlc -config {} {}`)",
                        out_path.display(),
                        cfg_p.display(),
                        cfg_p.display(),
                        out_path.display(),
                    );
                }
                (_, ExportTarget::Quint) => {
                    eprintln!(
                        "exported: {} (verify with `quint typecheck {}`)",
                        out_path.display(),
                        out_path.display(),
                    );
                }
                _ => {}
            }
        }
    }

    ExitCode::SUCCESS
}

fn run_import(args: MigrateArgs) -> ExitCode {
    let opts = MigrateOptions {
        model_name: args.model.clone(),
        optimize: !args.no_opt,
        keep_typeok: args.keep_typeok,
        source_name: None,
    };

    let res = match migrate_file(&args.input, args.cfg.as_deref(), &opts) {
        Ok(r) => r,
        Err(err) => {
            eprintln!("error: {err}");
            return ExitCode::FAILURE;
        }
    };

    if let Some(out_path) = &args.output {
        if let Err(err) = std::fs::write(out_path, &res.code) {
            eprintln!("error: {}: {err}", out_path.display());
            return ExitCode::FAILURE;
        }
    } else if !args.json {
        print!("{}", res.code);
    }

    let exit_ok = res.typecheck_errors.is_empty();

    if args.json {
        let payload = serde_json::json!({
            "target": "spock",
            "formatted": res.formatted,
            "typecheck_errors": res.typecheck_errors,
            "diagnostics": res.diagnostics.iter().map(|d| d.message.clone()).collect::<Vec<_>>(),
            "optimizations": res.optimizations_applied,
            "code": res.code,
        });
        println!("{}", serde_json::to_string_pretty(&payload).unwrap_or_default());
    } else {
        if !res.optimizations_applied.is_empty() {
            eprintln!("optimizations:");
            for opt in &res.optimizations_applied {
                eprintln!("  - {opt}");
            }
        }
        if !res.diagnostics.is_empty() {
            eprintln!("diagnostics:");
            for d in &res.diagnostics {
                eprintln!("  - {}", d.message);
            }
        }
        if !res.typecheck_errors.is_empty() {
            eprintln!("typecheck errors ({}):", res.typecheck_errors.len());
            for e in &res.typecheck_errors {
                eprintln!("  - {e}");
            }
        } else if let Some(out_path) = &args.output {
            eprintln!(
                "verify: run `spock check {} --exact` to compare exact states and depth against TLC",
                out_path.display()
            );
        } else {
            let suggested = args.input.with_extension("spock");
            eprintln!(
                "verify: write with `-o {}` and run `spock check {} --exact` to compare exact states and depth against TLC",
                suggested.display(),
                suggested.display()
            );
        }
    }

    if exit_ok { ExitCode::SUCCESS } else { ExitCode::FAILURE }
}

fn run_recording(args: &MigrateArgs, recording_path: &std::path::Path) -> ExitCode {
    use recording_verdict::Verdict;

    let recording = match spock_migrate::tracekit::recording::CompletedRecording::read(recording_path)
    {
        Ok(recording) => recording,
        Err(err) => {
            eprintln!("error: {err}");
            return ExitCode::FAILURE;
        }
    };
    let cfg_path = args.cfg.clone().unwrap_or_else(|| args.input.with_extension("cfg"));
    let replay = match spock_migrate::tracekit::prepare(&args.input, &cfg_path, &recording) {
        Ok(replay) => replay,
        Err(err) => {
            eprintln!("error: {err}");
            return ExitCode::FAILURE;
        }
    };
    let count = recording.len();
    let verdict = match recording_verdict::replay(
        &replay.program,
        &replay.cursor,
        &recording,
        &replay.observer,
    ) {
        Ok(verdict) => verdict,
        Err(err) => {
            eprintln!("error: {err}");
            return ExitCode::FAILURE;
        }
    };
    let accepted = verdict == Verdict::Accepted;
    let name = match verdict {
        Verdict::Accepted => "accepted",
        Verdict::Stalled => "stalled",
        Verdict::Violated => "violated",
        Verdict::Incomplete => "incomplete",
    };
    if args.json {
        let payload = serde_json::json!({
            "target": "spock",
            "mode": "completed_recording",
            "accepted": accepted,
            "verdict": name,
            "events": count,
            "recording_sha256": recording.sha256(),
            "source_digest": replay.source_digest,
        });
        println!("{}", serde_json::to_string_pretty(&payload).unwrap_or_default());
    } else if accepted {
        println!(
            "accepted: replayed {count} recorded events (recording sha256 {})",
            recording.sha256()
        );
    } else {
        eprintln!(
            "not accepted: replay verdict {name} after {count} recorded events (recording sha256 {})",
            recording.sha256()
        );
    }
    if accepted { ExitCode::SUCCESS } else { ExitCode::FAILURE }
}
