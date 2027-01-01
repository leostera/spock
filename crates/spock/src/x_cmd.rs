//! `spock x`: hidden developer and diagnostic utilities.
//!
//! Keeps compiler-internal and schema/debug tools out of the primary `spock --help` surface
//! while keeping them a single command away for contributors, oracles, and power users.

use std::{process::ExitCode, time::Duration};

use crate::{
    fuzz,
    prove::SolverArg,
    suite::{
        self, CommandKind, SuiteArgs,
        run::{Engine, ProofSettings, SymbolicSettings},
    },
    types_cmd,
};

#[derive(clap::Args)]
pub struct XArgs {
    #[command(subcommand)]
    cmd: XCmd,
}

#[derive(clap::Subcommand)]
enum XCmd {
    /// Print the lowered IR of the selected models instead of checking them.
    Ir {
        #[command(flatten)]
        suite: SuiteArgs,
        /// Lower with abstract/symbolic bindings (as `--symbolic` / `prove` use).
        #[arg(long)]
        symbolic: bool,
    },
    /// Emit TypeScript types for the JSON trace of a `.spock` model.
    Types(types_cmd::TypesArgs),
    /// Print the SMT-LIB2 transcript for selected models (inductive proof or bounded `--symbolic`).
    DumpSmt {
        #[command(flatten)]
        suite: SuiteArgs,
        /// Dump bounded symbolic SMT-LIB2 instead of inductive proof obligations.
        #[arg(long)]
        symbolic: bool,
        /// Maximum step depth for `--symbolic`.
        #[arg(long, value_name = "N", default_value_t = 10)]
        depth: usize,
        /// SMT solver (`native`, `z3`, or `cvc5`).
        #[arg(long, value_enum, default_value_t = SolverArg::Native)]
        solver: SolverArg,
        /// Per-query solver timeout in seconds.
        #[arg(long, value_name = "SECS", default_value_t = 10)]
        timeout: u64,
    },
    /// Show host RAM, available memory, safety reserve, and current process footprint.
    Memory {
        /// Emit machine-readable JSON.
        #[arg(long)]
        json: bool,
    },
    /// Run the built-in deterministic WASI sandbox host (`spock test` `runtime = wasm`).
    DstWasm {
        /// Arguments forwarded directly to the deterministic WASI host.
        #[arg(trailing_var_arg = true, allow_hyphen_values = true)]
        args: Vec<String>,
    },
    /// Differential fuzzer: cross-check JIT vs VM, 1w vs Nw, exact vs COI+POR, GPU, and SMT.
    Fuzz(fuzz::FuzzArgs),
}

pub fn run(args: XArgs) -> ExitCode {
    match args.cmd {
        XCmd::Ir { suite, symbolic } => suite::inspect(suite, symbolic),
        XCmd::Types(types_args) => types_cmd::run(types_args),
        XCmd::DumpSmt { suite, symbolic, depth, solver, timeout } => {
            let timeout = Duration::from_secs(timeout);
            if symbolic {
                let engine = Engine::Symbolic(SymbolicSettings {
                    solver: solver.into(),
                    depth,
                    timeout,
                    dump_smt: true,
                });
                suite::execute(suite, engine, CommandKind::Check)
            } else {
                let engine = Engine::Proof(ProofSettings {
                    solver: solver.into(),
                    timeout,
                    dump_smt: true,
                    ..ProofSettings::default()
                });
                suite::execute(suite, engine, CommandKind::Prove)
            }
        }
        XCmd::Memory { json } => run_memory(json),
        XCmd::DstWasm { args } => match crate::dst_wasm::run(args) {
            Ok(()) => ExitCode::SUCCESS,
            Err(err) => {
                eprintln!("spock dst-wasm: {err:#}");
                ExitCode::FAILURE
            }
        },
        XCmd::Fuzz(args) => fuzz::run(args),
    }
}

fn run_memory(as_json: bool) -> ExitCode {
    let snap = spock_engine::memory::Snapshot::current();
    let budget = spock_engine::memory::Budget::from_max(None);
    if as_json {
        let val = serde_json::json!({
            "total_bytes": snap.map(|s| s.total_bytes),
            "available_bytes": snap.map(|s| s.available_bytes),
            "process_bytes": snap.map(|s| s.process_bytes),
            "min_free_reserve_bytes": budget.min_free_bytes,
            "env_max_memory_bytes": budget.max_bytes,
        });
        println!("{val}");
        return ExitCode::SUCCESS;
    }
    match snap {
        Some(s) => {
            let gib = |b: u64| (b as f64) / (1024.0 * 1024.0 * 1024.0);
            let mib = |b: u64| (b as f64) / (1024.0 * 1024.0);
            println!("host total:      {:.2} GiB", gib(s.total_bytes));
            println!("host available:  {:.2} GiB", gib(s.available_bytes));
            println!("safety reserve:  {:.2} GiB", gib(budget.min_free_bytes));
            println!("process footpr.: {:.2} MiB", mib(s.process_bytes));
            if let Some(max) = budget.max_bytes {
                println!("configured cap:  {:.2} GiB", gib(max));
            }
        }
        None => println!("memory probing unavailable on this platform"),
    }
    ExitCode::SUCCESS
}
