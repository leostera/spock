//! SMT-backed bounded symbolic checking and automatic inductive proofs for spock (RFD0009).
//!
//! Translates [`spock_ir::Program`] into typed SMT-LIB2 and checks it with the built-in
//! pure-Rust proof-producing solver (`native` by default, or optional external `z3` / `cvc5`):
//!
//! - [`check_symbolic`]: bounded symbolic model checking up to `depth` steps (Apalache's niche).
//! - [`prove`]: automatic inductive-invariant proofs split per `(action, conjunct)` in parallel,
//!   with decoded two-state counterexamples to induction (TLAPS's common case).
//! - [`prove_with_progress`] and [`triage_failure_ctis_with_progress`]: the same, reporting
//!   typed live progress (phases, the obligation plan, each obligation's outcome, triage depths)
//!   to a caller's observer.

mod abort;
mod cache;
mod cdcl;
mod clock;
mod decode;
mod encode;
mod epr;
mod evidence;
pub(crate) mod native;
mod progress;
mod prove;
mod sexp;
mod solver;
mod source;
mod stack;
mod symbolic;

pub use abort::{AbortReason, CancelToken};
pub use decode::DecodedState;
pub use encode::EncodeError;
pub use evidence::{CtiReachability, ObligationKind};
pub use progress::{
    ObligationId, ObligationOutcome, ObligationPlan, ProofSource, ProveEvent, ProveObserver,
    ProvePhase, TriageEvent, TriageObserver, TriageVerdict,
};
pub use prove::{
    Cti, Failure, ProveOptions, ProveOutcome, ProveReport, UnknownObligation, prove,
    prove_with_progress,
};
pub use solver::Solver;
pub use symbolic::{
    SymbolicOptions, SymbolicOutcome, SymbolicReport, TriageOptions, check_symbolic,
    check_symbolic_with_cache, triage_cti_reachability, triage_failure_ctis,
    triage_failure_ctis_with_progress,
};

/// Executes a raw SMT-LIB2 script on `solver`, returning one `"sat"` / `"unsat"` / `"unknown:..."`
/// verdict per `(check-sat)` or `(check-sat-assuming ...)` command. Used by the Z3/SMT-LIB2
/// differential test suite.
#[doc(hidden)]
pub fn run_smt2_check_sat(
    solver: Solver,
    script: &str,
    timeout: std::time::Duration,
) -> Result<Vec<String>, String> {
    let mut session = solver::Session::start(solver, timeout, false)?;
    let sexps = native::parser::parse_sexps(script)?;
    let mut verdicts = Vec::new();
    let mut buf = String::new();
    for sexp in &sexps {
        let head = sexp.as_list().and_then(|l| l.first()).and_then(native::ast::RawSexp::as_atom);
        match head {
            Some("check-sat") => {
                if !buf.is_empty() {
                    session.send(&buf)?;
                    buf.clear();
                }
                let args = sexp.as_list().map(|l| &l[1..]).unwrap_or(&[]);
                let r = if args.is_empty() {
                    session.check_sat()?
                } else {
                    // Z3 extension: `(check-sat a1 a2 ...)` checks under temporary assumptions.
                    session.send("(push 1)\n")?;
                    for a in args {
                        session.send(&format!("(assert {})\n", format_raw_sexp(a)))?;
                    }
                    let res = session.check_sat()?;
                    session.send("(pop 1)\n")?;
                    res
                };
                verdicts.push(match r {
                    solver::CheckSat::Sat => "sat".to_owned(),
                    solver::CheckSat::Unsat => "unsat".to_owned(),
                    solver::CheckSat::Unknown(msg) => format!("unknown:{msg}"),
                });
            }
            Some("check-sat-assuming") => {
                if !buf.is_empty() {
                    session.send(&buf)?;
                    buf.clear();
                }
                let assumps = sexp
                    .as_list()
                    .and_then(|l| l.get(1))
                    .and_then(native::ast::RawSexp::as_list)
                    .ok_or("check-sat-assuming expects a list of literals")?;
                session.send("(push 1)\n")?;
                for a in assumps {
                    session.send(&format!("(assert {})\n", format_raw_sexp(a)))?;
                }
                let r = session.check_sat()?;
                session.send("(pop 1)\n")?;
                verdicts.push(match r {
                    solver::CheckSat::Sat => "sat".to_owned(),
                    solver::CheckSat::Unsat => "unsat".to_owned(),
                    solver::CheckSat::Unknown(msg) => format!("unknown:{msg}"),
                });
            }
            Some(
                "get-model" | "get-value" | "get-info" | "get-option" | "set-info" | "echo"
                | "exit",
            ) => {}
            _ => {
                buf.push_str(&format_raw_sexp(sexp));
                buf.push('\n');
            }
        }
    }
    Ok(verdicts)
}

fn format_raw_sexp(sexp: &native::ast::RawSexp) -> String {
    match sexp {
        native::ast::RawSexp::Atom(a) => {
            if a.is_empty()
                || a.bytes().any(|b| {
                    matches!(b, b' ' | b'\t' | b'\r' | b'\n' | b'(' | b')' | b';' | b'"' | b'|')
                })
            {
                format!("|{a}|")
            } else {
                a.clone()
            }
        }
        native::ast::RawSexp::Str(s) => format!("\"{}\"", s.replace('"', "\"\"")),
        native::ast::RawSexp::List(items) => {
            let mut out = String::from("(");
            for (i, item) in items.iter().enumerate() {
                if i > 0 {
                    out.push(' ');
                }
                out.push_str(&format_raw_sexp(item));
            }
            out.push(')');
            out
        }
    }
}
