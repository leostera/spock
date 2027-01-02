//! Proving an inductive invariant from Rust with `spock_smt::prove`.
//!
//! Run with:
//!
//! ```console
//! cargo run -p spock_smt --example induction
//! ```
//!
//! The model keeps a high-water mark `matched` that starts at 3 and, on every step, takes
//! `max(matched, ack)` for an `ack` chosen from `0..2048`. The invariant `matched >= 3` is
//! proved by induction:
//!
//! - base case: `Init => matched >= 3` (`3 >= 3`);
//! - step: `matched >= 3 /\ Next => matched' >= 3` (`max(matched, ack) >= matched >= 3`).
//!
//! The example runs three models through [`spock_smt::prove`] and prints how to tell a
//! proof ([`ProveOutcome::Proved`]), a counterexample to induction
//! ([`ProveOutcome::Failed`]) and an inconclusive result ([`ProveOutcome::Unknown`]) apart.

use spock_smt::{DecodedState, ObligationKind, ProveOptions, ProveOutcome, Solver, prove};

/// The high-water-mark protocol. Each model below picks its own `next` and invariants.
const SOURCE: &str = r#"
fn max(a: Int, b: Int) -> Int {
    if a > b { a } else { b }
}

struct State {
    matched: Int,
}

impl State {
    action init() -> State {
        State { matched: 3 }
    }

    // Each step chooses an ACK in 0..2048 and keeps the highest seen so far.
    action step(self) -> State {
        any ack in 0..2048 {
            State { matched: max(self.matched, ack) }
        }
    }

    // A lossy update: the latest ACK replaces `matched` instead of joining it.
    action reset(self) -> State {
        any ack in 0..2048 {
            State { matched: ack }
        }
    }

    fn at_least_three(self) -> Bool {
        self.matched >= 3
    }

    // Nonlinear arithmetic the native solver cannot decide; `x * x >= 0` is true for every
    // integer, but proving it needs reasoning the linear solver does not have.
    fn square_nonnegative(self) -> Bool {
        self.matched * self.matched >= 0
    }
}

// The invariant holds initially and is preserved by `step`, so `prove` returns `Proved`.
model monotone {
    init = State::init;
    next = State::step;
    invariants = [State::at_least_three];
    inductive = [State::at_least_three];
    deadlock = false;
}

// `reset` can take a pre-state with `matched >= 3` to one with `matched = 0`, so the step
// obligation has a counterexample to induction (a CTI): pre `matched = 3`, ack `0`, post
// `matched = 0`.
model lossy {
    init = State::init;
    next = State::reset;
    invariants = [State::at_least_three];
    inductive = [State::at_least_three];
    deadlock = false;
}

// The native solver returns `unknown` on the nonlinear obligation instead of guessing.
model nonlinear {
    init = State::init;
    next = State::step;
    invariants = [State::square_nonnegative];
    inductive = [State::square_nonnegative];
    deadlock = false;
}
"#;

fn options() -> ProveOptions {
    // Pin the built-in solver and skip the on-disk proof cache so the output is the same on
    // every run, whatever `SPOCK_SMT_SOLVER` is set to.
    ProveOptions { solver: Solver::Native, no_cache: true, ..ProveOptions::default() }
}

fn main() {
    for model in ["monotone", "lossy", "nonlinear"] {
        let program = spock_types::load_abstract("induction.spock", SOURCE, Some(model))
            .unwrap_or_else(|diagnostics| panic!("{model} did not load: {diagnostics:#?}"));
        let report = prove(&program, &options());
        println!(
            "{model}: {} (obligations: {}, proved: {}, failed: {}, unknown: {})",
            match &report.outcome {
                ProveOutcome::Proved => "Proved".to_owned(),
                ProveOutcome::Failed { failures } => {
                    format!("Failed with {} counterexample(s) to induction", failures.len())
                }
                ProveOutcome::Unknown { unknowns } => {
                    format!("Unknown for {} obligation(s)", unknowns.len())
                }
                ProveOutcome::Aborted { reason } => format!("Aborted: {reason}"),
                ProveOutcome::Error { message, .. } => format!("Error: {message}"),
            },
            report.obligations,
            report.proved,
            report.failed,
            report.unknown,
        );
        match &report.outcome {
            ProveOutcome::Proved => {}
            ProveOutcome::Failed { failures } => {
                for failure in failures {
                    println!("  {}: {}", kind_name(failure.kind), failure.label);
                    if let Some(pre) = &failure.cti.pre {
                        println!("    pre:  {}", state(&program, pre));
                    }
                    if let Some(post) = &failure.cti.post {
                        println!("    post: {}", state(&program, post));
                    }
                }
            }
            ProveOutcome::Unknown { unknowns } => {
                for unknown in unknowns {
                    println!("  {}: {}", unknown.label, unknown.reason);
                }
            }
            ProveOutcome::Aborted { .. } => {}
            ProveOutcome::Error { .. } => {}
        }
    }
}

/// A decoded state's fields as `name = value` pairs.
fn state(program: &spock_ir::Program, decoded: &DecodedState) -> String {
    let spock_ir::TypeDefKind::Struct(fields) = &program.types[program.state.index()].kind else {
        return format!("{:?}", decoded.fields);
    };
    fields
        .iter()
        .zip(&decoded.fields)
        .map(|(field, value)| format!("{} = {}", field.name, value.show(program)))
        .collect::<Vec<_>>()
        .join(", ")
}

fn kind_name(kind: ObligationKind) -> &'static str {
    match kind {
        ObligationKind::Vacuity => "vacuity",
        ObligationKind::InitType => "init type",
        ObligationKind::InitInductive => "initiation",
        ObligationKind::InitProperty => "initial property",
        ObligationKind::StepType => "step type",
        ObligationKind::StepInductive => "consecution",
        ObligationKind::SafetyInvariant => "safety",
        ObligationKind::StepProperty => "step property",
        ObligationKind::WellDefined => "well-definedness",
    }
}
