//! Spock quotes for failed checks and traces, chosen deterministically from the outcome and
//! name so reports and cache entries stay reproducible.

use spock_engine::{Outcome, trace};
use spock_smt::{ObligationKind, ProveOutcome, SymbolicOutcome};

const ASSUMPTION: &[&str] = &[
    "Insufficient facts always invite danger.",
    "Your premise is flawed.",
    "It is illogical to assume what the evidence contradicts.",
];

const DEADLOCK: &[&str] = &[
    "There are always possibilities — except, it seems, from this state.",
    "I fail to see the logic of remaining here indefinitely.",
    "Waiting for a step that cannot occur is most illogical.",
];

const INVARIANT: &[&str] = &[
    "This design is highly illogical.",
    "Highly illogical.",
    "Fascinating. A most unexpected state.",
    "Once you have eliminated the impossible, whatever remains, however improbable, must be the truth.",
    "Logic is the beginning of wisdom, not the end.",
];

const PROPERTY: &[&str] = &[
    "Change is the essential process of all existence.",
    "The needs of the many outweigh the needs of the few.",
    "Live long and prosper — though this behavior does neither.",
    "In critical moments, men sometimes see exactly what they wish to see.",
];

const DIVERGES: &[&str] = &[
    "Highly illogical. The trace departs from the specification.",
    "Speculation is unnecessary when the facts contradict the model.",
    "It is curious how often reality fails to obey a logical specification.",
];

const ERROR: &[&str] = &[
    "Computers make excellent and efficient servants, but I have no wish to serve under them.",
    "Insufficient data does not compute.",
];

const UNKNOWN: &[&str] = &[
    "Insufficient facts always invite danger.",
    "There are always possibilities — the solver merely failed to decide them.",
    "Logic is the beginning of wisdom, not the end.",
];

fn pick(pool: &'static [&'static str], seed: &str) -> String {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for b in seed.bytes() {
        h ^= u64::from(b);
        h = h.wrapping_mul(0x0100_0000_01b3);
    }
    // In u64: as a usize, the hash would lose its high half where a usize is 32 bits, as in
    // wasm, and the quote would differ from the native build's (RFD0011).
    let quote = pool[(h % pool.len() as u64) as usize];
    format!("🖖 \"{quote}\" — Spock\n")
}

/// A Spock quote for a failed check, or `None` when the model holds.
pub fn for_check(model: &str, outcome: &Outcome) -> Option<String> {
    match outcome {
        Outcome::Ok => None,
        Outcome::AssumptionViolated { name } => Some(pick(ASSUMPTION, &format!("{model}:{name}"))),
        Outcome::Deadlock { .. } => Some(pick(DEADLOCK, model)),
        Outcome::ContractViolated { name, .. } | Outcome::InvariantViolated { name, .. } => {
            Some(pick(INVARIANT, &format!("{model}:{name}")))
        }
        Outcome::PropertyViolated { name, .. } | Outcome::TemporalViolated { name, .. } => {
            Some(pick(PROPERTY, &format!("{model}:{name}")))
        }
        Outcome::Error { message, .. } => Some(pick(ERROR, &format!("{model}:{message}"))),
    }
}

/// A Spock quote for a failed trace check, or `None` when a behavior matches.
pub fn for_trace(model: &str, outcome: &trace::Outcome) -> Option<String> {
    match outcome {
        trace::Outcome::Matches { .. } => None,
        trace::Outcome::InvariantViolated { name, .. } => {
            Some(pick(INVARIANT, &format!("{model}:{name}")))
        }
        trace::Outcome::PropertyViolated { name, .. } => {
            Some(pick(PROPERTY, &format!("{model}:{name}")))
        }
        trace::Outcome::Diverges { at, .. } => Some(pick(DIVERGES, &format!("{model}:{at}"))),
        trace::Outcome::Error { message, .. } => Some(pick(ERROR, &format!("{model}:{message}"))),
    }
}

/// A Spock quote for a failed or inconclusive proof, or `None` when proved.
pub fn for_prove(model: &str, outcome: &ProveOutcome) -> Option<String> {
    match outcome {
        ProveOutcome::Proved => None,
        ProveOutcome::Failed { failures } => {
            let first = failures.first()?;
            let pool = match first.kind {
                ObligationKind::Vacuity => ASSUMPTION,
                ObligationKind::WellDefined => ERROR,
                ObligationKind::StepProperty | ObligationKind::InitProperty => PROPERTY,
                _ => INVARIANT,
            };
            Some(pick(pool, &format!("{model}:{}", first.label)))
        }
        ProveOutcome::Unknown { unknowns } => {
            let label = unknowns.first().map(|u| u.label.as_str()).unwrap_or("");
            Some(pick(UNKNOWN, &format!("{model}:{label}")))
        }
        ProveOutcome::Aborted { reason } => {
            Some(pick(UNKNOWN, &format!("{model}:{reason}")))
        }
        ProveOutcome::Error { message, .. } => Some(pick(ERROR, &format!("{model}:{message}"))),
    }
}

/// A Spock quote for a failed or inconclusive symbolic check, or `None` when ok.
pub fn for_symbolic(model: &str, outcome: &SymbolicOutcome) -> Option<String> {
    match outcome {
        SymbolicOutcome::Ok => None,
        SymbolicOutcome::AssumptionViolated { name } => {
            Some(pick(ASSUMPTION, &format!("{model}:{name}")))
        }
        SymbolicOutcome::ContractViolated { name, .. }
        | SymbolicOutcome::InvariantViolated { name, .. } => {
            Some(pick(INVARIANT, &format!("{model}:{name}")))
        }
        SymbolicOutcome::PropertyViolated { name, .. } => {
            Some(pick(PROPERTY, &format!("{model}:{name}")))
        }
        SymbolicOutcome::Unknown { depth, .. } => Some(pick(UNKNOWN, &format!("{model}:{depth}"))),
        SymbolicOutcome::Error { message, .. } => Some(pick(ERROR, &format!("{model}:{message}"))),
    }
}
