//! Whole-proof deadline and cancellation (issue #123).
//!
//! [`crate::ProveOptions::timeout`] bounds a single obligation. [`CancelToken`] and the
//! deadline in [`crate::ProveOptions`] bound the proof as a whole: when either fires, queued
//! obligations stop starting, running solver queries are cut short, and the report's outcome is
//! [`crate::ProveOutcome::Aborted`] with the typed [`AbortReason`].

use std::sync::{
    Arc,
    atomic::{AtomicBool, Ordering},
};
use std::time::Instant;

use serde::{Deserialize, Serialize};

/// A shareable cancellation handle for a whole proof.
///
/// Clone it to hand a copy to the thread that decides to stop the proof; calling
/// [`CancelToken::cancel`] on any clone interrupts the running proof at its next check (between
/// obligations, or inside a solver query). Two tokens are equal only when they share the same
/// flag.
#[derive(Debug, Clone, Default)]
pub struct CancelToken {
    flag: Arc<AtomicBool>,
}

impl CancelToken {
    /// A fresh, uncancelled token.
    pub fn new() -> Self {
        Self::default()
    }

    /// Requests cancellation of every proof holding a clone of this token.
    pub fn cancel(&self) {
        self.flag.store(true, Ordering::SeqCst);
    }

    /// Whether cancellation has been requested.
    pub fn is_cancelled(&self) -> bool {
        self.flag.load(Ordering::SeqCst)
    }
}

impl PartialEq for CancelToken {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.flag, &other.flag)
    }
}

impl Eq for CancelToken {}

/// Why a whole proof stopped early.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum AbortReason {
    /// The whole-proof deadline in [`crate::ProveOptions::deadline`] passed.
    DeadlineExceeded,
    /// A [`CancelToken`] in [`crate::ProveOptions::cancel`] was cancelled.
    Cancelled,
}

impl std::fmt::Display for AbortReason {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            AbortReason::DeadlineExceeded => "deadline exceeded",
            AbortReason::Cancelled => "cancelled",
        })
    }
}

/// Whether `deadline` has passed. On bare wasm there is no host clock, so a deadline never
/// fires there (the host measures the call, RFD0011).
fn past(deadline: Instant) -> bool {
    #[cfg(all(target_family = "wasm", target_os = "unknown"))]
    {
        let _ = deadline;
        false
    }
    #[cfg(not(all(target_family = "wasm", target_os = "unknown")))]
    {
        Instant::now() >= deadline
    }
}

/// The whole-proof budget, shared by the prover's planning loops and the solver sessions it
/// starts.
#[derive(Debug, Clone, Default)]
pub(crate) struct AbortState {
    deadline: Option<Instant>,
    cancel: Option<CancelToken>,
}

impl AbortState {
    pub(crate) fn new(deadline: Option<Instant>, cancel: Option<CancelToken>) -> Self {
        AbortState { deadline, cancel }
    }

    /// Why the proof should stop now, if it should.
    pub(crate) fn reason(&self) -> Option<AbortReason> {
        if self.cancel.as_ref().is_some_and(CancelToken::is_cancelled) {
            return Some(AbortReason::Cancelled);
        }
        if self.deadline.is_some_and(past) {
            return Some(AbortReason::DeadlineExceeded);
        }
        None
    }

    pub(crate) fn deadline(&self) -> Option<Instant> {
        self.deadline
    }

    pub(crate) fn cancel(&self) -> Option<&CancelToken> {
        self.cancel.as_ref()
    }
}
