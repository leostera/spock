//! Optional filesystem read/probe observer for dependency-tracked file migration.

use std::path::Path;

/// Observes every filesystem read and missing-path probe performed during file-based TLA+
/// (`.tla` + `.cfg`) or Quint (`.qnt`) migration.
///
/// Decoupled from any caching crate: callers implement this trait to hash read contents and record
/// negative resolution probes on the fly.
pub trait MigrateObserver {
    /// Called after a file (root spec, `.cfg`, `EXTENDS`/`INSTANCE` module, or Quint import)
    /// is read from disk with its exact UTF-8 contents.
    fn on_file_read(&mut self, path: &Path, content: &str);

    /// Called when a candidate path is probed during module or `.cfg` resolution and does not
    /// exist (creating a file at this path could shadow the resolved target).
    fn on_missing_probe(&mut self, path: &Path);

    /// Called when an optional filesystem probe hits a non-fatal, non-`NotFound` I/O error
    /// (such as permission denied), signaling that recorded dependencies may be incomplete.
    fn on_incomplete_observation(&mut self) {}
}
