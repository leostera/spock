//! Optional filesystem read/probe observer for dependency-tracked file migration.

use std::path::Path;

/// Observes every filesystem read, missing-path probe, and directory listing performed during
/// file-based TLA+ (`.tla` + `.cfg`) or Quint (`.qnt`) migration.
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

    /// Called when a directory is listed during module search, with sorted typed entry names
    /// produced by [`scan_dir_entries`].
    fn on_dir_listing(&mut self, dir: &Path, entries: &[String]);

    /// Called when an optional filesystem probe hits a non-fatal, non-`NotFound` I/O error
    /// (such as permission denied or a non-UTF-8 directory entry), signaling that recorded
    /// dependencies may be incomplete.
    fn on_incomplete_observation(&mut self) {}
}

/// Deterministic, typed entry listing (`"d:<name>"` for directories and symlinks to directories,
/// `"f:<name>"` for other entries) used both when recording directory scans during migration and
/// when re-verifying them from a cache manifest.
pub fn scan_dir_entries(dir: &Path) -> std::io::Result<Vec<String>> {
    let mut items = Vec::new();
    for entry in std::fs::read_dir(dir)? {
        let entry = entry?;
        let name = entry.file_name().into_string().map_err(|_| {
            std::io::Error::new(std::io::ErrorKind::InvalidData, "non-UTF-8 directory entry name")
        })?;
        let path = entry.path();
        let is_dir = path.is_dir();
        let tag = if is_dir { format!("d:{name}") } else { format!("f:{name}") };
        items.push(tag);
    }
    items.sort_unstable();
    Ok(items)
}
