//! Content-addressed on-disk cache for TLA+ (`.tla` + `.cfg`) and Quint (`.qnt`) migrations
//! performed by `spock diff`.
//!
//! Uses `spock_cache` (`CacheDir`, `Store`, `Digest`, `BuildId`) with a **serial content-digest
//! manifest**: every cache hit verifies the exact BLAKE3 content hashes of the root file and all
//! transitively read dependencies, the continued absence of every negative resolution probe
//! (earlier search-dir shadowing), and exact directory listings when directory scans occurred.
//! No mtime/stat shortcut is trusted, eliminating same-second mtime races.
//!
//! Store commits are serialized across threads and processes with an in-process mutex plus a
//! short-lived advisory file lock (`store.lock`) around `CacheDir`'s atomic temp+rename commit.
//! Any corrupt, truncated, or unreadable cache file degrades silently to a cache miss.

use std::{
    collections::{BTreeMap, BTreeSet},
    fs, io,
    path::{Path, PathBuf},
    sync::Mutex,
};

use serde::{Deserialize, Serialize};
use spock_cache::{BuildId, CacheDir, Digest, Generation, Retention, Store};
use spock_migrate::{Diagnostic, MigrateObserver, MigrateOptions, MigrateResult, ast::Span};

use crate::MigrationCacheStatus;

/// On-disk layout version. Bump whenever serialized key/value layout or semantics change.
const FORMAT: &str = "v1";
/// Subdirectory under the spock cache root (`<spock-cache-root>/migrate/v1`).
const SUBDIR: &str = "migrate";
/// Remembered binary digests for [`BuildId::current`].
const BUILDS: &str = "builds";
/// Content-addressed store filename inside `<cache-root>/migrate/v1`.
const STORE: &str = "store";
/// Advisory lock file serializing read-modify-write commits to [`STORE`].
const STORE_LOCK: &str = "store.lock";
/// Retention budget: keeps up to 1,024 generations and 32 MiB of migrated `.spock` outputs.
const RETENTION: Retention = Retention { generations: 1024, max_bytes: 32 << 20 };

static WRITE_LOCK: Mutex<()> = Mutex::new(());

/// Result of a cached or freshly computed migration.
#[derive(Clone, Debug)]
pub(crate) struct MigrationOutcome {
    pub result: Result<MigrateResult, String>,
    pub cache_status: MigrationCacheStatus,
}

/// Returns whether `SPOCK_NO_CACHE` is set to a truthy value.
pub(crate) fn env_no_cache() -> bool {
    matches!(
        std::env::var("SPOCK_NO_CACHE").ok().as_deref(),
        Some("1" | "true" | "TRUE" | "yes" | "YES")
    )
}

/// Default on-disk migration cache root (`<spock-cache-root>/migrate`).
pub fn default_cache_root() -> Option<PathBuf> {
    let base = if let Some(dir) = std::env::var_os("SPOCK_CACHE_DIR") {
        PathBuf::from(dir)
    } else {
        let home = std::env::var_os("HOME").map(PathBuf::from)?;
        if cfg!(target_os = "macos") {
            home.join("Library/Caches/spock")
        } else {
            match std::env::var_os("XDG_CACHE_HOME") {
                Some(dir) => PathBuf::from(dir).join("spock"),
                None => home.join(".cache/spock"),
            }
        }
    };
    Some(base.join(SUBDIR))
}

#[derive(Clone, Copy, Debug, Serialize)]
enum CacheMode {
    Disk,
    Git,
}

#[derive(Clone, Debug, Serialize)]
struct MigrateOptsKey<'a> {
    model_name: Option<&'a str>,
    optimize: bool,
    keep_typeok: bool,
    source_name: Option<&'a str>,
}

impl<'a> From<&'a MigrateOptions> for MigrateOptsKey<'a> {
    fn from(opts: &'a MigrateOptions) -> Self {
        Self {
            model_name: opts.model_name.as_deref(),
            optimize: opts.optimize,
            keep_typeok: opts.keep_typeok,
            source_name: opts.source_name.as_deref(),
        }
    }
}

#[derive(Serialize)]
struct DiskKey<'a> {
    format: &'static str,
    mode: CacheMode,
    build: BuildId,
    path: &'a str,
    root_digest: Digest,
    cfg_path: Option<&'a str>,
    cfg_digest: Option<Digest>,
    opts: MigrateOptsKey<'a>,
}

#[derive(Serialize)]
struct GitKey<'a> {
    format: &'static str,
    mode: CacheMode,
    build: BuildId,
    rev: &'a str,
    rel_path: &'a str,
    content_digest: Digest,
    cfg_digest: Option<Digest>,
    opts: MigrateOptsKey<'a>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
struct FileDigestEntry {
    path: String,
    digest: Digest,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
struct DirListingEntry {
    dir: String,
    entries: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
struct DiskManifest {
    files: Vec<FileDigestEntry>,
    missing_probes: Vec<String>,
    dir_listings: Vec<DirListingEntry>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
struct CachedSpan {
    line: usize,
    col: usize,
    start: usize,
    end: usize,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
struct CachedDiagnostic {
    message: String,
    span: Option<CachedSpan>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
struct CachedOutput {
    code: String,
    formatted: bool,
    typecheck_errors: Vec<String>,
    diagnostics: Vec<CachedDiagnostic>,
    optimizations_applied: Vec<String>,
}

impl From<&MigrateResult> for CachedOutput {
    fn from(res: &MigrateResult) -> Self {
        Self {
            code: res.code.clone(),
            formatted: res.formatted,
            typecheck_errors: res.typecheck_errors.clone(),
            diagnostics: res
                .diagnostics
                .iter()
                .map(|d| CachedDiagnostic {
                    message: d.message.clone(),
                    span: d.span.map(|s| CachedSpan {
                        line: s.line,
                        col: s.col,
                        start: s.start,
                        end: s.end,
                    }),
                })
                .collect(),
            optimizations_applied: res.optimizations_applied.clone(),
        }
    }
}

impl From<CachedOutput> for MigrateResult {
    fn from(cached: CachedOutput) -> Self {
        Self {
            code: cached.code,
            formatted: cached.formatted,
            typecheck_errors: cached.typecheck_errors,
            diagnostics: cached
                .diagnostics
                .into_iter()
                .map(|d| Diagnostic {
                    message: d.message,
                    span: d.span.map(|s| Span {
                        line: s.line,
                        col: s.col,
                        start: s.start,
                        end: s.end,
                    }),
                })
                .collect(),
            optimizations_applied: cached.optimizations_applied,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
struct CachedDiskEntry {
    manifest: DiskManifest,
    output: CachedOutput,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
struct CachedGitEntry {
    output: CachedOutput,
}

fn normalize_path(path: &Path) -> Option<String> {
    if path.as_os_str().is_empty() {
        return None;
    }
    let abs = std::path::absolute(path).ok()?;
    abs.into_os_string().into_string().ok()
}

fn digest_file(path: &Path) -> Option<Digest> {
    let bytes = fs::read(path).ok()?;
    Some(Digest::of_bytes(&bytes))
}

struct DiskIdentity<'a> {
    norm_root: &'a str,
    root_digest: Digest,
    norm_cfg: Option<&'a str>,
    cfg_digest: Option<Digest>,
    opts: &'a MigrateOptions,
}

fn verify_disk_manifest(manifest: &DiskManifest, id: &DiskIdentity<'_>) -> bool {
    for entry in &manifest.files {
        if entry.path == id.norm_root {
            if entry.digest != id.root_digest {
                return false;
            }
            continue;
        }
        if let (Some(cfg_p), Some(cfg_d)) = (id.norm_cfg, id.cfg_digest)
            && entry.path == cfg_p
        {
            if entry.digest != cfg_d {
                return false;
            }
            continue;
        }
        let Some(current) = digest_file(Path::new(&entry.path)) else {
            return false;
        };
        if current != entry.digest {
            return false;
        }
    }

    for missing in &manifest.missing_probes {
        let Err(err) = fs::metadata(missing) else {
            return false;
        };
        if !matches!(err.kind(), io::ErrorKind::NotFound | io::ErrorKind::NotADirectory) {
            return false;
        }
    }

    for listing in &manifest.dir_listings {
        let Ok(current) = spock_migrate::observe::scan_dir_entries(Path::new(&listing.dir)) else {
            return false;
        };
        if current != listing.entries {
            return false;
        }
    }

    true
}

#[derive(Default)]
struct ManifestRecorder {
    files: BTreeMap<String, Digest>,
    missing_probes: BTreeSet<String>,
    dir_listings: BTreeMap<String, Vec<String>>,
    incomplete: bool,
}

impl ManifestRecorder {
    fn into_manifest(self) -> DiskManifest {
        DiskManifest {
            files: self
                .files
                .into_iter()
                .map(|(path, digest)| FileDigestEntry { path, digest })
                .collect(),
            missing_probes: self.missing_probes.into_iter().collect(),
            dir_listings: self
                .dir_listings
                .into_iter()
                .map(|(dir, entries)| DirListingEntry { dir, entries })
                .collect(),
        }
    }
}

impl MigrateObserver for ManifestRecorder {
    fn on_file_read(&mut self, path: &Path, content: &str) {
        let Some(norm) = normalize_path(path) else {
            self.incomplete = true;
            return;
        };
        if self.missing_probes.contains(&norm) {
            self.incomplete = true;
            return;
        }
        let digest = Digest::of_bytes(content.as_bytes());
        if let Some(prev) = self.files.insert(norm, digest)
            && prev != digest
        {
            self.incomplete = true;
        }
    }

    fn on_missing_probe(&mut self, path: &Path) {
        let Some(norm) = normalize_path(path) else {
            self.incomplete = true;
            return;
        };
        if self.files.contains_key(&norm) {
            self.incomplete = true;
            return;
        }
        self.missing_probes.insert(norm);
    }

    fn on_dir_listing(&mut self, dir: &Path, entries: &[String]) {
        let Some(norm) = normalize_path(dir) else {
            self.incomplete = true;
            return;
        };
        if let Some(prev) = self.dir_listings.insert(norm, entries.to_vec())
            && prev != entries
        {
            self.incomplete = true;
        }
    }

    fn on_incomplete_observation(&mut self) {
        self.incomplete = true;
    }
}

fn acquire_store_lock(dir_path: &Path) -> Option<fs::File> {
    let lock_path = dir_path.join(STORE_LOCK);
    let file = fs::OpenOptions::new()
        .create(true)
        .read(true)
        .write(true)
        .truncate(false)
        .open(lock_path)
        .ok()?;
    file.lock().ok()?;
    Some(file)
}

/// Active migration cache session backed by a `spock_cache::Store` snapshot.
#[derive(Debug)]
pub(crate) struct MigrateCacheSession {
    dir_path: PathBuf,
    dir: CacheDir,
    build: BuildId,
    snapshot: Store,
    pending: Generation,
}

impl MigrateCacheSession {
    fn open(cache_dir: Option<&Path>) -> Option<Self> {
        let root = match cache_dir {
            Some(dir) => dir.join(SUBDIR),
            None => default_cache_root()?,
        };
        let dir_path = root.join(FORMAT);
        let dir = CacheDir::open(&dir_path)?;
        let build = BuildId::current(&dir, BUILDS)?;
        let snapshot: Store = dir.read(STORE).unwrap_or_default();
        Some(Self { dir_path, dir, build, snapshot, pending: Generation::default() })
    }

    #[cfg(test)]
    fn open_with_build(cache_dir: &Path, build: BuildId) -> Option<Self> {
        let dir_path = cache_dir.join(SUBDIR).join(FORMAT);
        let dir = CacheDir::open(&dir_path)?;
        let snapshot: Store = dir.read(STORE).unwrap_or_default();
        Some(Self { dir_path, dir, build, snapshot, pending: Generation::default() })
    }

    fn disk_key(&self, id: &DiskIdentity<'_>) -> Option<Digest> {
        Digest::try_of(&DiskKey {
            format: FORMAT,
            mode: CacheMode::Disk,
            build: self.build,
            path: id.norm_root,
            root_digest: id.root_digest,
            cfg_path: id.norm_cfg,
            cfg_digest: id.cfg_digest,
            opts: MigrateOptsKey::from(id.opts),
        })
    }

    fn lookup_disk(&mut self, id: &DiskIdentity<'_>) -> Option<MigrateResult> {
        let key = self.disk_key(id)?;
        let (bytes, refresh) = self.snapshot.get_with_refresh(&key, RETENTION)?;
        let entry: CachedDiskEntry = postcard::from_bytes(bytes).ok()?;
        if !verify_disk_manifest(&entry.manifest, id) {
            return None;
        }
        if refresh {
            self.pending.used.push(key);
        }
        Some(entry.output.into())
    }

    fn store_disk(
        &mut self,
        id: &DiskIdentity<'_>,
        manifest: DiskManifest,
        result: &MigrateResult,
    ) {
        let Some(key) = self.disk_key(id) else {
            return;
        };
        let entry = CachedDiskEntry { manifest, output: CachedOutput::from(result) };
        let Ok(bytes) = postcard::to_stdvec(&entry) else {
            return;
        };
        let boxed: Box<[u8]> = bytes.into_boxed_slice();
        self.snapshot
            .commit(&Generation { used: Vec::new(), added: vec![(key, boxed.clone())] }, RETENTION);
        self.pending.added.push((key, boxed));
    }

    fn migrate_file(
        &mut self,
        path: &Path,
        cfg_path: Option<&Path>,
        opts: &MigrateOptions,
    ) -> MigrationOutcome {
        let is_qnt = path
            .extension()
            .and_then(|e| e.to_str())
            .is_some_and(|e| e.eq_ignore_ascii_case("qnt"));
        let effective_cfg = if is_qnt { None } else { cfg_path };

        let norm_root = normalize_path(path);
        let norm_cfg = effective_cfg.map(normalize_path);

        if let Some(root_str) = norm_root.as_deref()
            && let Some(root_digest) = digest_file(path)
        {
            let (cfg_ok, cfg_str, cfg_digest) = match (effective_cfg, &norm_cfg) {
                (None, _) => (true, None, None),
                (Some(cp), Some(Some(cs))) => match digest_file(cp) {
                    Some(cd) => (true, Some(cs.as_str()), Some(cd)),
                    None => (false, None, None),
                },
                (Some(_), _) => (false, None, None),
            };
            if cfg_ok {
                let id = DiskIdentity {
                    norm_root: root_str,
                    root_digest,
                    norm_cfg: cfg_str,
                    cfg_digest,
                    opts,
                };
                if let Some(hit) = self.lookup_disk(&id) {
                    return MigrationOutcome {
                        result: Ok(hit),
                        cache_status: MigrationCacheStatus::Hit,
                    };
                }
            }
        }

        let mut recorder = ManifestRecorder::default();
        let result = spock_migrate::migrate_file_with_observer(path, cfg_path, opts, &mut recorder);
        if let Ok(res) = &result
            && !recorder.incomplete
            && let Some(root_str) = norm_root.as_deref()
            && let Some(actual_root_digest) = recorder.files.get(root_str).copied()
        {
            let (cfg_ok, cfg_str, actual_cfg_digest) = match &norm_cfg {
                None => (true, None, None),
                Some(Some(cs)) => match recorder.files.get(cs).copied() {
                    Some(cd) => (true, Some(cs.as_str()), Some(cd)),
                    None => (false, None, None),
                },
                Some(None) => (false, None, None),
            };
            if cfg_ok {
                let manifest = recorder.into_manifest();
                let id = DiskIdentity {
                    norm_root: root_str,
                    root_digest: actual_root_digest,
                    norm_cfg: cfg_str,
                    cfg_digest: actual_cfg_digest,
                    opts,
                };
                self.store_disk(&id, manifest, res);
            }
        }

        MigrationOutcome { result, cache_status: MigrationCacheStatus::Miss }
    }

    fn migrate_git_tla(
        &mut self,
        rev: &str,
        rel_path: &str,
        content: &str,
        cfg_content: Option<&str>,
        opts: &MigrateOptions,
    ) -> MigrationOutcome {
        let content_digest = Digest::of_bytes(content.as_bytes());
        let cfg_digest = cfg_content.map(|s| Digest::of_bytes(s.as_bytes()));
        let key = Digest::try_of(&GitKey {
            format: FORMAT,
            mode: CacheMode::Git,
            build: self.build,
            rev,
            rel_path,
            content_digest,
            cfg_digest,
            opts: MigrateOptsKey::from(opts),
        });

        if let Some(k) = key
            && let Some((bytes, refresh)) = self.snapshot.get_with_refresh(&k, RETENTION)
            && let Ok(entry) = postcard::from_bytes::<CachedGitEntry>(bytes)
        {
            if refresh {
                self.pending.used.push(k);
            }
            return MigrationOutcome {
                result: Ok(entry.output.into()),
                cache_status: MigrationCacheStatus::Hit,
            };
        }

        let result = spock_migrate::migrate_str(content, cfg_content, opts);
        if let (Ok(res), Some(k)) = (&result, key) {
            let entry = CachedGitEntry { output: CachedOutput::from(res) };
            if let Ok(bytes) = postcard::to_stdvec(&entry) {
                let boxed: Box<[u8]> = bytes.into_boxed_slice();
                self.snapshot.commit(
                    &Generation { used: Vec::new(), added: vec![(k, boxed.clone())] },
                    RETENTION,
                );
                self.pending.added.push((k, boxed));
            }
        }

        MigrationOutcome { result, cache_status: MigrationCacheStatus::Miss }
    }

    fn commit(&mut self) {
        if self.pending.is_empty() {
            return;
        }
        let generation = std::mem::take(&mut self.pending);
        let _in_proc = WRITE_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        let Some(_file_lock) = acquire_store_lock(&self.dir_path) else {
            return;
        };
        let mut store: Store = self.dir.read(STORE).unwrap_or_default();
        if store.commit(&generation, RETENTION) {
            self.dir.write(STORE, &store);
        }
    }
}

impl Drop for MigrateCacheSession {
    fn drop(&mut self) {
        self.commit();
    }
}

/// Lazily initialized migration cache session so `.spock <-> .spock` diffs pay zero cache setup
/// cost (no `BuildId` lookup, no `CacheDir` creation, no `Store` read).
#[derive(Debug)]
pub(crate) struct LazyMigrateCache {
    disabled: bool,
    cache_dir: Option<PathBuf>,
    initialized: bool,
    session: Option<MigrateCacheSession>,
}

impl LazyMigrateCache {
    pub(crate) fn new(no_cache: bool, cache_dir: Option<&Path>) -> Self {
        Self {
            disabled: no_cache || env_no_cache(),
            cache_dir: cache_dir.map(PathBuf::from),
            initialized: false,
            session: None,
        }
    }

    fn session_mut(&mut self) -> Option<&mut MigrateCacheSession> {
        if self.disabled {
            return None;
        }
        if !self.initialized {
            self.initialized = true;
            self.session = MigrateCacheSession::open(self.cache_dir.as_deref());
        }
        self.session.as_mut()
    }

    pub(crate) fn migrate_file(
        &mut self,
        path: &Path,
        cfg_path: Option<&Path>,
        opts: &MigrateOptions,
    ) -> MigrationOutcome {
        if self.disabled {
            return MigrationOutcome {
                result: spock_migrate::migrate_file(path, cfg_path, opts),
                cache_status: MigrationCacheStatus::Bypassed,
            };
        }
        match self.session_mut() {
            Some(sess) => sess.migrate_file(path, cfg_path, opts),
            None => MigrationOutcome {
                result: spock_migrate::migrate_file(path, cfg_path, opts),
                cache_status: MigrationCacheStatus::Miss,
            },
        }
    }

    pub(crate) fn migrate_git_tla(
        &mut self,
        rev: &str,
        rel_path: &str,
        content: &str,
        cfg_content: Option<&str>,
        opts: &MigrateOptions,
    ) -> MigrationOutcome {
        if self.disabled {
            return MigrationOutcome {
                result: spock_migrate::migrate_str(content, cfg_content, opts),
                cache_status: MigrationCacheStatus::Bypassed,
            };
        }
        match self.session_mut() {
            Some(sess) => sess.migrate_git_tla(rev, rel_path, content, cfg_content, opts),
            None => MigrationOutcome {
                result: spock_migrate::migrate_str(content, cfg_content, opts),
                cache_status: MigrationCacheStatus::Miss,
            },
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn different_build_id_misses_migration_cache() {
        let tmp = tempfile::tempdir().expect("tempdir");
        let spec_path = tmp.path().join("Counter.tla");
        let cfg_path = tmp.path().join("Counter.cfg");
        fs::write(
            &spec_path,
            "---- MODULE Counter ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1\n====\n",
        )
        .expect("write tla");
        fs::write(&cfg_path, "INIT Init\nNEXT Next\n").expect("write cfg");

        let opts = MigrateOptions::default();
        let build_a = BuildId::from_digest(Digest::of_bytes(b"build-a"));
        let build_b = BuildId::from_digest(Digest::of_bytes(b"build-b"));

        {
            let mut sess =
                MigrateCacheSession::open_with_build(tmp.path(), build_a).expect("open build a");
            let first = sess.migrate_file(&spec_path, Some(&cfg_path), &opts);
            assert_eq!(first.cache_status, MigrationCacheStatus::Miss);
            assert!(first.result.is_ok());
        }

        // Same build_a -> Hit.
        {
            let mut sess =
                MigrateCacheSession::open_with_build(tmp.path(), build_a).expect("reopen build a");
            let second = sess.migrate_file(&spec_path, Some(&cfg_path), &opts);
            assert_eq!(second.cache_status, MigrationCacheStatus::Hit);
            assert!(second.result.is_ok());
        }

        // Different build_b -> Miss!
        {
            let mut sess =
                MigrateCacheSession::open_with_build(tmp.path(), build_b).expect("open build b");
            let third = sess.migrate_file(&spec_path, Some(&cfg_path), &opts);
            assert_eq!(third.cache_status, MigrationCacheStatus::Miss);
            assert!(third.result.is_ok());
        }
    }

    #[test]
    fn disk_and_git_modes_are_isolated_in_cache_store() {
        let tmp = tempfile::tempdir().expect("tempdir");
        let spec_path = tmp.path().join("Counter.tla");
        let src = "---- MODULE Counter ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1\n====\n";
        let cfg = "INIT Init\nNEXT Next\n";
        fs::write(&spec_path, src).expect("write tla");
        let cfg_path = tmp.path().join("Counter.cfg");
        fs::write(&cfg_path, cfg).expect("write cfg");

        let opts = MigrateOptions::default();
        let build = BuildId::from_digest(Digest::of_bytes(b"build-same"));

        {
            let mut sess = MigrateCacheSession::open_with_build(tmp.path(), build).expect("open");
            let disk = sess.migrate_file(&spec_path, Some(&cfg_path), &opts);
            assert_eq!(disk.cache_status, MigrationCacheStatus::Miss);
            // Git mode for same content must NOT hit the Disk entry.
            let git = sess.migrate_git_tla("HEAD", "Counter.tla", src, Some(cfg), &opts);
            assert_eq!(git.cache_status, MigrationCacheStatus::Miss);
        }

        // Second session hits both independently.
        {
            let mut sess = MigrateCacheSession::open_with_build(tmp.path(), build).expect("reopen");
            let disk = sess.migrate_file(&spec_path, Some(&cfg_path), &opts);
            assert_eq!(disk.cache_status, MigrationCacheStatus::Hit);
            let git = sess.migrate_git_tla("HEAD", "Counter.tla", src, Some(cfg), &opts);
            assert_eq!(git.cache_status, MigrationCacheStatus::Hit);
        }
    }
}
