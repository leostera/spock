//! `spock-dst-wasm`: Universal deterministic WASI Preview 1 sandbox host for `spock test` (`mode = dst`).
//!
//! Includes 4 deterministic host extensions (all 100% hermetic, zero OS leakage):
//!   1. **Virtual Fault-Injecting POSIX VFS (`vfs.rs`)**: preopened `/` at fd 3, separate
//!      dirty/durable buffers, `fsync`, `spock_dst::vfs_power_loss()`, `spock_dst::vfs_inject_write_err()`.
//!   2. **Virtual Deterministic Network (`net.rs`)**: `spock_dst::net_send`, `net_recv`,
//!      `net_partition`, `net_pending` with seeded `drop`/`reorder`/`duplicate`/`partition`.
//!   3. **Post-Boot WASM Memory Snapshots (`snapshot.rs`)**: boots `_start`/`_initialize` ONCE,
//!      snapshots linear memory + globals + VFS, restores in ~0.1ms per seed for `spock_run(seed, steps)`.
//!   4. **Deterministic Host Crypto & Compression (`crypto.rs`)**: native `crypto_sha256`,
//!      `crypto_hmac_sha256`, `compress_deflate`, `decompress_inflate` in `spock_dst`.

mod crypto;
mod ctl;
mod net;
mod snapshot;
mod sqlite_dev;
mod vfs;
mod warm;
mod wasi_p2;

use std::{
    collections::BTreeMap,
    fs,
    hash::{Hash as _, Hasher as _},
    io::{self, BufRead as _, Write as _},
    path::{Path, PathBuf},
    sync::atomic::{AtomicU64, Ordering},
    time::Instant,
};

use anyhow::{Context as _, Result, bail};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use sha2::{Digest as _, Sha256};
use wasmtime::{
    Caller, Config, Engine, InstancePre, Linker, Module, Store, StoreLimits, StoreLimitsBuilder,
};

use crate::{
    ctl::{CTL_DEV_FD, CTL_DEV_PATH, CtlState, ctl_read, ctl_write},
    net::VirtualNet,
    snapshot::SnapshotRunner,
    sqlite_dev::{SQLITE_DEV_FD, SQLITE_DEV_PATH, SqliteDev},
    vfs::{
        EBADF, EINVAL, EIO, ESUCCESS, FILETYPE_CHARACTER_DEVICE, FILETYPE_DIRECTORY, ROOT_FD,
        VirtualFs,
    },
    warm::{WARM_DEV_FD, WARM_DEV_PATH, WarmCtrl, WarmRunner, warm_read, warm_write},
    wasi_p2::{ComponentRunner, is_wasm_component},
};

const ENOSYS: i32 = 52;

// WASI Preview 1 clock IDs.
const CLOCK_REALTIME: i32 = 0;
const CLOCK_MONOTONIC: i32 = 1;

// WASI Preview 1 subscription event types & flags.
const EVENTTYPE_CLOCK: u8 = 0;
const SUBCLOCKFLAGS_ABSTIME: u16 = 1;

// Fixed deterministic wall-clock epoch: 2025-01-01T00:00:00Z in nanoseconds.
pub(crate) const VIRTUAL_EPOCH_NS: u64 = 1_735_689_600_000_000_000;
pub(crate) const DEFAULT_FUEL_LIMIT: u64 = 50_000_000_000;

const P1_CWASM_CONFIG_TAG: &str =
    "p1:consume_fuel=true,epoch=true,nan_canon=true,relaxed_simd_det=true";

const DEFAULT_MAX_MEMORY_BYTES: usize = 256 * 1024 * 1024;
const DEFAULT_MAX_TABLE_ELEMENTS: usize = 100_000;
const DEFAULT_MAX_INSTANCES: usize = 16;
const DEFAULT_MAX_MEMORIES: usize = 16;
const DEFAULT_MAX_TABLES: usize = 16;

const MAX_IOVS: u32 = 1024;
const MAX_IO_BYTES: usize = 64 * 1024 * 1024;
const MAX_STDIO_BYTES: usize = 16 * 1024 * 1024;
const MAX_POLL_SUBS: u32 = 1024;
const MAX_SNAPSHOT_PAGES: u64 = 4096;

static NEXT_TMP: AtomicU64 = AtomicU64::new(0);

pub(crate) fn build_p1_config() -> Config {
    let mut config = Config::new();
    config.consume_fuel(true);
    config.epoch_interruption(true);
    config.cranelift_nan_canonicalization(true);
    config.relaxed_simd_deterministic(true);
    config
}

pub(crate) fn build_store_limits() -> StoreLimits {
    let max_mem = std::env::var("SPOCK_DST_MAX_MEMORY_BYTES")
        .ok()
        .and_then(|v| v.trim().parse::<usize>().ok())
        .filter(|&n| n > 0)
        .unwrap_or(DEFAULT_MAX_MEMORY_BYTES);
    StoreLimitsBuilder::new()
        .memory_size(max_mem)
        .table_elements(DEFAULT_MAX_TABLE_ELEMENTS)
        .instances(DEFAULT_MAX_INSTANCES)
        .memories(DEFAULT_MAX_MEMORIES)
        .tables(DEFAULT_MAX_TABLES)
        .build()
}

pub(crate) fn configure_p1_store(store: &mut Store<SandboxState>) -> Result<()> {
    store.limiter(|s| &mut s.limits);
    store.set_fuel(DEFAULT_FUEL_LIMIT)?;
    store.set_epoch_deadline(u64::MAX / 2);
    Ok(())
}

pub(crate) fn sha256_hex(bytes: &[u8]) -> String {
    let digest = Sha256::digest(bytes);
    let mut hex = String::with_capacity(digest.len() * 2);
    for b in digest {
        use std::fmt::Write as _;
        let _ = write!(&mut hex, "{b:02x}");
    }
    hex
}

#[cfg(unix)]
fn current_euid() -> u32 {
    unsafe extern "C" {
        fn geteuid() -> u32;
    }
    unsafe { geteuid() }
}

/// Verify that `dir` is a real directory (not a symlink), owned by the current effective UID,
/// and has no group/other permissions (`mode & 0o077 == 0`).
pub(crate) fn verify_secure_cache_dir(dir: &Path) -> bool {
    let Ok(meta) = fs::symlink_metadata(dir) else {
        return false;
    };
    if meta.file_type().is_symlink() || !meta.file_type().is_dir() {
        return false;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt as _;
        if meta.uid() != current_euid() {
            return false;
        }
        if (meta.mode() & 0o077) != 0 {
            return false;
        }
    }
    true
}

/// Verify that a `.cwasm` cache entry is a regular file (not a symlink), owned by the current
/// effective UID, and not group/world-accessible (`mode & 0o077 == 0`).
pub(crate) fn is_secure_cwasm_file(path: &Path) -> bool {
    let Ok(meta) = fs::symlink_metadata(path) else {
        return false;
    };
    if meta.file_type().is_symlink() || !meta.file_type().is_file() {
        return false;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt as _;
        if meta.uid() != current_euid() {
            return false;
        }
        if (meta.mode() & 0o077) != 0 {
            return false;
        }
    }
    true
}

/// Return a verified per-user `0o700` `.cwasm` cache directory, or `None` if verification fails
/// (caller must skip the disk cache and compile in-memory).
pub(crate) fn secure_cwasm_cache_dir() -> Option<PathBuf> {
    let dir = if let Ok(xdg) = std::env::var("XDG_CACHE_HOME")
        && !xdg.trim().is_empty()
    {
        PathBuf::from(xdg.trim()).join("spock").join("dst-wasm-cache")
    } else if let Ok(home) = std::env::var("HOME")
        && !home.trim().is_empty()
    {
        PathBuf::from(home.trim()).join(".cache").join("spock").join("dst-wasm-cache")
    } else {
        #[cfg(unix)]
        {
            std::env::temp_dir().join(format!("spock-dst-wasm-cache-{}", current_euid()))
        }
        #[cfg(not(unix))]
        {
            std::env::temp_dir().join("spock-dst-wasm-cache")
        }
    };

    ensure_secure_cache_dir(&dir).then_some(dir)
}

pub(crate) fn ensure_secure_cache_dir(dir: &Path) -> bool {
    if let Some(parent) = dir.parent()
        && !parent.exists()
        && fs::create_dir_all(parent).is_err()
    {
        return false;
    }
    if fs::symlink_metadata(dir).is_err() {
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt as _;
            let mut builder = fs::DirBuilder::new();
            builder.mode(0o700);
            if builder.create(dir).is_err() {
                // Another thread/process may have created it concurrently; verify below.
            }
        }
        #[cfg(not(unix))]
        {
            let _ = fs::create_dir(dir);
        }
    }
    verify_secure_cache_dir(dir)
}

pub(crate) fn write_cwasm_cache_atomic(dir: &Path, key: &str, bytes: &[u8]) -> Result<()> {
    if !verify_secure_cache_dir(dir) {
        bail!("refusing to write cwasm cache to unverified directory {}", dir.display());
    }
    let seq = NEXT_TMP.fetch_add(1, Ordering::Relaxed);
    let tmp = dir.join(format!("{key}.{}.{seq}.tmp", std::process::id()));
    let cache_file = dir.join(format!("{key}.cwasm"));

    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt as _;
        let mut f = fs::OpenOptions::new().write(true).create_new(true).mode(0o600).open(&tmp)?;
        f.write_all(bytes)?;
        f.flush()?;
    }
    #[cfg(not(unix))]
    {
        fs::write(&tmp, bytes)?;
    }

    if let Err(e) = fs::rename(&tmp, &cache_file) {
        let _ = fs::remove_file(&tmp);
        return Err(e.into());
    }
    Ok(())
}

/// Resolve `SPOCK_CWASM_FILE` ONLY when either:
/// - `SPOCK_CWASM_SHA256` is set and matches `sha256(wasm_bytes)`, OR
/// - `SPOCK_CWASM_SHA256` is unset and `allow_default_match` is `true` (target matches `default_wasm`).
pub(crate) fn resolve_cwasm_env_file(
    wasm_bytes: &[u8],
    allow_default_match: bool,
) -> Option<PathBuf> {
    let cwasm_env = std::env::var("SPOCK_CWASM_FILE").ok()?;
    let cwasm_trimmed = cwasm_env.trim();
    if cwasm_trimmed.is_empty() {
        return None;
    }
    let sha_env = std::env::var("SPOCK_CWASM_SHA256").ok();
    let sha_trimmed = sha_env.as_deref().map(str::trim).filter(|s| !s.is_empty());
    let authorized = match sha_trimmed {
        Some(expected_sha) => sha256_hex(wasm_bytes).eq_ignore_ascii_case(expected_sha),
        None => allow_default_match,
    };
    if !authorized {
        return None;
    }
    let cwasm_path = PathBuf::from(cwasm_trimmed);
    cwasm_path.is_file().then_some(cwasm_path)
}

/// Content-addressed `.cwasm` cache key incorporating the exact `.wasm` bytes,
/// engine configuration tag, wasmtime precompile compatibility hash, host arch/OS,
/// and `spock-dst-wasm` crate version (never relies on filename/size/mtime).
pub(crate) fn cwasm_cache_key(
    engine: &Engine,
    wasm_bytes: &[u8],
    engine_config_tag: &str,
) -> String {
    let mut compat_hasher = std::collections::hash_map::DefaultHasher::new();
    engine.precompile_compatibility_hash().hash(&mut compat_hasher);
    let compat_hash = compat_hasher.finish();

    let mut hasher = Sha256::new();
    hasher.update(b"spock-dst-wasm-cwasm-v3\0");
    hasher.update(env!("CARGO_PKG_VERSION").as_bytes());
    hasher.update(b"\0");
    hasher.update(std::env::consts::ARCH.as_bytes());
    hasher.update(b"\0");
    hasher.update(std::env::consts::OS.as_bytes());
    hasher.update(b"\0");
    hasher.update(engine_config_tag.as_bytes());
    hasher.update(b"\0");
    hasher.update(compat_hash.to_le_bytes());
    hasher.update(b"\0");
    hasher.update(wasm_bytes);
    let digest = hasher.finalize();
    let mut hex = String::with_capacity(digest.len() * 2);
    for b in digest {
        use std::fmt::Write as _;
        let _ = write!(&mut hex, "{b:02x}");
    }
    hex
}

/// Load a pre-compiled `.cwasm` cache (from verified `SPOCK_CWASM_FILE`, or per-user
/// `0o700` content-addressed cache), or compile once with Cranelift and save `.cwasm`.
fn load_or_compile_module(
    engine: &Engine,
    wasm_path: &Path,
    allow_cwasm_env: bool,
) -> Result<(Module, Vec<u8>, bool)> {
    let wasm_bytes =
        fs::read(wasm_path).with_context(|| format!("failed to read {}", wasm_path.display()))?;

    if let Some(cwasm_path) = resolve_cwasm_env_file(&wasm_bytes, allow_cwasm_env) {
        // SAFETY: `.cwasm` was explicitly provided via `SPOCK_CWASM_FILE` and verified against
        // target module identity (`default_wasm` or `SPOCK_CWASM_SHA256`).
        if let Ok(module) = unsafe { Module::deserialize_file(engine, &cwasm_path) } {
            return Ok((module, wasm_bytes, true));
        }
    }

    let key = cwasm_cache_key(engine, &wasm_bytes, P1_CWASM_CONFIG_TAG);
    let cache_dir = secure_cwasm_cache_dir();

    if let Some(ref dir) = cache_dir {
        let cache_file = dir.join(format!("{key}.cwasm"));
        if is_secure_cwasm_file(&cache_file) {
            // SAFETY: cache dir is verified per-user 0o700 non-symlink owned by euid, and file is
            // keyed by SHA-256 of wasm bytes, engine config, target, and wasmtime compat hash.
            if let Ok(module) = unsafe { Module::deserialize_file(engine, &cache_file) } {
                return Ok((module, wasm_bytes, true));
            }
        }
    }

    let module = Module::new(engine, &wasm_bytes)
        .with_context(|| format!("failed to compile {}", wasm_path.display()))?;
    if let Some(ref dir) = cache_dir
        && let Ok(bytes) = module.serialize()
    {
        let _ = write_cwasm_cache_atomic(dir, &key, &bytes);
    }
    Ok((module, wasm_bytes, false))
}

/// SplitMix64 deterministic PRNG — zero OS entropy.
pub(crate) struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    pub(crate) fn new(seed: u64) -> Self {
        Self { state: seed ^ 0x9e37_79b9_7f4a_7c15 }
    }

    pub(crate) fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    pub(crate) fn fill_bytes(&mut self, buf: &mut [u8]) {
        let mut i = 0;
        while i < buf.len() {
            let word = self.next_u64().to_le_bytes();
            let take = (buf.len() - i).min(8);
            buf[i..i + take].copy_from_slice(&word[..take]);
            i += take;
        }
    }
}

/// Custom trap error for clean WASI `proc_exit(code)` or `spock_dst::checkpoint()`.
#[derive(Debug)]
pub(crate) struct WasiExit(pub(crate) i32);

impl std::fmt::Display for WasiExit {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "wasi proc_exit({})", self.0)
    }
}

impl std::error::Error for WasiExit {}

/// Per-seed deterministic sandbox state.
pub(crate) struct SandboxState {
    pub(crate) rng: SplitMix64,
    /// Monotonic virtual time in nanoseconds (starts at 1s so Go runtime never sees 0).
    pub(crate) virtual_ns: u64,
    /// Signed offset applied only to wall clock (`CLOCK_REALTIME`) for NTP skew/backward jumps.
    pub(crate) wall_offset_ns: i64,
    pub(crate) args: Vec<String>,
    pub(crate) envs: Vec<String>,
    pub(crate) stdout: Vec<u8>,
    pub(crate) stderr: Vec<u8>,
    pub(crate) warped_ns: u64,
    pub(crate) random_bytes: u64,
    pub(crate) vfs: VirtualFs,
    pub(crate) net: VirtualNet,
    pub(crate) sqlite_dev: SqliteDev,
    pub(crate) ctl: CtlState,
    pub(crate) warm_ctrl: Option<WarmCtrl>,
    pub(crate) limits: StoreLimits,
}

impl SandboxState {
    pub(crate) fn new(
        seed: u64,
        steps: u64,
        faults: &BTreeMap<String, Value>,
        extra_args: &[String],
        vfs: VirtualFs,
    ) -> Self {
        let mut args = Vec::with_capacity(1 + extra_args.len());
        args.push("spock-dst-wasm".to_owned());
        args.extend(extra_args.iter().cloned());

        let faults_json = serde_json::to_string(faults).unwrap_or_else(|_| "{}".to_owned());
        let envs = vec![
            format!("SPOCK_SEED={seed}"),
            format!("SPOCK_STEPS={steps}"),
            format!("SPOCK_FAULTS={faults_json}"),
            "HOME=/".to_owned(),
            "TMPDIR=/tmp".to_owned(),
        ];

        let virtual_ns = 1_000_000_000u64;
        let sqlite_dev = SqliteDev::new_seeded(seed);
        sqlite_dev.set_wall_ns(VIRTUAL_EPOCH_NS.saturating_add(virtual_ns));

        Self {
            rng: SplitMix64::new(seed),
            // Non-zero deterministic monotonic start (Go's runtime panics if nanotime() == 0).
            virtual_ns,
            wall_offset_ns: 0,
            args,
            envs,
            stdout: Vec::with_capacity(4096),
            stderr: Vec::new(),
            warped_ns: 0,
            random_bytes: 0,
            vfs,
            net: VirtualNet::from_faults(faults),
            sqlite_dev,
            ctl: CtlState::new(),
            warm_ctrl: None,
            limits: build_store_limits(),
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn reset_for_seed(
        &mut self,
        seed: u64,
        steps: u64,
        faults: &BTreeMap<String, Value>,
        extra_args: &[String],
        vfs: VirtualFs,
        virtual_ns: u64,
        wall_offset_ns: i64,
        net: VirtualNet,
    ) {
        self.rng = SplitMix64::new(seed);
        self.virtual_ns = virtual_ns;
        self.wall_offset_ns = wall_offset_ns;
        self.args.clear();
        self.args.push("spock-dst-wasm".to_owned());
        self.args.extend(extra_args.iter().cloned());
        let faults_json = serde_json::to_string(faults).unwrap_or_else(|_| "{}".to_owned());
        self.envs = vec![
            format!("SPOCK_SEED={seed}"),
            format!("SPOCK_STEPS={steps}"),
            format!("SPOCK_FAULTS={faults_json}"),
            "HOME=/".to_owned(),
            "TMPDIR=/tmp".to_owned(),
        ];
        self.stdout.clear();
        self.stderr.clear();
        self.warped_ns = 0;
        self.random_bytes = 0;
        self.vfs = vfs;
        self.net = net;
        self.sqlite_dev = SqliteDev::new_seeded(seed);
        self.sqlite_dev.set_wall_ns(self.wall_now_ns());
        self.ctl = CtlState::new();
    }

    pub(crate) fn wall_now_ns(&self) -> u64 {
        let base = VIRTUAL_EPOCH_NS.saturating_add(self.virtual_ns);
        if self.wall_offset_ns >= 0 {
            base.saturating_add(self.wall_offset_ns as u64)
        } else {
            base.saturating_sub(self.wall_offset_ns.unsigned_abs())
        }
    }

    fn clock_now(&self, clock_id: i32) -> Option<u64> {
        match clock_id {
            CLOCK_REALTIME => Some(self.wall_now_ns()),
            CLOCK_MONOTONIC | 2 | 3 => Some(self.virtual_ns),
            _ => None,
        }
    }
}

fn get_memory(caller: &mut Caller<'_, SandboxState>) -> Result<wasmtime::Memory> {
    caller
        .get_export("memory")
        .and_then(|e| e.into_memory())
        .context("WASM module missing exported `memory`")
}

fn write_u32(mem: &mut [u8], ptr: u32, val: u32) -> Result<()> {
    let start = ptr as usize;
    let end = start.checked_add(4).context("u32 write overflow")?;
    mem.get_mut(start..end).context("u32 write out of bounds")?.copy_from_slice(&val.to_le_bytes());
    Ok(())
}

fn write_u64(mem: &mut [u8], ptr: u32, val: u64) -> Result<()> {
    let start = ptr as usize;
    let end = start.checked_add(8).context("u64 write overflow")?;
    mem.get_mut(start..end).context("u64 write out of bounds")?.copy_from_slice(&val.to_le_bytes());
    Ok(())
}

fn read_u32(mem: &[u8], ptr: u32) -> Result<u32> {
    let start = ptr as usize;
    let end = start.checked_add(4).context("u32 read overflow")?;
    let bytes: [u8; 4] = mem.get(start..end).context("u32 read out of bounds")?.try_into()?;
    Ok(u32::from_le_bytes(bytes))
}

fn read_u64(mem: &[u8], ptr: u32) -> Result<u64> {
    let start = ptr as usize;
    let end = start.checked_add(8).context("u64 read overflow")?;
    let bytes: [u8; 8] = mem.get(start..end).context("u64 read out of bounds")?.try_into()?;
    Ok(u64::from_le_bytes(bytes))
}

fn read_u16(mem: &[u8], ptr: u32) -> Result<u16> {
    let start = ptr as usize;
    let end = start.checked_add(2).context("u16 read overflow")?;
    let bytes: [u8; 2] = mem.get(start..end).context("u16 read out of bounds")?.try_into()?;
    Ok(u16::from_le_bytes(bytes))
}

fn read_str(mem: &[u8], ptr: u32, len: u32) -> Result<std::result::Result<String, i32>> {
    let start = ptr as usize;
    let end = start.checked_add(len as usize).context("str overflow")?;
    if end > mem.len() {
        bail!("str oob");
    }
    if (len as usize) > vfs::MAX_PATH_BYTES {
        return Ok(Err(vfs::ENAMETOOLONG));
    }
    let bytes = &mem[start..end];
    Ok(Ok(String::from_utf8_lossy(bytes).into_owned()))
}

fn write_filestat(mem: &mut [u8], ptr: u32, filetype: u8, size: u64, mtime_ns: u64) -> Result<()> {
    let start = ptr as usize;
    let end = start.checked_add(64).context("filestat overflow")?;
    mem.get_mut(start..end).context("filestat oob")?.fill(0);
    mem[start + 16] = filetype;
    write_u64(mem, ptr.checked_add(24).context("filestat ptr overflow")?, 1)?; // nlink = 1
    write_u64(mem, ptr.checked_add(32).context("filestat ptr overflow")?, size)?;
    write_u64(mem, ptr.checked_add(40).context("filestat ptr overflow")?, mtime_ns)?;
    write_u64(mem, ptr.checked_add(48).context("filestat ptr overflow")?, mtime_ns)?;
    write_u64(mem, ptr.checked_add(56).context("filestat ptr overflow")?, mtime_ns)?;
    Ok(())
}

struct ValidatedIovs {
    iovs: Vec<(usize, usize)>,
    total: usize,
}

/// Validate a WASI iovec array against `mem` bounds and caps BEFORE allocating any host buffers.
fn validate_iovs(
    data: &[u8],
    iovs_ptr: u32,
    iovs_len: u32,
    op: &'static str,
) -> Result<std::result::Result<ValidatedIovs, i32>> {
    if iovs_len > MAX_IOVS {
        return Ok(Err(EINVAL));
    }
    let mut iovs = Vec::with_capacity(iovs_len as usize);
    let mut total = 0usize;
    let mem_len = data.len();
    for i in 0..iovs_len {
        let off = i.checked_mul(8).with_context(|| format!("{op} iov index overflow"))?;
        let base = iovs_ptr.checked_add(off).with_context(|| format!("{op} iov ptr overflow"))?;
        let len_ptr = base.checked_add(4).with_context(|| format!("{op} iov len ptr overflow"))?;
        let ptr = read_u32(data, base)? as usize;
        let len = read_u32(data, len_ptr)? as usize;
        let end = ptr.checked_add(len).with_context(|| format!("{op} slice overflow"))?;
        if end > mem_len {
            bail!("{op} slice out of bounds");
        }
        total = total.checked_add(len).with_context(|| format!("{op} total overflow"))?;
        if total > MAX_IO_BYTES {
            return Ok(Err(EINVAL));
        }
        iovs.push((ptr, len));
    }
    Ok(Ok(ValidatedIovs { iovs, total }))
}

fn append_capped_stdio(buf: &mut Vec<u8>, bytes: &[u8]) {
    let avail = MAX_STDIO_BYTES.saturating_sub(buf.len());
    if avail > 0 {
        let take = bytes.len().min(avail);
        buf.extend_from_slice(&bytes[..take]);
    }
}

fn register_deterministic_wasi(linker: &mut Linker<SandboxState>) -> Result<()> {
    const WASI: &str = "wasi_snapshot_preview1";

    // --- Args & Environ ---
    linker.func_wrap(
        WASI,
        "args_sizes_get",
        |mut caller: Caller<'_, SandboxState>, argc_ptr: u32, buf_size_ptr: u32| -> Result<i32> {
            let argc = u32::try_from(caller.data().args.len()).context("args count overflow")?;
            let buf_size: u32 = caller
                .data()
                .args
                .iter()
                .try_fold(0u32, |acc, s| {
                    let len = u32::try_from(s.len().checked_add(1)?).ok()?;
                    acc.checked_add(len)
                })
                .context("args buf_size overflow")?;
            let mem = get_memory(&mut caller)?;
            let data = mem.data_mut(&mut caller);
            write_u32(data, argc_ptr, argc)?;
            write_u32(data, buf_size_ptr, buf_size)?;
            Ok(ESUCCESS)
        },
    )?;

    linker.func_wrap(
        WASI,
        "args_get",
        |mut caller: Caller<'_, SandboxState>, argv_ptr: u32, argv_buf_ptr: u32| -> Result<i32> {
            let args = caller.data().args.clone();
            let mem = get_memory(&mut caller)?;
            let data = mem.data_mut(&mut caller);
            let mut ptr_off = argv_ptr;
            let mut buf_off = argv_buf_ptr;
            for arg in &args {
                write_u32(data, ptr_off, buf_off)?;
                ptr_off = ptr_off.checked_add(4).context("args_get ptr overflow")?;
                let bytes = arg.as_bytes();
                let start = buf_off as usize;
                let end = start.checked_add(bytes.len()).context("args_get end overflow")?;
                data.get_mut(start..end).context("args_get oob")?.copy_from_slice(bytes);
                *data.get_mut(end).context("args_get nul oob")? = 0;
                let step =
                    u32::try_from(bytes.len().checked_add(1).context("args_get len overflow")?)
                        .context("args_get step overflow")?;
                buf_off = buf_off.checked_add(step).context("args_get buf overflow")?;
            }
            Ok(ESUCCESS)
        },
    )?;

    linker.func_wrap(
        WASI,
        "environ_sizes_get",
        |mut caller: Caller<'_, SandboxState>, count_ptr: u32, buf_size_ptr: u32| -> Result<i32> {
            let count = u32::try_from(caller.data().envs.len()).context("envs count overflow")?;
            let buf_size: u32 = caller
                .data()
                .envs
                .iter()
                .try_fold(0u32, |acc, s| {
                    let len = u32::try_from(s.len().checked_add(1)?).ok()?;
                    acc.checked_add(len)
                })
                .context("envs buf_size overflow")?;
            let mem = get_memory(&mut caller)?;
            let data = mem.data_mut(&mut caller);
            write_u32(data, count_ptr, count)?;
            write_u32(data, buf_size_ptr, buf_size)?;
            Ok(ESUCCESS)
        },
    )?;

    linker.func_wrap(
        WASI,
        "environ_get",
        |mut caller: Caller<'_, SandboxState>, env_ptr: u32, env_buf_ptr: u32| -> Result<i32> {
            let envs = caller.data().envs.clone();
            let mem = get_memory(&mut caller)?;
            let data = mem.data_mut(&mut caller);
            let mut ptr_off = env_ptr;
            let mut buf_off = env_buf_ptr;
            for env in &envs {
                write_u32(data, ptr_off, buf_off)?;
                ptr_off = ptr_off.checked_add(4).context("environ_get ptr overflow")?;
                let bytes = env.as_bytes();
                let start = buf_off as usize;
                let end = start.checked_add(bytes.len()).context("environ_get end overflow")?;
                data.get_mut(start..end).context("environ_get oob")?.copy_from_slice(bytes);
                *data.get_mut(end).context("environ_get nul oob")? = 0;
                let step =
                    u32::try_from(bytes.len().checked_add(1).context("environ_get len overflow")?)
                        .context("environ_get step overflow")?;
                buf_off = buf_off.checked_add(step).context("environ_get buf overflow")?;
            }
            Ok(ESUCCESS)
        },
    )?;

    // --- Seeded PRNG & Virtual Clocks ---
    linker.func_wrap(
        WASI,
        "random_get",
        |mut caller: Caller<'_, SandboxState>, buf_ptr: u32, buf_len: u32| -> Result<i32> {
            if buf_len as usize > MAX_IO_BYTES {
                return Ok(EINVAL);
            }
            let mem = get_memory(&mut caller)?;
            let start = buf_ptr as usize;
            let end = start.checked_add(buf_len as usize).context("random_get overflow")?;
            let (data, st) = mem.data_and_store_mut(&mut caller);
            let dst = data.get_mut(start..end).context("random_get oob")?;
            st.rng.fill_bytes(dst);
            st.random_bytes = st.random_bytes.saturating_add(buf_len as u64);
            Ok(ESUCCESS)
        },
    )?;

    linker.func_wrap(
        WASI,
        "clock_res_get",
        |mut caller: Caller<'_, SandboxState>, clock_id: i32, res_ptr: u32| -> Result<i32> {
            if caller.data().clock_now(clock_id).is_none() {
                return Ok(EINVAL);
            }
            let mem = get_memory(&mut caller)?;
            write_u64(mem.data_mut(&mut caller), res_ptr, 1_000)?;
            Ok(ESUCCESS)
        },
    )?;

    linker.func_wrap(
        WASI,
        "clock_time_get",
        |mut caller: Caller<'_, SandboxState>,
         clock_id: i32,
         _precision: i64,
         time_ptr: u32|
         -> Result<i32> {
            let Some(now) = caller.data().clock_now(clock_id) else {
                return Ok(EINVAL);
            };
            let mem = get_memory(&mut caller)?;
            write_u64(mem.data_mut(&mut caller), time_ptr, now)?;
            Ok(ESUCCESS)
        },
    )?;

    linker.func_wrap(
        WASI,
        "poll_oneoff",
        |mut caller: Caller<'_, SandboxState>,
         in_ptr: u32,
         out_ptr: u32,
         nsubscriptions: u32,
         nevents_ptr: u32|
         -> Result<i32> {
            if nsubscriptions == 0 || nsubscriptions > MAX_POLL_SUBS {
                return Ok(EINVAL);
            }
            let mem = get_memory(&mut caller)?;
            struct ClockSub {
                userdata: u64,
                deadline_mono_ns: u64,
            }
            let mut clock_subs = Vec::new();
            let cur_mono = caller.data().virtual_ns;
            let cur_wall = caller.data().wall_now_ns();
            {
                let data = mem.data(&caller);
                for i in 0..nsubscriptions {
                    let sub_off = i.checked_mul(48).context("poll sub index overflow")?;
                    let base = in_ptr.checked_add(sub_off).context("poll in_ptr overflow")?;
                    let userdata = read_u64(data, base)?;
                    let tag_ptr = base.checked_add(8).context("poll tag ptr overflow")? as usize;
                    let tag = *data.get(tag_ptr).context("poll tag oob")?;
                    if tag == EVENTTYPE_CLOCK {
                        let clock_id = read_u32(
                            data,
                            base.checked_add(16).context("poll clock_id ptr overflow")?,
                        )? as i32;
                        if caller.data().clock_now(clock_id).is_none() {
                            return Ok(EINVAL);
                        }
                        let timeout = read_u64(
                            data,
                            base.checked_add(24).context("poll timeout ptr overflow")?,
                        )?;
                        let flags = read_u16(
                            data,
                            base.checked_add(40).context("poll flags ptr overflow")?,
                        )?;
                        let deadline_mono_ns = if (flags & SUBCLOCKFLAGS_ABSTIME) != 0 {
                            if clock_id == CLOCK_REALTIME {
                                // Account for signed `wall_offset_ns` by measuring delta against `cur_wall`.
                                cur_mono.saturating_add(timeout.saturating_sub(cur_wall))
                            } else {
                                timeout
                            }
                        } else {
                            cur_mono.saturating_add(timeout)
                        };
                        clock_subs.push(ClockSub { userdata, deadline_mono_ns });
                    }
                }
            }

            if clock_subs.is_empty() {
                let data = mem.data_mut(&mut caller);
                write_u32(data, nevents_ptr, 0)?;
                return Ok(ENOSYS);
            }

            let min_deadline =
                clock_subs.iter().map(|s| s.deadline_mono_ns).min().unwrap_or(cur_mono);
            if min_deadline > cur_mono {
                let delta = min_deadline - cur_mono;
                let st = caller.data_mut();
                st.virtual_ns = min_deadline;
                st.warped_ns = st.warped_ns.saturating_add(delta);
            }
            let now_mono = caller.data().virtual_ns;

            let mut emitted: u32 = 0;
            let data = mem.data_mut(&mut caller);
            for sub in &clock_subs {
                if sub.deadline_mono_ns <= now_mono {
                    let ev_off = emitted.checked_mul(32).context("poll event index overflow")?;
                    let ev_base = out_ptr.checked_add(ev_off).context("poll out_ptr overflow")?;
                    write_u64(data, ev_base, sub.userdata)?;
                    let start = ev_base.checked_add(8).context("poll ev start overflow")? as usize;
                    let end = start.checked_add(24).context("poll ev end overflow")?;
                    data.get_mut(start..end).context("poll event oob")?.fill(0);
                    let ty_ptr = ev_base.checked_add(10).context("poll ev type overflow")? as usize;
                    *data.get_mut(ty_ptr).context("poll event type oob")? = EVENTTYPE_CLOCK;
                    emitted += 1;
                }
            }
            write_u32(data, nevents_ptr, emitted)?;
            Ok(ESUCCESS)
        },
    )?;

    linker.func_wrap(WASI, "sched_yield", |mut caller: Caller<'_, SandboxState>| -> i32 {
        caller.data_mut().virtual_ns = caller.data().virtual_ns.saturating_add(1_000);
        ESUCCESS
    })?;

    // --- Extension 1: Virtual Fault-Injecting POSIX Filesystem + Stdio ---
    linker.func_wrap(
        WASI,
        "fd_prestat_get",
        |mut caller: Caller<'_, SandboxState>, fd: i32, prestat_ptr: u32| -> Result<i32> {
            if fd != ROOT_FD {
                return Ok(EBADF);
            }
            let mem = get_memory(&mut caller)?;
            let data = mem.data_mut(&mut caller);
            // prestat { tag: u8 = 0 (DIR), pad[3], pr_name_len: u32 = 1 ("/") }
            write_u32(data, prestat_ptr, 0)?;
            write_u32(data, prestat_ptr.checked_add(4).context("prestat ptr overflow")?, 1)?;
            Ok(ESUCCESS)
        },
    )?;

    linker.func_wrap(
        WASI,
        "fd_prestat_dir_name",
        |mut caller: Caller<'_, SandboxState>,
         fd: i32,
         path_ptr: u32,
         path_len: u32|
         -> Result<i32> {
            if fd != ROOT_FD {
                return Ok(EBADF);
            }
            if path_len < 1 {
                return Ok(EINVAL);
            }
            let mem = get_memory(&mut caller)?;
            let data = mem.data_mut(&mut caller);
            *data.get_mut(path_ptr as usize).context("prestat dir name oob")? = b'/';
            Ok(ESUCCESS)
        },
    )?;

    linker.func_wrap(
        WASI,
        "path_open",
        |mut caller: Caller<'_, SandboxState>,
         dirfd: i32,
         _dirflags: i32,
         path_ptr: u32,
         path_len: u32,
         oflags: i32,
         _rights_base: i64,
         _rights_inh: i64,
         fdflags: i32,
         opened_fd_ptr: u32|
         -> Result<i32> {
            let mem = get_memory(&mut caller)?;
            let rel_path = match read_str(mem.data(&caller), path_ptr, path_len)? {
                Ok(s) => s,
                Err(errno) => return Ok(errno),
            };
            if let Ok(resolved) = caller.data().vfs.resolve_path(dirfd, &rel_path) {
                if resolved == SQLITE_DEV_PATH {
                    write_u32(mem.data_mut(&mut caller), opened_fd_ptr, SQLITE_DEV_FD as u32)?;
                    return Ok(ESUCCESS);
                }
                if resolved == WARM_DEV_PATH {
                    write_u32(mem.data_mut(&mut caller), opened_fd_ptr, WARM_DEV_FD as u32)?;
                    return Ok(ESUCCESS);
                }
                if resolved == CTL_DEV_PATH {
                    write_u32(mem.data_mut(&mut caller), opened_fd_ptr, CTL_DEV_FD as u32)?;
                    return Ok(ESUCCESS);
                }
            }
            let now = caller.data().wall_now_ns();
            match caller.data_mut().vfs.path_open(
                dirfd,
                &rel_path,
                oflags as u16,
                fdflags as u16,
                now,
            ) {
                Ok(fd) => {
                    write_u32(mem.data_mut(&mut caller), opened_fd_ptr, fd as u32)?;
                    Ok(ESUCCESS)
                }
                Err(errno) => Ok(errno),
            }
        },
    )?;

    linker.func_wrap(
        WASI,
        "fd_write",
        |mut caller: Caller<'_, SandboxState>,
         fd: i32,
         iovs_ptr: u32,
         iovs_len: u32,
         nwritten_ptr: u32|
         -> Result<i32> {
            let mem = get_memory(&mut caller)?;
            let chunks = {
                let data = mem.data(&caller);
                let ValidatedIovs { iovs, total } =
                    match validate_iovs(data, iovs_ptr, iovs_len, "fd_write")? {
                        Ok(v) => v,
                        Err(errno) => return Ok(errno),
                    };
                let mut buf = Vec::with_capacity(total);
                for (ptr, len) in iovs {
                    buf.extend_from_slice(&data[ptr..ptr + len]);
                }
                buf
            };
            if fd == 1 {
                append_capped_stdio(&mut caller.data_mut().stdout, &chunks);
                write_u32(mem.data_mut(&mut caller), nwritten_ptr, chunks.len() as u32)?;
                return Ok(ESUCCESS);
            }
            if fd == 2 {
                append_capped_stdio(&mut caller.data_mut().stderr, &chunks);
                write_u32(mem.data_mut(&mut caller), nwritten_ptr, chunks.len() as u32)?;
                return Ok(ESUCCESS);
            }
            if fd == SQLITE_DEV_FD {
                let wall_now = caller.data().wall_now_ns();
                caller.data().sqlite_dev.set_wall_ns(wall_now);
                let n = caller.data_mut().sqlite_dev.write(&chunks);
                write_u32(mem.data_mut(&mut caller), nwritten_ptr, n as u32)?;
                return Ok(ESUCCESS);
            }
            if fd == WARM_DEV_FD {
                let fuel = caller.get_fuel().unwrap_or(0);
                let n = warm_write(caller.data_mut(), fuel, &chunks);
                write_u32(mem.data_mut(&mut caller), nwritten_ptr, n as u32)?;
                return Ok(ESUCCESS);
            }
            if fd == CTL_DEV_FD {
                let n = ctl_write(caller.data_mut(), &chunks);
                write_u32(mem.data_mut(&mut caller), nwritten_ptr, n as u32)?;
                return Ok(ESUCCESS);
            }
            let now = caller.data().wall_now_ns();
            let chaos_pct = caller.data().vfs.chaos_write_err_pct;
            if chaos_pct > 0 && (caller.data_mut().rng.next_u64() % 100) < u64::from(chaos_pct) {
                caller.data_mut().vfs.ioerr_count += 1;
                let at_ms = now / 1_000_000;
                caller.data_mut().ctl.record(
                    "vfs",
                    at_ms,
                    json!({ "op": "write_chaos_eio", "fd": fd }),
                );
                return Ok(EIO);
            }
            match caller.data_mut().vfs.fd_write(fd, &chunks, now) {
                Ok(n) => {
                    write_u32(mem.data_mut(&mut caller), nwritten_ptr, n as u32)?;
                    Ok(ESUCCESS)
                }
                Err(errno) => Ok(errno),
            }
        },
    )?;

    linker.func_wrap(
        WASI,
        "fd_pwrite",
        |mut caller: Caller<'_, SandboxState>,
         fd: i32,
         iovs_ptr: u32,
         iovs_len: u32,
         offset: i64,
         nwritten_ptr: u32|
         -> Result<i32> {
            if offset < 0 {
                return Ok(EINVAL);
            }
            let mem = get_memory(&mut caller)?;
            let chunks = {
                let data = mem.data(&caller);
                let ValidatedIovs { iovs, total } =
                    match validate_iovs(data, iovs_ptr, iovs_len, "fd_pwrite")? {
                        Ok(v) => v,
                        Err(errno) => return Ok(errno),
                    };
                let mut buf = Vec::with_capacity(total);
                for (ptr, len) in iovs {
                    buf.extend_from_slice(&data[ptr..ptr + len]);
                }
                buf
            };
            let now = caller.data().wall_now_ns();
            let chaos_pct = caller.data().vfs.chaos_write_err_pct;
            if chaos_pct > 0 && (caller.data_mut().rng.next_u64() % 100) < u64::from(chaos_pct) {
                caller.data_mut().vfs.ioerr_count += 1;
                let at_ms = now / 1_000_000;
                caller.data_mut().ctl.record(
                    "vfs",
                    at_ms,
                    json!({ "op": "pwrite_chaos_eio", "fd": fd }),
                );
                return Ok(EIO);
            }
            match caller.data_mut().vfs.fd_pwrite(fd, offset as u64, &chunks, now) {
                Ok(n) => {
                    write_u32(mem.data_mut(&mut caller), nwritten_ptr, n as u32)?;
                    Ok(ESUCCESS)
                }
                Err(errno) => Ok(errno),
            }
        },
    )?;

    linker.func_wrap(
        WASI,
        "fd_read",
        |mut caller: Caller<'_, SandboxState>,
         fd: i32,
         iovs_ptr: u32,
         iovs_len: u32,
         nread_ptr: u32|
         -> Result<i32> {
            let mem = get_memory(&mut caller)?;
            if fd == 0 {
                write_u32(mem.data_mut(&mut caller), nread_ptr, 0)?;
                return Ok(ESUCCESS);
            }
            let ValidatedIovs { iovs, .. } = {
                let data = mem.data(&caller);
                match validate_iovs(data, iovs_ptr, iovs_len, "fd_read")? {
                    Ok(v) => v,
                    Err(errno) => return Ok(errno),
                }
            };

            let fuel = if fd == WARM_DEV_FD { caller.get_fuel().unwrap_or(0) } else { 0 };
            let mut refill_fuel = false;
            let mut total_read = 0usize;

            {
                let (data, st) = mem.data_and_store_mut(&mut caller);
                if fd == SQLITE_DEV_FD {
                    for (ptr, len) in iovs {
                        if len == 0 {
                            continue;
                        }
                        let n = st.sqlite_dev.read(&mut data[ptr..ptr + len]);
                        total_read += n;
                        if n < len {
                            break;
                        }
                    }
                } else if fd == WARM_DEV_FD {
                    for (ptr, len) in iovs {
                        if len == 0 {
                            continue;
                        }
                        let (n, refill) = warm_read(st, fuel, &mut data[ptr..ptr + len])?;
                        if refill {
                            refill_fuel = true;
                        }
                        total_read += n;
                        // Serve only one seed line per `fd_read`; stop once bytes are delivered or EOF.
                        if n < len || total_read > 0 {
                            break;
                        }
                    }
                } else if fd == CTL_DEV_FD {
                    for (ptr, len) in iovs {
                        if len == 0 {
                            continue;
                        }
                        let n = ctl_read(st, &mut data[ptr..ptr + len]);
                        total_read += n;
                        if n < len {
                            break;
                        }
                    }
                } else if iovs.iter().all(|&(_, len)| len == 0) {
                    // Still validate fd (EBADF / EISDIR) on zero-byte reads.
                    if let Err(errno) = st.vfs.fd_read(fd, &mut []) {
                        return Ok(errno);
                    }
                } else {
                    for (ptr, len) in iovs {
                        if len == 0 {
                            continue;
                        }
                        match st.vfs.fd_read(fd, &mut data[ptr..ptr + len]) {
                            Ok(n) => {
                                total_read += n;
                                if n < len {
                                    break;
                                }
                            }
                            Err(errno) => {
                                if total_read == 0 {
                                    return Ok(errno);
                                }
                                break;
                            }
                        }
                    }
                }
                write_u32(data, nread_ptr, total_read as u32)?;
            }

            if refill_fuel {
                let _ = caller.set_fuel(DEFAULT_FUEL_LIMIT);
            }
            Ok(ESUCCESS)
        },
    )?;

    linker.func_wrap(
        WASI,
        "fd_pread",
        |mut caller: Caller<'_, SandboxState>,
         fd: i32,
         iovs_ptr: u32,
         iovs_len: u32,
         offset: i64,
         nread_ptr: u32|
         -> Result<i32> {
            if offset < 0 {
                return Ok(EINVAL);
            }
            let mem = get_memory(&mut caller)?;
            let ValidatedIovs { iovs, .. } = {
                let data = mem.data(&caller);
                match validate_iovs(data, iovs_ptr, iovs_len, "fd_pread")? {
                    Ok(v) => v,
                    Err(errno) => return Ok(errno),
                }
            };
            let (data, st) = mem.data_and_store_mut(&mut caller);
            let mut cur_off = offset as u64;
            let mut total_read = 0usize;
            if iovs.iter().all(|&(_, len)| len == 0) {
                if let Err(errno) = st.vfs.fd_pread(fd, cur_off, &mut []) {
                    return Ok(errno);
                }
            } else {
                for (ptr, len) in iovs {
                    if len == 0 {
                        continue;
                    }
                    match st.vfs.fd_pread(fd, cur_off, &mut data[ptr..ptr + len]) {
                        Ok(n) => {
                            total_read += n;
                            cur_off = cur_off.saturating_add(n as u64);
                            if n < len {
                                break;
                            }
                        }
                        Err(errno) => {
                            if total_read == 0 {
                                return Ok(errno);
                            }
                            break;
                        }
                    }
                }
            }
            write_u32(data, nread_ptr, total_read as u32)?;
            Ok(ESUCCESS)
        },
    )?;

    linker.func_wrap(
        WASI,
        "fd_seek",
        |mut caller: Caller<'_, SandboxState>,
         fd: i32,
         offset: i64,
         whence: i32,
         newoffset_ptr: u32|
         -> Result<i32> {
            match caller.data_mut().vfs.fd_seek(fd, offset, whence as u8) {
                Ok(pos) => {
                    let mem = get_memory(&mut caller)?;
                    write_u64(mem.data_mut(&mut caller), newoffset_ptr, pos)?;
                    Ok(ESUCCESS)
                }
                Err(errno) => Ok(errno),
            }
        },
    )?;

    linker.func_wrap(
        WASI,
        "fd_tell",
        |mut caller: Caller<'_, SandboxState>, fd: i32, offset_ptr: u32| -> Result<i32> {
            match caller.data().vfs.fd_tell(fd) {
                Ok(pos) => {
                    let mem = get_memory(&mut caller)?;
                    write_u64(mem.data_mut(&mut caller), offset_ptr, pos)?;
                    Ok(ESUCCESS)
                }
                Err(errno) => Ok(errno),
            }
        },
    )?;

    linker.func_wrap(WASI, "fd_close", |mut caller: Caller<'_, SandboxState>, fd: i32| -> i32 {
        if (0..=2).contains(&fd) || fd == SQLITE_DEV_FD || fd == WARM_DEV_FD || fd == CTL_DEV_FD {
            ESUCCESS
        } else {
            caller.data_mut().vfs.fd_close(fd)
        }
    })?;

    linker.func_wrap(WASI, "fd_sync", |mut caller: Caller<'_, SandboxState>, fd: i32| -> i32 {
        if (0..=2).contains(&fd) || fd == CTL_DEV_FD {
            ESUCCESS
        } else {
            let now_ms = caller.data().wall_now_ns() / 1_000_000;
            caller.data_mut().ctl.record("vfs", now_ms, json!({ "op": "fsync", "fd": fd }));
            caller.data_mut().vfs.fd_sync(fd)
        }
    })?;

    linker.func_wrap(
        WASI,
        "fd_datasync",
        |mut caller: Caller<'_, SandboxState>, fd: i32| -> i32 {
            if (0..=2).contains(&fd) || fd == CTL_DEV_FD {
                ESUCCESS
            } else {
                let now_ms = caller.data().wall_now_ns() / 1_000_000;
                caller.data_mut().ctl.record("vfs", now_ms, json!({ "op": "fdatasync", "fd": fd }));
                caller.data_mut().vfs.fd_sync(fd)
            }
        },
    )?;

    linker.func_wrap(
        WASI,
        "fd_filestat_set_size",
        |mut caller: Caller<'_, SandboxState>, fd: i32, size: i64| -> i32 {
            if size < 0 {
                return EINVAL;
            }
            let now = caller.data().wall_now_ns();
            caller.data_mut().vfs.fd_set_size(fd, size as u64, now)
        },
    )?;

    linker.func_wrap(
        WASI,
        "fd_fdstat_get",
        |mut caller: Caller<'_, SandboxState>, fd: i32, stat_ptr: u32| -> Result<i32> {
            let mem = get_memory(&mut caller)?;
            let (ft, rights) = if (0..=2).contains(&fd) {
                (FILETYPE_CHARACTER_DEVICE, if fd == 0 { 1u64 << 1 } else { 1u64 << 6 })
            } else if fd == SQLITE_DEV_FD || fd == WARM_DEV_FD || fd == CTL_DEV_FD {
                (FILETYPE_CHARACTER_DEVICE, u64::MAX >> 2)
            } else if let Some(f) = caller.data().vfs.fds.get(&fd) {
                let ft = if f.is_dir { FILETYPE_DIRECTORY } else { vfs::FILETYPE_REGULAR_FILE };
                (ft, u64::MAX >> 2)
            } else {
                return Ok(EBADF);
            };
            let data = mem.data_mut(&mut caller);
            let start = stat_ptr as usize;
            let end = start.checked_add(24).context("fd_fdstat_get overflow")?;
            data.get_mut(start..end).context("fd_fdstat_get oob")?.fill(0);
            data[start] = ft;
            write_u64(
                data,
                stat_ptr.checked_add(8).context("fd_fdstat_get ptr overflow")?,
                rights,
            )?;
            write_u64(
                data,
                stat_ptr.checked_add(16).context("fd_fdstat_get ptr overflow")?,
                rights,
            )?;
            Ok(ESUCCESS)
        },
    )?;

    linker.func_wrap(
        WASI,
        "fd_filestat_get",
        |mut caller: Caller<'_, SandboxState>, fd: i32, stat_ptr: u32| -> Result<i32> {
            let mem = get_memory(&mut caller)?;
            if (0..=2).contains(&fd) || fd == SQLITE_DEV_FD || fd == WARM_DEV_FD || fd == CTL_DEV_FD
            {
                write_filestat(
                    mem.data_mut(&mut caller),
                    stat_ptr,
                    FILETYPE_CHARACTER_DEVICE,
                    0,
                    0,
                )?;
                return Ok(ESUCCESS);
            }
            match caller.data().vfs.stat_fd(fd) {
                Ok((ft, size, mtime)) => {
                    write_filestat(mem.data_mut(&mut caller), stat_ptr, ft, size, mtime)?;
                    Ok(ESUCCESS)
                }
                Err(errno) => Ok(errno),
            }
        },
    )?;

    linker.func_wrap(
        WASI,
        "path_filestat_get",
        |mut caller: Caller<'_, SandboxState>,
         dirfd: i32,
         _flags: i32,
         path_ptr: u32,
         path_len: u32,
         stat_ptr: u32|
         -> Result<i32> {
            let mem = get_memory(&mut caller)?;
            let rel = match read_str(mem.data(&caller), path_ptr, path_len)? {
                Ok(s) => s,
                Err(errno) => return Ok(errno),
            };
            if let Ok(resolved) = caller.data().vfs.resolve_path(dirfd, &rel)
                && (resolved == SQLITE_DEV_PATH
                    || resolved == WARM_DEV_PATH
                    || resolved == CTL_DEV_PATH)
            {
                write_filestat(
                    mem.data_mut(&mut caller),
                    stat_ptr,
                    FILETYPE_CHARACTER_DEVICE,
                    0,
                    0,
                )?;
                return Ok(ESUCCESS);
            }
            match caller.data().vfs.stat_path(dirfd, &rel) {
                Ok((ft, size, mtime)) => {
                    write_filestat(mem.data_mut(&mut caller), stat_ptr, ft, size, mtime)?;
                    Ok(ESUCCESS)
                }
                Err(errno) => Ok(errno),
            }
        },
    )?;

    linker.func_wrap(
        WASI,
        "path_create_directory",
        |mut caller: Caller<'_, SandboxState>,
         dirfd: i32,
         path_ptr: u32,
         path_len: u32|
         -> Result<i32> {
            let mem = get_memory(&mut caller)?;
            let rel = match read_str(mem.data(&caller), path_ptr, path_len)? {
                Ok(s) => s,
                Err(errno) => return Ok(errno),
            };
            let now = caller.data().wall_now_ns();
            Ok(caller.data_mut().vfs.create_dir(dirfd, &rel, now))
        },
    )?;

    linker.func_wrap(
        WASI,
        "path_unlink_file",
        |mut caller: Caller<'_, SandboxState>,
         dirfd: i32,
         path_ptr: u32,
         path_len: u32|
         -> Result<i32> {
            let mem = get_memory(&mut caller)?;
            let rel = match read_str(mem.data(&caller), path_ptr, path_len)? {
                Ok(s) => s,
                Err(errno) => return Ok(errno),
            };
            Ok(caller.data_mut().vfs.unlink_file(dirfd, &rel))
        },
    )?;

    linker.func_wrap(
        WASI,
        "path_remove_directory",
        |mut caller: Caller<'_, SandboxState>,
         dirfd: i32,
         path_ptr: u32,
         path_len: u32|
         -> Result<i32> {
            let mem = get_memory(&mut caller)?;
            let rel = match read_str(mem.data(&caller), path_ptr, path_len)? {
                Ok(s) => s,
                Err(errno) => return Ok(errno),
            };
            Ok(caller.data_mut().vfs.remove_dir(dirfd, &rel))
        },
    )?;

    linker.func_wrap(
        WASI,
        "path_rename",
        |mut caller: Caller<'_, SandboxState>,
         old_dirfd: i32,
         old_ptr: u32,
         old_len: u32,
         new_dirfd: i32,
         new_ptr: u32,
         new_len: u32|
         -> Result<i32> {
            let mem = get_memory(&mut caller)?;
            let old_rel = match read_str(mem.data(&caller), old_ptr, old_len)? {
                Ok(s) => s,
                Err(errno) => return Ok(errno),
            };
            let new_rel = match read_str(mem.data(&caller), new_ptr, new_len)? {
                Ok(s) => s,
                Err(errno) => return Ok(errno),
            };
            Ok(caller.data_mut().vfs.rename(old_dirfd, &old_rel, new_dirfd, &new_rel))
        },
    )?;

    linker.func_wrap(
        WASI,
        "fd_readdir",
        |mut caller: Caller<'_, SandboxState>,
         fd: i32,
         buf_ptr: u32,
         buf_len: u32,
         cookie: i64,
         bufused_ptr: u32|
         -> Result<i32> {
            let entries = match caller.data().vfs.list_dir(fd) {
                Ok(e) => e,
                Err(errno) => return Ok(errno),
            };
            let mem = get_memory(&mut caller)?;
            let data = mem.data_mut(&mut caller);
            let mut written = 0usize;
            let cap = buf_len as usize;
            let start_idx = cookie.max(0) as usize;
            for (idx, (name, ft)) in entries.into_iter().enumerate().skip(start_idx) {
                let name_bytes = name.as_bytes();
                let rec_len = 24 + name_bytes.len();
                let mut rec = vec![0u8; rec_len];
                // d_next (u64), d_ino (u64), d_namlen (u32), d_type (u8)
                rec[0..8].copy_from_slice(&((idx + 1) as u64).to_le_bytes());
                rec[8..16].copy_from_slice(&((idx + 10) as u64).to_le_bytes());
                rec[16..20].copy_from_slice(&(name_bytes.len() as u32).to_le_bytes());
                rec[20] = ft;
                rec[24..].copy_from_slice(name_bytes);
                let take = (cap - written).min(rec.len());
                if take == 0 {
                    break;
                }
                let dst_start =
                    (buf_ptr as usize).checked_add(written).context("fd_readdir dst overflow")?;
                let dst_end = dst_start.checked_add(take).context("fd_readdir end overflow")?;
                data.get_mut(dst_start..dst_end)
                    .context("fd_readdir oob")?
                    .copy_from_slice(&rec[..take]);
                written += take;
                if take < rec.len() {
                    break;
                }
            }
            write_u32(data, bufused_ptr, written as u32)?;
            Ok(ESUCCESS)
        },
    )?;

    // Remaining WASI Preview 1 stubs.
    linker.func_wrap(
        WASI,
        "fd_fdstat_set_flags",
        |_: Caller<'_, SandboxState>, _: i32, _: i32| -> i32 { ESUCCESS },
    )?;
    linker.func_wrap(
        WASI,
        "fd_fdstat_set_rights",
        |_: Caller<'_, SandboxState>, _: i32, _: i64, _: i64| -> i32 { ESUCCESS },
    )?;
    linker.func_wrap(
        WASI,
        "fd_filestat_set_times",
        |_: Caller<'_, SandboxState>, _: i32, _: i64, _: i64, _: i32| -> i32 { ESUCCESS },
    )?;
    linker.func_wrap(
        WASI,
        "fd_advise",
        |_: Caller<'_, SandboxState>, _: i32, _: i64, _: i64, _: i32| -> i32 { ESUCCESS },
    )?;
    linker.func_wrap(
        WASI,
        "fd_allocate",
        |_: Caller<'_, SandboxState>, _: i32, _: i64, _: i64| -> i32 { ESUCCESS },
    )?;
    linker.func_wrap(
        WASI,
        "fd_renumber",
        |_: Caller<'_, SandboxState>, _: i32, _: i32| -> i32 { ENOSYS },
    )?;
    linker.func_wrap(
        WASI,
        "path_filestat_set_times",
        |_: Caller<'_, SandboxState>,
         _: i32,
         _: i32,
         _: u32,
         _: u32,
         _: i64,
         _: i64,
         _: i32|
         -> i32 { ESUCCESS },
    )?;
    linker.func_wrap(
        WASI,
        "path_link",
        |_: Caller<'_, SandboxState>,
         _: i32,
         _: i32,
         _: u32,
         _: u32,
         _: i32,
         _: u32,
         _: u32|
         -> i32 { ENOSYS },
    )?;
    linker.func_wrap(
        WASI,
        "path_readlink",
        |_: Caller<'_, SandboxState>, _: i32, _: u32, _: u32, _: u32, _: u32, _: u32| -> i32 {
            ENOSYS
        },
    )?;
    linker.func_wrap(
        WASI,
        "path_symlink",
        |_: Caller<'_, SandboxState>, _: u32, _: u32, _: i32, _: u32, _: u32| -> i32 { ENOSYS },
    )?;
    linker
        .func_wrap(WASI, "proc_raise", |_: Caller<'_, SandboxState>, _: i32| -> i32 { ENOSYS })?;
    linker.func_wrap(
        WASI,
        "sock_accept",
        |_: Caller<'_, SandboxState>, _: i32, _: i32, _: u32| -> i32 { ENOSYS },
    )?;
    linker.func_wrap(
        WASI,
        "sock_recv",
        |_: Caller<'_, SandboxState>, _: i32, _: u32, _: u32, _: i32, _: u32, _: u32| -> i32 {
            ENOSYS
        },
    )?;
    linker.func_wrap(
        WASI,
        "sock_send",
        |_: Caller<'_, SandboxState>, _: i32, _: u32, _: u32, _: i32, _: u32| -> i32 { ENOSYS },
    )?;
    linker.func_wrap(
        WASI,
        "sock_shutdown",
        |_: Caller<'_, SandboxState>, _: i32, _: i32| -> i32 { ENOSYS },
    )?;

    linker.func_wrap(
        WASI,
        "proc_exit",
        |_caller: Caller<'_, SandboxState>, code: i32| -> Result<()> { Err(WasiExit(code).into()) },
    )?;

    Ok(())
}

/// Register the `spock_dst` deterministic host extensions (VFS fault controls, Virtual Network,
/// Post-Boot Checkpoint, and Native Host Crypto & Compression).
fn register_spock_dst_extensions(linker: &mut Linker<SandboxState>) -> Result<()> {
    const EXT: &str = "spock_dst";

    // --- Extension 1 controls: Virtual VFS fault injection ---
    linker.func_wrap(EXT, "vfs_power_loss", |mut caller: Caller<'_, SandboxState>| {
        caller.data_mut().vfs.power_loss();
    })?;

    linker.func_wrap(
        EXT,
        "vfs_inject_write_err",
        |mut caller: Caller<'_, SandboxState>, countdown: i32| {
            caller.data_mut().vfs.write_err_countdown =
                if countdown < 0 { None } else { Some(countdown as u32) };
        },
    )?;

    // --- Extension 2: Deterministic Fault-Injecting Virtual Network ---
    linker.func_wrap(
        EXT,
        "net_send",
        |mut caller: Caller<'_, SandboxState>,
         from: u32,
         to: u32,
         ptr: u32,
         len: u32|
         -> Result<i32> {
            let mem = get_memory(&mut caller)?;
            let start = ptr as usize;
            let end = start.checked_add(len as usize).context("net_send overflow")?;
            let payload = {
                let data = mem.data(&caller);
                let slice = data.get(start..end).context("net_send oob")?;
                if slice.len() > net::MAX_NET_PACKET_BYTES {
                    caller.data_mut().net.sent_count += 1;
                    caller.data_mut().net.dropped_count += 1;
                    return Ok(0);
                }
                slice.to_vec()
            };
            let st = caller.data_mut();
            let now = st.virtual_ns;
            let res = st.net.send(from, to, payload, now, || st.rng.next_u64());
            Ok(res)
        },
    )?;

    linker.func_wrap(
        EXT,
        "net_recv",
        |mut caller: Caller<'_, SandboxState>,
         node: u32,
         from_out_ptr: u32,
         buf_ptr: u32,
         buf_cap: u32|
         -> Result<i32> {
            let pkt = {
                let st = caller.data_mut();
                st.net.recv(node, || st.rng.next_u64())
            };
            let Some(pkt) = pkt else {
                return Ok(-1);
            };
            let mem = get_memory(&mut caller)?;
            let data = mem.data_mut(&mut caller);
            write_u32(data, from_out_ptr, pkt.from)?;
            let take = pkt.payload.len().min(buf_cap as usize);
            let start = buf_ptr as usize;
            let end = start.checked_add(take).context("net_recv overflow")?;
            data.get_mut(start..end).context("net_recv oob")?.copy_from_slice(&pkt.payload[..take]);
            Ok(take as i32)
        },
    )?;

    linker.func_wrap(
        EXT,
        "net_partition",
        |mut caller: Caller<'_, SandboxState>, node: u32, isolated: i32| {
            caller.data_mut().net.set_partition(node, isolated != 0);
        },
    )?;

    linker.func_wrap(EXT, "net_pending", |caller: Caller<'_, SandboxState>, node: u32| -> u32 {
        caller.data().net.pending(node)
    })?;

    // --- Extension 3: Explicit Post-Boot Checkpoint ---
    linker.func_wrap(EXT, "checkpoint", |_caller: Caller<'_, SandboxState>| -> Result<()> {
        Err(WasiExit(0).into())
    })?;

    // --- Extension 4: Deterministic Host Crypto & Compression ---
    linker.func_wrap(
        EXT,
        "crypto_sha256",
        |mut caller: Caller<'_, SandboxState>,
         in_ptr: u32,
         in_len: u32,
         out32_ptr: u32|
         -> Result<i32> {
            let mem = get_memory(&mut caller)?;
            let digest = {
                let data = mem.data(&caller);
                let start = in_ptr as usize;
                let end = start.checked_add(in_len as usize).context("sha256 overflow")?;
                crypto::sha256(data.get(start..end).context("sha256 oob")?)
            };
            let data = mem.data_mut(&mut caller);
            let out_start = out32_ptr as usize;
            let out_end = out_start.checked_add(32).context("sha256 out overflow")?;
            data.get_mut(out_start..out_end).context("sha256 out oob")?.copy_from_slice(&digest);
            Ok(0)
        },
    )?;

    linker.func_wrap(
        EXT,
        "crypto_hmac_sha256",
        |mut caller: Caller<'_, SandboxState>,
         key_ptr: u32,
         key_len: u32,
         msg_ptr: u32,
         msg_len: u32,
         out32_ptr: u32|
         -> Result<i32> {
            let mem = get_memory(&mut caller)?;
            let mac = {
                let data = mem.data(&caller);
                let ks = key_ptr as usize;
                let ke = ks.checked_add(key_len as usize).context("hmac key overflow")?;
                let ms = msg_ptr as usize;
                let me = ms.checked_add(msg_len as usize).context("hmac msg overflow")?;
                let key = data.get(ks..ke).context("hmac key oob")?;
                let msg = data.get(ms..me).context("hmac msg oob")?;
                crypto::hmac_sha256(key, msg)
            };
            let data = mem.data_mut(&mut caller);
            let out_start = out32_ptr as usize;
            let out_end = out_start.checked_add(32).context("hmac out overflow")?;
            data.get_mut(out_start..out_end).context("hmac out oob")?.copy_from_slice(&mac);
            Ok(0)
        },
    )?;

    linker.func_wrap(
        EXT,
        "compress_deflate",
        |mut caller: Caller<'_, SandboxState>,
         in_ptr: u32,
         in_len: u32,
         out_ptr: u32,
         out_cap: u32|
         -> Result<i32> {
            if in_len as usize > MAX_IO_BYTES {
                return Ok(-2);
            }
            let mem = get_memory(&mut caller)?;
            let compressed = {
                let data = mem.data(&caller);
                let start = in_ptr as usize;
                let end = start.checked_add(in_len as usize).context("deflate overflow")?;
                crypto::deflate(data.get(start..end).context("deflate oob")?)?
            };
            if compressed.len() > out_cap as usize {
                return Ok(-1);
            }
            let data = mem.data_mut(&mut caller);
            let out_start = out_ptr as usize;
            let out_end =
                out_start.checked_add(compressed.len()).context("deflate out overflow")?;
            data.get_mut(out_start..out_end)
                .context("deflate out oob")?
                .copy_from_slice(&compressed);
            Ok(compressed.len() as i32)
        },
    )?;

    linker.func_wrap(
        EXT,
        "decompress_inflate",
        |mut caller: Caller<'_, SandboxState>,
         in_ptr: u32,
         in_len: u32,
         out_ptr: u32,
         out_cap: u32|
         -> Result<i32> {
            if in_len as usize > MAX_IO_BYTES {
                return Ok(-2);
            }
            let mem = get_memory(&mut caller)?;
            let inflated = {
                let data = mem.data(&caller);
                let start = in_ptr as usize;
                let end = start.checked_add(in_len as usize).context("inflate overflow")?;
                let out_start = out_ptr as usize;
                let max_mem_avail = data.len().saturating_sub(out_start);
                let cap = (out_cap as usize).min(max_mem_avail).min(MAX_IO_BYTES);
                match crypto::inflate(data.get(start..end).context("inflate oob")?, cap) {
                    Ok(v) => v,
                    Err(e) if e.kind() == io::ErrorKind::WriteZero => return Ok(-1),
                    Err(_) => return Ok(-2),
                }
            };
            if inflated.len() > out_cap as usize {
                return Ok(-1);
            }
            let data = mem.data_mut(&mut caller);
            let out_start = out_ptr as usize;
            let out_end = out_start.checked_add(inflated.len()).context("inflate out overflow")?;
            data.get_mut(out_start..out_end).context("inflate out oob")?.copy_from_slice(&inflated);
            Ok(inflated.len() as i32)
        },
    )?;

    Ok(())
}

pub(crate) struct RunOutput {
    pub(crate) stdout: String,
    pub(crate) stderr: String,
    pub(crate) exit_code: i32,
    pub(crate) warped_ns: u64,
    pub(crate) random_bytes: u64,
    pub(crate) fuel_used: u64,
    pub(crate) used_snapshot: bool,
}

struct HostFlags {
    vfs: VirtualFs,
    vfs_loaded: bool,
    preopen_dirs: Vec<(PathBuf, String)>,
    warm: bool,
    guest_args: Vec<String>,
}

impl HostFlags {
    /// Lazily preload `VirtualFs` from `preopen_dirs` if preload was initially skipped
    /// (for example when `default_wasm` was a WASI P2 component and a later request runs a P1 `entry`).
    fn ensure_vfs_loaded(&mut self) -> Result<()> {
        if self.vfs_loaded {
            return Ok(());
        }
        for (host_dir, guest_dir) in &self.preopen_dirs {
            self.vfs.mount_host_dir(host_dir, guest_dir)?;
        }
        if !self.preopen_dirs.is_empty() {
            let _ = self.vfs.create_dir(ROOT_FD, "/tmp", VIRTUAL_EPOCH_NS);
            self.vfs.sync_all();
        }
        self.vfs_loaded = true;
        Ok(())
    }
}

fn parse_disable_host_flags(val: Option<&str>) -> bool {
    matches!(val.map(str::trim).map(str::to_ascii_lowercase).as_deref(), Some("1" | "true"))
}

fn host_flags_disabled() -> bool {
    parse_disable_host_flags(std::env::var("SPOCK_DST_DISABLE_HOST_FLAGS").ok().as_deref())
}

fn is_disabled_host_flag(arg: &str) -> bool {
    matches!(
        arg,
        "--vfs-dir" | "--vfs-mount" | "--precompile" | "--snapshot-save" | "--bench" | "--warm"
    ) || arg.starts_with("--vfs-dir=")
        || arg.starts_with("--vfs-mount=")
        || arg.starts_with("--warm=")
}

fn validate_wasm_path_arg(path: &str, disable_host_flags: bool) -> Result<()> {
    if disable_host_flags {
        if is_disabled_host_flag(path) {
            bail!("host flag `{path}` is disabled by SPOCK_DST_DISABLE_HOST_FLAGS");
        }
        if path.starts_with('-') {
            bail!(
                "wasm path `{path}` cannot start with '-' when SPOCK_DST_DISABLE_HOST_FLAGS is enabled"
            );
        }
    }
    Ok(())
}

/// Extract host-side `--vfs-dir=<path>`, `--vfs-mount=<host>:<guest>`, and `--warm` flags from argv,
/// preloading them into a Copy-on-Write `VirtualFs` (for WASI P1) and recording read-only
/// preopen dirs (for WASI P2 components).
fn parse_host_flags(raw_args: &[String], skip_vfs_preload: bool) -> Result<HostFlags> {
    let env_vfs_dir = std::env::var("SPOCK_VFS_DIR").ok();
    parse_host_flags_with_policy(
        raw_args,
        skip_vfs_preload,
        host_flags_disabled(),
        env_vfs_dir.as_deref(),
    )
}

fn parse_host_flags_with_policy(
    raw_args: &[String],
    skip_vfs_preload: bool,
    disable_host_flags: bool,
    env_vfs_dir: Option<&str>,
) -> Result<HostFlags> {
    let mut vfs = VirtualFs::new();
    let mut preopen_dirs = Vec::new();
    let mut guest_args = Vec::with_capacity(raw_args.len());
    let mut has_mounts = false;
    let mut warm = false;

    if !disable_host_flags
        && let Some(env_dir) = env_vfs_dir
        && !env_dir.is_empty()
    {
        if !skip_vfs_preload {
            vfs.mount_host_dir(Path::new(env_dir), "/")?;
        }
        preopen_dirs.push((PathBuf::from(env_dir), "/".to_owned()));
        has_mounts = true;
    }

    let mut i = 0;
    while i < raw_args.len() {
        let arg = &raw_args[i];
        if arg == "--" {
            guest_args.extend_from_slice(&raw_args[i + 1..]);
            break;
        }
        if disable_host_flags && is_disabled_host_flag(arg) {
            bail!("host flag `{arg}` is disabled by SPOCK_DST_DISABLE_HOST_FLAGS");
        }
        if arg == "--warm" {
            warm = true;
        } else if let Some(dir) = arg.strip_prefix("--vfs-dir=") {
            if !skip_vfs_preload {
                vfs.mount_host_dir(Path::new(dir), "/")?;
            }
            preopen_dirs.push((PathBuf::from(dir), "/".to_owned()));
            has_mounts = true;
        } else if arg == "--vfs-dir" && i + 1 < raw_args.len() {
            i += 1;
            if !skip_vfs_preload {
                vfs.mount_host_dir(Path::new(&raw_args[i]), "/")?;
            }
            preopen_dirs.push((PathBuf::from(&raw_args[i]), "/".to_owned()));
            has_mounts = true;
        } else if let Some(spec) = arg.strip_prefix("--vfs-mount=") {
            let (host, guest) = spec.rsplit_once(':').with_context(|| {
                format!("--vfs-mount expects <host_dir>:<guest_dir>, got {spec}")
            })?;
            let guest = if guest.starts_with('/') { guest.to_owned() } else { format!("/{guest}") };
            if !skip_vfs_preload {
                vfs.mount_host_dir(Path::new(host), &guest)?;
            }
            preopen_dirs.push((PathBuf::from(host), guest));
            has_mounts = true;
        } else {
            guest_args.push(arg.clone());
        }
        i += 1;
    }

    let vfs_loaded = if has_mounts && !skip_vfs_preload {
        // Ensure `/tmp` exists for interpreters like Ruby/Python/Rails.
        let _ = vfs.create_dir(ROOT_FD, "/tmp", VIRTUAL_EPOCH_NS);
        vfs.sync_all();
        true
    } else {
        !has_mounts
    };

    Ok(HostFlags { vfs, vfs_loaded, preopen_dirs, warm, guest_args })
}

#[allow(clippy::too_many_arguments)]
fn run_seed_fresh(
    engine: &Engine,
    instance_pre: &InstancePre<SandboxState>,
    seed: u64,
    steps: u64,
    faults: &BTreeMap<String, Value>,
    extra_args: &[String],
    base_vfs: &VirtualFs,
) -> Result<RunOutput> {
    let state = SandboxState::new(seed, steps, faults, extra_args, base_vfs.clone());
    let mut store = Store::new(engine, state);
    configure_p1_store(&mut store)?;

    let instance = instance_pre.instantiate(&mut store)?;
    let start = instance
        .get_typed_func::<(), ()>(&mut store, "_start")
        .context("WASM module must export WASI `_start` function")?;

    let exit_code = match start.call(&mut store, ()) {
        Ok(()) => 0,
        Err(err) => {
            if let Some(exit) = err.downcast_ref::<WasiExit>() {
                exit.0
            } else {
                return Err(err);
            }
        }
    };

    let fuel_remaining = store.get_fuel().unwrap_or(0);
    let fuel_used = DEFAULT_FUEL_LIMIT.saturating_sub(fuel_remaining);
    let st = store.into_data();
    Ok(RunOutput {
        stdout: String::from_utf8_lossy(&st.stdout).into_owned(),
        stderr: String::from_utf8_lossy(&st.stderr).into_owned(),
        exit_code,
        warped_ns: st.warped_ns,
        random_bytes: st.random_bytes,
        fuel_used,
        used_snapshot: false,
    })
}

enum CachedRunner {
    Fresh { pre: InstancePre<SandboxState>, wasm_sha256: String },
    Snapshot(Box<SnapshotRunner>),
    Warm(Box<WarmRunner>),
    Component(Box<ComponentRunner>),
}

impl CachedRunner {
    #[allow(clippy::too_many_arguments)]
    fn open(
        engine: &Engine,
        linker: &Linker<SandboxState>,
        wasm_path: &Path,
        extra_args: &[String],
        base_vfs: &VirtualFs,
        preopen_dirs: &[(PathBuf, String)],
        warm: bool,
        allow_cwasm_env: bool,
    ) -> Result<(Self, bool)> {
        if is_wasm_component(wasm_path) {
            let (runner, cache_hit) =
                ComponentRunner::open(wasm_path, preopen_dirs.to_vec(), allow_cwasm_env)?;
            return Ok((Self::Component(Box::new(runner)), cache_hit));
        }
        let (module, wasm_bytes, cache_hit) =
            load_or_compile_module(engine, wasm_path, allow_cwasm_env)?;
        if warm {
            let runner = WarmRunner::spawn(
                engine.clone(),
                linker.clone(),
                module,
                extra_args.to_vec(),
                base_vfs.clone(),
            )?;
            Ok((Self::Warm(Box::new(runner)), cache_hit))
        } else if let Some(snap) = SnapshotRunner::try_new_with_bytes(
            engine,
            linker,
            &module,
            Some(&wasm_bytes),
            extra_args,
            base_vfs,
        )? {
            Ok((Self::Snapshot(Box::new(snap)), cache_hit))
        } else {
            let instance_pre = linker.instantiate_pre(&module)?;
            Ok((Self::Fresh { pre: instance_pre, wasm_sha256: sha256_hex(&wasm_bytes) }, cache_hit))
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn run_seed(
        &mut self,
        engine: &Engine,
        _linker: &Linker<SandboxState>,
        seed: u64,
        steps: u64,
        faults: &BTreeMap<String, Value>,
        extra_args: &[String],
        base_vfs: &VirtualFs,
    ) -> Result<RunOutput> {
        match self {
            Self::Fresh { pre, .. } => {
                run_seed_fresh(engine, pre, seed, steps, faults, extra_args, base_vfs)
            }
            Self::Snapshot(s) => s.run_seed(seed, steps, faults, extra_args),
            Self::Warm(w) => w.run_seed(seed, steps, faults),
            Self::Component(c) => c.run_seed(seed, steps, faults, extra_args),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn run_seed_with_loaded_snapshot(
        &mut self,
        engine: &Engine,
        linker: &Linker<SandboxState>,
        seed: u64,
        steps: u64,
        faults: &BTreeMap<String, Value>,
        extra_args: &[String],
        base_vfs: &VirtualFs,
        snapshot: &LoadedSnapshot,
    ) -> Result<RunOutput> {
        match self {
            Self::Fresh { pre, wasm_sha256 } => run_seed_with_snapshot(
                engine,
                linker,
                pre.module(),
                Some(wasm_sha256.as_str()),
                seed,
                steps,
                faults,
                extra_args,
                base_vfs,
                snapshot,
            ),
            Self::Snapshot(_) => bail!(
                "SPOCK_WASI_SNAPSHOT is not supported with post-boot SnapshotRunner (`spock_run`) modules"
            ),
            Self::Warm(_) => {
                bail!("SPOCK_WASI_SNAPSHOT is not supported with `--warm` runner mode")
            }
            Self::Component(_) => {
                bail!("SPOCK_WASI_SNAPSHOT is not supported with WASI Preview 2 component modules")
            }
        }
    }
}

const SNAPSHOT_MAGIC: &[u8; 8] = b"SPOCKSNP";

#[derive(Debug, Clone, Serialize, Deserialize)]
struct WasiSnapshotMeta {
    version: u32,
    seed: u64,
    steps: u64,
    virtual_ns: u64,
    rng_state: u64,
    memory_pages: u64,
    memory_bytes: usize,
    prefix_ndjson: String,
    #[serde(default)]
    wasm_sha256: Option<String>,
}

struct LoadedSnapshot {
    meta: WasiSnapshotMeta,
    memory: Vec<u8>,
}

fn save_snapshot_file(path: &Path, meta: &WasiSnapshotMeta, memory: &[u8]) -> Result<()> {
    let meta_bytes = serde_json::to_vec(meta)?;
    let meta_len = u32::try_from(meta_bytes.len()).context("snapshot metadata too large")?;
    let mut out = Vec::with_capacity(8 + 4 + meta_bytes.len() + memory.len());
    out.extend_from_slice(SNAPSHOT_MAGIC);
    out.extend_from_slice(&meta_len.to_le_bytes());
    out.extend_from_slice(&meta_bytes);
    out.extend_from_slice(memory);
    if let Some(parent) = path.parent() {
        let _ = fs::create_dir_all(parent);
    }
    fs::write(path, out).with_context(|| format!("failed writing snapshot {}", path.display()))
}

fn load_snapshot_file(path: &Path) -> Result<LoadedSnapshot> {
    let raw =
        fs::read(path).with_context(|| format!("failed reading snapshot {}", path.display()))?;
    if raw.len() < 12 || &raw[..8] != SNAPSHOT_MAGIC {
        bail!("invalid snapshot header in {}", path.display());
    }
    let meta_len = u32::from_le_bytes(raw[8..12].try_into().unwrap()) as usize;
    let mem_start = 12usize.checked_add(meta_len).context("snapshot metadata length overflow")?;
    if raw.len() < mem_start {
        bail!("truncated snapshot metadata in {}", path.display());
    }
    let meta: WasiSnapshotMeta =
        serde_json::from_slice(&raw[12..mem_start]).context("failed decoding snapshot metadata")?;
    if meta.version != 1 {
        bail!("unsupported snapshot version {} (expected 1)", meta.version);
    }
    if meta.memory_pages > MAX_SNAPSHOT_PAGES {
        bail!("snapshot memory_pages {} exceeds maximum ({MAX_SNAPSHOT_PAGES})", meta.memory_pages);
    }
    let expected_bytes = meta
        .memory_pages
        .checked_mul(65_536)
        .context("snapshot memory_pages byte calculation overflow")?;
    if expected_bytes != meta.memory_bytes as u64 {
        bail!(
            "snapshot memory_pages ({}) * 65536 ({expected_bytes}) != memory_bytes ({})",
            meta.memory_pages,
            meta.memory_bytes
        );
    }
    let memory = raw[mem_start..].to_vec();
    if memory.len() != meta.memory_bytes {
        bail!(
            "snapshot memory size mismatch: header={} actual={}",
            meta.memory_bytes,
            memory.len()
        );
    }
    Ok(LoadedSnapshot { meta, memory })
}

#[allow(clippy::too_many_arguments)]
fn run_seed_with_snapshot(
    engine: &Engine,
    linker: &Linker<SandboxState>,
    module: &Module,
    expected_wasm_sha256: Option<&str>,
    seed: u64,
    steps: u64,
    faults: &BTreeMap<String, Value>,
    extra_args: &[String],
    base_vfs: &VirtualFs,
    snapshot: &LoadedSnapshot,
) -> Result<RunOutput> {
    if let (Some(snap_sha), Some(actual_sha)) =
        (snapshot.meta.wasm_sha256.as_deref(), expected_wasm_sha256)
        && !snap_sha.eq_ignore_ascii_case(actual_sha)
    {
        bail!("snapshot wasm_sha256 mismatch: snapshot={snap_sha} module={actual_sha}");
    }

    let mut state = SandboxState::new(seed, steps, faults, extra_args, base_vfs.clone());
    state.virtual_ns = snapshot.meta.virtual_ns;
    state.rng = SplitMix64::new(snapshot.meta.rng_state ^ seed.wrapping_mul(0x9e37_79b9_7f4a_7c15));
    state.envs.push(format!("SPOCK_SNAPSHOT_STEP={}", snapshot.meta.steps));
    state.envs.push(format!("SPOCK_SNAPSHOT_SEED={}", snapshot.meta.seed));
    state.envs.push(format!("SPOCK_BRANCH_SEED={seed}"));

    let mut store = Store::new(engine, state);
    configure_p1_store(&mut store)?;

    let instance = linker.instantiate(&mut store, module)?;
    if let Some(mem) = instance.get_memory(&mut store, "memory") {
        let cur_pages = mem.size(&store);
        if snapshot.meta.memory_pages > cur_pages {
            mem.grow(&mut store, snapshot.meta.memory_pages - cur_pages)
                .context("failed growing linear memory to match snapshot")?;
        }
        let data = mem.data_mut(&mut store);
        if data.len() != snapshot.memory.len() {
            bail!(
                "snapshot memory size mismatch: instance has {} bytes, snapshot has {} bytes",
                data.len(),
                snapshot.memory.len()
            );
        }
        data.copy_from_slice(&snapshot.memory);
    } else if !snapshot.memory.is_empty() {
        bail!(
            "snapshot contains {} memory bytes but module exports no `memory`",
            snapshot.memory.len()
        );
    }

    let entry_func =
        if let Ok(resume) = instance.get_typed_func::<(), ()>(&mut store, "spock_resume") {
            resume
        } else {
            instance
                .get_typed_func::<(), ()>(&mut store, "_start")
                .context("WASM module must export WASI `_start` function")?
        };

    let exit_code = match entry_func.call(&mut store, ()) {
        Ok(()) => 0,
        Err(err) => {
            if let Some(exit) = err.downcast_ref::<WasiExit>() {
                exit.0
            } else {
                return Err(err);
            }
        }
    };

    let fuel_remaining = store.get_fuel().unwrap_or(0);
    let fuel_used = DEFAULT_FUEL_LIMIT.saturating_sub(fuel_remaining);
    let st = store.into_data();
    let suffix = String::from_utf8_lossy(&st.stdout).into_owned();
    let suffix_restarts_initial = suffix
        .lines()
        .find(|l| !l.trim().is_empty())
        .and_then(|l| serde_json::from_str::<Value>(l).ok())
        .is_some_and(|v| v.get("state").is_some() && v.get("action").is_none());
    let stdout = if !snapshot.meta.prefix_ndjson.is_empty() && !suffix_restarts_initial {
        let mut combined = snapshot.meta.prefix_ndjson.clone();
        if !combined.ends_with('\n') {
            combined.push('\n');
        }
        combined.push_str(&suffix);
        combined
    } else {
        suffix
    };
    Ok(RunOutput {
        stdout,
        stderr: String::from_utf8_lossy(&st.stderr).into_owned(),
        exit_code,
        warped_ns: st.warped_ns,
        random_bytes: st.random_bytes,
        fuel_used,
        used_snapshot: true,
    })
}

#[allow(clippy::too_many_arguments)]
fn capture_snapshot(
    engine: &Engine,
    linker: &Linker<SandboxState>,
    module: &Module,
    wasm_sha256: Option<String>,
    out_path: &Path,
    seed: u64,
    steps: u64,
    extra_args: &[String],
    base_vfs: &VirtualFs,
) -> Result<WasiSnapshotMeta> {
    let faults = BTreeMap::new();
    let state = SandboxState::new(seed, steps, &faults, extra_args, base_vfs.clone());
    let mut store = Store::new(engine, state);
    configure_p1_store(&mut store)?;

    let instance = linker.instantiate(&mut store, module)?;
    let start = instance
        .get_typed_func::<(), ()>(&mut store, "_start")
        .context("WASM module must export WASI `_start` function")?;

    let exit_code = match start.call(&mut store, ()) {
        Ok(()) => 0,
        Err(err) => {
            if let Some(exit) = err.downcast_ref::<WasiExit>() {
                exit.0
            } else {
                return Err(err);
            }
        }
    };
    if exit_code != 0 {
        let st = store.into_data();
        bail!(
            "snapshot guest exited with code {exit_code}: {}",
            String::from_utf8_lossy(&st.stderr)
        );
    }

    let (memory_pages, memory_bytes) = if let Some(mem) = instance.get_memory(&mut store, "memory")
    {
        (mem.size(&store), mem.data(&store).to_vec())
    } else {
        (0, Vec::new())
    };

    let st = store.into_data();
    let meta = WasiSnapshotMeta {
        version: 1,
        seed,
        steps,
        virtual_ns: st.virtual_ns,
        rng_state: st.rng.state,
        memory_pages,
        memory_bytes: memory_bytes.len(),
        prefix_ndjson: String::from_utf8_lossy(&st.stdout).into_owned(),
        wasm_sha256,
    };
    save_snapshot_file(out_path, &meta, &memory_bytes)?;
    Ok(meta)
}

#[derive(Deserialize)]
struct WorkerReq {
    #[serde(default)]
    entry: Option<String>,
    seed: u64,
    #[serde(default = "default_steps")]
    steps: u64,
    #[serde(default)]
    faults: BTreeMap<String, Value>,
}

fn default_steps() -> u64 {
    100
}

pub fn run(argv: Vec<String>) -> Result<()> {
    run_with_program("spock x dst-wasm", argv)
}

/// Entry point for the standalone `spock-dst-wasm` binary.
pub fn run_standalone(argv: Vec<String>) -> Result<()> {
    run_with_program("spock-dst-wasm", argv)
}

fn run_with_program(program: &str, argv: Vec<String>) -> Result<()> {
    let disable_host_flags = host_flags_disabled();
    if argv.is_empty() || (!disable_host_flags && (argv[0] == "--help" || argv[0] == "-h")) {
        eprintln!(
            "Usage:\n  {program} <MODULE.wasm> [GUEST_ARGS...]          (spock test worker mode)\n  {program} --bench <MODULE.wasm> <SEEDS> [STEPS]  (standalone benchmark)"
        );
        return Ok(());
    }
    validate_wasm_path_arg(&argv[0], disable_host_flags)?;

    let config = build_p1_config();
    let engine = Engine::new(&config)?;
    let mut linker: Linker<SandboxState> = Linker::new(&engine);
    register_deterministic_wasi(&mut linker)?;
    register_spock_dst_extensions(&mut linker)?;

    // Pre-compile mode for R2 `.cwasm` artifact snapshots: `--precompile <in.wasm> <out.cwasm>`.
    // Supports both WASI Preview 1 core modules and WASI Preview 2 components.
    if argv[0] == "--precompile" {
        if argv.len() < 3 {
            bail!("usage: spock-dst-wasm --precompile <MODULE.wasm> <OUT.cwasm>");
        }
        let wasm_path = PathBuf::from(&argv[1]);
        let out_path = PathBuf::from(&argv[2]);
        if is_wasm_component(&wasm_path) {
            let cwasm_bytes = wasi_p2::precompile_component(&wasm_path, &out_path)?;
            println!("{}", json!({ "ok": true, "kind": "component", "cwasm_bytes": cwasm_bytes }));
            return Ok(());
        }
        let module = Module::from_file(&engine, &wasm_path)
            .with_context(|| format!("failed to compile {}", wasm_path.display()))?;
        let bytes = module.serialize()?;
        if let Some(parent) = out_path.parent() {
            let _ = fs::create_dir_all(parent);
        }
        fs::write(&out_path, &bytes)
            .with_context(|| format!("failed writing {}", out_path.display()))?;
        println!("{}", json!({ "ok": true, "kind": "module", "cwasm_bytes": bytes.len() }));
        return Ok(());
    }

    // Snapshot capture mode for R2 branching search:
    // `--snapshot-save <in.wasm> <out.snap> <seed> <steps> [guest_args...]`.
    if argv[0] == "--snapshot-save" {
        if argv.len() < 5 {
            bail!(
                "usage: spock-dst-wasm --snapshot-save <MODULE.wasm> <OUT.snap> <SEED> <STEPS> [ARGS...]"
            );
        }
        let wasm_path = PathBuf::from(&argv[1]);
        let out_path = PathBuf::from(&argv[2]);
        let seed: u64 = argv[3].parse().context("parse SEED")?;
        let steps: u64 = argv[4].parse().context("parse STEPS")?;
        let flags = parse_host_flags(&argv[5..], false)?;
        let (module, wasm_bytes, _) = load_or_compile_module(&engine, &wasm_path, true)?;
        let meta = capture_snapshot(
            &engine,
            &linker,
            &module,
            Some(sha256_hex(&wasm_bytes)),
            &out_path,
            seed,
            steps,
            &flags.guest_args,
            &flags.vfs,
        )?;
        println!(
            "{}",
            json!({
                "ok": true,
                "seed": meta.seed,
                "steps": meta.steps,
                "virtual_ns": meta.virtual_ns,
                "memory_pages": meta.memory_pages,
                "memory_bytes": meta.memory_bytes,
                "prefix_lines": meta.prefix_ndjson.lines().count(),
            })
        );
        return Ok(());
    }

    // Standalone benchmark mode: `--bench <wasm> <seeds> [steps] [--vfs-dir=...] [guest_args...]`.
    if argv[0] == "--bench" {
        if argv.len() < 3 {
            bail!(
                "usage: spock-dst-wasm --bench <MODULE.wasm> <SEEDS> [STEPS] [--vfs-dir=...] [GUEST_ARGS...]"
            );
        }
        let wasm_path = PathBuf::from(&argv[1]);
        let seeds: u64 = argv[2].parse().context("parse SEEDS")?;
        let steps: u64 = argv.get(3).and_then(|s| s.parse().ok()).unwrap_or(50);
        let tail = if argv.len() > 4 { &argv[4..] } else { &[] };
        let flags = parse_host_flags(tail, is_wasm_component(&wasm_path))?;
        let t_compile = Instant::now();
        let (mut runner, cache_hit) = CachedRunner::open(
            &engine,
            &linker,
            &wasm_path,
            &flags.guest_args,
            &flags.vfs,
            &flags.preopen_dirs,
            flags.warm,
            true,
        )?;
        let compile_ms = t_compile.elapsed().as_secs_f64() * 1000.0;
        let (snapshot_mode, boot_fuel, snap_kb) = match &runner {
            CachedRunner::Snapshot(s) => (true, s.boot_fuel(), s.snapshot_bytes() / 1024),
            CachedRunner::Warm(_) => (true, 0, 0),
            CachedRunner::Fresh { .. } | CachedRunner::Component(_) => (false, 0, 0),
        };

        let faults = BTreeMap::new();
        let t_run = Instant::now();
        let mut total_warped_ns = 0u64;
        let mut total_random_bytes = 0u64;
        let mut total_fuel = 0u64;
        let mut first_out = String::new();
        for seed in 0..seeds {
            let out = runner.run_seed(
                &engine,
                &linker,
                seed,
                steps,
                &faults,
                &flags.guest_args,
                &flags.vfs,
            )?;
            if out.exit_code != 0 {
                bail!("seed {seed} exited with {}: {}", out.exit_code, out.stderr);
            }
            if seed == 0 {
                first_out = out.stdout;
            }
            total_warped_ns += out.warped_ns;
            total_random_bytes += out.random_bytes;
            total_fuel += out.fuel_used;
        }
        let elapsed = t_run.elapsed().as_secs_f64();
        let replay =
            runner.run_seed(&engine, &linker, 0, steps, &faults, &flags.guest_args, &flags.vfs)?;
        let deterministic = replay.stdout == first_out;
        println!(
            "{}",
            json!({
                "module": wasm_path.display().to_string(),
                "cache_hit": cache_hit,
                "snapshot_mode": snapshot_mode,
                "boot_fuel": boot_fuel,
                "snapshot_kb": snap_kb,
                "compile_ms": (compile_ms * 10.0).round() / 10.0,
                "seeds": seeds,
                "steps": steps,
                "elapsed_s": (elapsed * 1000.0).round() / 1000.0,
                "seeds_per_sec": (seeds as f64 / elapsed.max(1e-6)).round(),
                "warped_sim_secs": (total_warped_ns as f64 / 1e9).round(),
                "random_bytes": total_random_bytes,
                "avg_fuel": total_fuel / seeds.max(1),
                "bit_for_bit_deterministic": deterministic,
            })
        );
        if !deterministic {
            bail!("NONDETERMINISM DETECTED on seed 0 replay!");
        }
        return Ok(());
    }

    // Persistent `spock test` (`mode = dst`) worker mode.
    let default_wasm = PathBuf::from(&argv[0]);
    let mut flags = parse_host_flags(&argv[1..], is_wasm_component(&default_wasm))?;
    let loaded_snapshot = match std::env::var("SPOCK_WASI_SNAPSHOT") {
        Ok(path) if !path.trim().is_empty() => Some(load_snapshot_file(Path::new(path.trim()))?),
        _ => None,
    };
    let mut cached: Option<(PathBuf, CachedRunner)> = None;

    let stdin = io::stdin();
    let mut stdout = io::stdout().lock();

    for line in stdin.lock().lines() {
        let line = line?;
        if line.trim().is_empty() {
            continue;
        }
        let req: WorkerReq = match serde_json::from_str(&line) {
            Ok(r) => r,
            Err(e) => {
                writeln!(stdout, "{}", json!({ "__spock_error": format!("bad worker req: {e}") }))?;
                stdout.flush()?;
                continue;
            }
        };

        if let Some(entry) = req.entry.as_deref()
            && let Err(e) = validate_wasm_path_arg(entry, disable_host_flags)
        {
            writeln!(stdout, "{}", json!({ "__spock_error": format!("{e:#}") }))?;
            stdout.flush()?;
            continue;
        }
        let wasm_path =
            req.entry.as_deref().map(PathBuf::from).unwrap_or_else(|| default_wasm.clone());
        let is_default_wasm = wasm_path == default_wasm;
        if !is_wasm_component(&wasm_path)
            && let Err(e) = flags.ensure_vfs_loaded()
        {
            writeln!(
                stdout,
                "{}",
                json!({ "__spock_error": format!("failed to preload VFS: {e:#}") })
            )?;
            stdout.flush()?;
            continue;
        }
        let runner = match &mut cached {
            Some((p, r)) if *p == wasm_path => r,
            _ => match CachedRunner::open(
                &engine,
                &linker,
                &wasm_path,
                &flags.guest_args,
                &flags.vfs,
                &flags.preopen_dirs,
                flags.warm,
                is_default_wasm,
            ) {
                Ok((r, _)) => {
                    cached = Some((wasm_path, r));
                    &mut cached.as_mut().expect("cached").1
                }
                Err(e) => {
                    writeln!(
                        stdout,
                        "{}",
                        json!({ "__spock_error": format!("failed to load wasm {}: {e:#}", wasm_path.display()) })
                    )?;
                    stdout.flush()?;
                    continue;
                }
            },
        };

        let run_result = if let Some(snap) = loaded_snapshot.as_ref() {
            runner.run_seed_with_loaded_snapshot(
                &engine,
                &linker,
                req.seed,
                req.steps,
                &req.faults,
                &flags.guest_args,
                &flags.vfs,
                snap,
            )
        } else {
            runner.run_seed(
                &engine,
                &linker,
                req.seed,
                req.steps,
                &req.faults,
                &flags.guest_args,
                &flags.vfs,
            )
        };
        match run_result {
            Ok(out) if out.exit_code == 0 => {
                let _ = out.used_snapshot;
                if !out.stdout.is_empty() {
                    write!(stdout, "{}", out.stdout)?;
                    if !out.stdout.ends_with('\n') {
                        writeln!(stdout)?;
                    }
                }
                writeln!(stdout, r#"{{"__spock_done":true}}"#)?;
            }
            Ok(out) => {
                let msg = if out.stderr.trim().is_empty() {
                    format!("wasm guest exited with code {}", out.exit_code)
                } else {
                    format!("wasm guest exited with code {}: {}", out.exit_code, out.stderr.trim())
                };
                writeln!(stdout, "{}", json!({ "__spock_error": msg }))?;
            }
            Err(e) => {
                writeln!(stdout, "{}", json!({ "__spock_error": format!("{e:#}") }))?;
            }
        }
        stdout.flush()?;
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    struct TestTempDir {
        path: PathBuf,
    }

    impl TestTempDir {
        fn new(tag: &str) -> Self {
            static NEXT_DIR: AtomicU64 = AtomicU64::new(0);
            let id = NEXT_DIR.fetch_add(1, Ordering::Relaxed);
            let path = std::env::temp_dir()
                .join(format!("spock-dst-wasm-test-{tag}-{}-{id}", std::process::id()));
            fs::create_dir_all(&path).expect("create test temp dir");
            Self { path }
        }

        fn path(&self) -> &Path {
            &self.path
        }
    }

    impl Drop for TestTempDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.path);
        }
    }

    fn push_wasm_section(out: &mut Vec<u8>, id: u8, payload: &[u8]) {
        out.push(id);
        let mut len = payload.len();
        loop {
            let mut byte = (len & 0x7f) as u8;
            len >>= 7;
            if len != 0 {
                byte |= 0x80;
            }
            out.push(byte);
            if len == 0 {
                break;
            }
        }
        out.extend_from_slice(payload);
    }

    #[test]
    fn cwasm_cache_key_distinguishes_content_and_engine_config() {
        let config = build_p1_config();
        let engine = Engine::new(&config).expect("engine");

        let wasm_a = b"\0asm\x01\x00\x00\x00AAAA";
        let wasm_b = b"\0asm\x01\x00\x00\x00BBBB";
        assert_eq!(wasm_a.len(), wasm_b.len());

        let key_a = cwasm_cache_key(&engine, wasm_a, P1_CWASM_CONFIG_TAG);
        let key_b = cwasm_cache_key(&engine, wasm_b, P1_CWASM_CONFIG_TAG);
        let key_a_other_cfg = cwasm_cache_key(&engine, wasm_a, "p1:consume_fuel=false");

        assert_ne!(key_a, key_b, "same-size distinct wasm bytes must not collide");
        assert_ne!(key_a, key_a_other_cfg, "engine config change must change cache key");
        assert_eq!(key_a, cwasm_cache_key(&engine, wasm_a, P1_CWASM_CONFIG_TAG));
    }

    #[test]
    fn snapshot_runner_resets_memory_size_after_growth_aba() {
        let config = build_p1_config();
        let engine = Engine::new(&config).expect("engine");
        let mut linker: Linker<SandboxState> = Linker::new(&engine);
        register_deterministic_wasi(&mut linker).expect("register wasi");
        register_spock_dst_extensions(&mut linker).expect("register dst");

        // Build a minimal WASI P1 snapshot guest module in raw Wasm binary format:
        // - imports `wasi_snapshot_preview1.fd_write(i32, i32, i32, i32) -> i32`
        // - exports `memory` (initial 1 page) and `spock_run(seed: i64, steps: i64)`
        // - prints `'0' + memory.size` to stdout (fd 1), then grows memory by 1 page iff seed == 0.
        let mut wasm = vec![0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00];
        push_wasm_section(
            &mut wasm,
            1,
            &[
                2, // count
                0x60, 4, 0x7f, 0x7f, 0x7f, 0x7f, 1, 0x7f, // (i32,i32,i32,i32) -> i32
                0x60, 2, 0x7e, 0x7e, 0, // (i64,i64) -> ()
            ],
        );
        let mut imp = vec![1];
        imp.push(b"wasi_snapshot_preview1".len() as u8);
        imp.extend_from_slice(b"wasi_snapshot_preview1");
        imp.push(b"fd_write".len() as u8);
        imp.extend_from_slice(b"fd_write");
        imp.extend_from_slice(&[0x00, 0x00]); // func, type 0
        push_wasm_section(&mut wasm, 2, &imp);
        push_wasm_section(&mut wasm, 3, &[1, 1]);
        push_wasm_section(&mut wasm, 5, &[1, 0x00, 1]);
        let mut exp = vec![2];
        exp.push(b"memory".len() as u8);
        exp.extend_from_slice(b"memory");
        exp.extend_from_slice(&[0x02, 0x00]);
        exp.push(b"spock_run".len() as u8);
        exp.extend_from_slice(b"spock_run");
        exp.extend_from_slice(&[0x00, 0x01]);
        push_wasm_section(&mut wasm, 7, &exp);
        let body: Vec<u8> = vec![
            0x00, // 0 locals
            0x41, 16, 0x3f, 0x00, 0x41, 48, 0x6a, 0x3a, 0x00, 0x00, 0x41, 0, 0x41, 16, 0x36, 0x02,
            0x00, 0x41, 4, 0x41, 1, 0x36, 0x02, 0x00, 0x41, 1, 0x41, 0, 0x41, 1, 0x41, 8, 0x10,
            0x00, 0x1a, 0x20, 0x00, 0x50, 0x04, 0x40, 0x41, 1, 0x40, 0x00, 0x1a, 0x0b, 0x0b,
        ];
        let mut code = vec![1, body.len() as u8];
        code.extend_from_slice(&body);
        push_wasm_section(&mut wasm, 10, &code);

        let module = Module::new(&engine, &wasm).expect("compile binary wasm");
        let base_vfs = VirtualFs::new();
        let mut runner = SnapshotRunner::try_new_with_bytes(
            &engine,
            &linker,
            &module,
            Some(&wasm),
            &[],
            &base_vfs,
        )
        .expect("try_new")
        .expect("exports spock_run");
        assert!(runner.can_reuse_in_place());
        let faults = BTreeMap::new();

        // A -> B -> A must observe identical initial memory.size (`1`) on every seed.
        let out_a1 = runner.run_seed(0, 1, &faults, &[]).expect("seed 0 first");
        let out_b = runner.run_seed(1, 1, &faults, &[]).expect("seed 1");
        let out_a2 = runner.run_seed(0, 1, &faults, &[]).expect("seed 0 replay");
        assert_eq!(out_a1.stdout, "1");
        assert_eq!(out_b.stdout, "1", "memory.size leaked across seeds");
        assert_eq!(out_a2.stdout, "1", "A/B/A replay observed drifted memory.size");
    }

    #[test]
    fn crypto_sha256_hmac_and_deflate_inflate_are_deterministic() {
        // NIST SHA-256("abc")
        let d = crypto::sha256(b"abc");
        assert_eq!(d[..4], [0xba, 0x78, 0x16, 0xbf], "SHA-256('abc') prefix mismatch: {d:02x?}");

        // HMAC-SHA256 with short key and >64-byte key
        let mac_short = crypto::hmac_sha256(b"key", b"The quick brown fox");
        assert_eq!(mac_short, crypto::hmac_sha256(b"key", b"The quick brown fox"));
        assert_ne!(mac_short, crypto::hmac_sha256(b"key2", b"The quick brown fox"));
        let long_key = vec![0xABu8; 100];
        let mac_long = crypto::hmac_sha256(&long_key, b"payload");
        assert_eq!(mac_long, crypto::hmac_sha256(&long_key, b"payload"));

        // Deflate + inflate round-trip
        let payload = b"spock deterministic simulation testing ".repeat(16);
        let compressed = crypto::deflate(&payload).expect("deflate");
        assert!(compressed.len() < payload.len());
        assert_eq!(crypto::inflate(&compressed, payload.len()).expect("inflate"), payload);
        assert!(crypto::inflate(b"not-valid-deflate-bytes", 1024).is_err());
    }

    #[test]
    fn virtual_net_routes_partitions_drops_duplicates_and_reorders() {
        let mut faults = BTreeMap::new();
        faults.insert("drop".to_owned(), json!(0));
        let mut net = VirtualNet::from_faults(&faults);
        let mut rng = SplitMix64::new(7);

        // Clean FIFO delivery
        assert_eq!(net.send(1, 2, b"a".to_vec(), 100, || rng.next_u64()), 1);
        assert_eq!(net.send(1, 2, b"b".to_vec(), 200, || rng.next_u64()), 1);
        assert_eq!(net.pending(2), 2);
        assert_eq!(net.recv(2, || rng.next_u64()).unwrap().payload, b"a");
        assert_eq!(net.recv(2, || rng.next_u64()).unwrap().payload, b"b");
        assert!(net.recv(2, || rng.next_u64()).is_none());

        // Node isolation & asymmetric link partition
        net.set_partition(1, true);
        assert_eq!(net.send(1, 2, b"blocked".to_vec(), 300, || rng.next_u64()), 0);
        net.set_partition(1, false);
        net.set_link_blocked(1, 2, true);
        assert_eq!(net.send(1, 2, b"blocked".to_vec(), 300, || rng.next_u64()), 0);
        assert_eq!(net.send(2, 1, b"ok".to_vec(), 300, || rng.next_u64()), 1);
        net.set_link_blocked(1, 2, false);

        // 100% drop, 100% duplicate + reorder, then clear_faults
        net.drop_pct = 100;
        assert_eq!(net.send(1, 2, b"dropped".to_vec(), 400, || rng.next_u64()), 0);
        net.drop_pct = 0;
        net.duplicate_pct = 100;
        net.reorder_pct = 100;
        assert_eq!(net.send(1, 2, b"dup".to_vec(), 500, || rng.next_u64()), 1);
        assert_eq!(net.pending(2), 2);
        assert!(net.duplicated_count >= 1);
        assert!(net.recv(2, || rng.next_u64()).is_some());
        net.clear_faults();
        assert_eq!(net.drop_pct, 0);
        assert!(net.partitioned.is_empty());
        assert!(net.blocked_links.is_empty());
    }

    #[test]
    fn virtual_fs_posix_ops_durability_power_loss_and_fault_injection() {
        use vfs::*;

        let mut fs = VirtualFs::default();
        // Directories, files, create/excl/trunc/append, seek/tell/pread/pwrite/set_size/stat/list/rename/unlink/rmdir
        assert_eq!(fs.create_dir(ROOT_FD, "data", 10), ESUCCESS);
        assert_eq!(fs.create_dir(ROOT_FD, "data", 10), EEXIST);
        assert_eq!(fs.create_dir(ROOT_FD, "missing/sub", 10), ENOENT);

        let fd = fs.path_open(ROOT_FD, "data/wal.log", OFLAGS_CREAT | OFLAGS_EXCL, 0, 20).unwrap();
        assert_eq!(
            fs.path_open(ROOT_FD, "data/wal.log", OFLAGS_CREAT | OFLAGS_EXCL, 0, 20),
            Err(EEXIST)
        );
        assert_eq!(fs.fd_write(fd, b"hello ", 30), Ok(6));
        assert_eq!(fs.fd_pwrite(fd, 6, b"world", 31), Ok(5));
        assert_eq!(fs.fd_seek(fd, 0, WHENCE_SET), Ok(0));
        assert_eq!(fs.fd_tell(fd), Ok(0));
        let mut buf = [0u8; 16];
        assert_eq!(fs.fd_read(fd, &mut buf), Ok(11));
        assert_eq!(&buf[..11], b"hello world");
        assert_eq!(fs.fd_seek(fd, -5, WHENCE_CUR), Ok(6));
        assert_eq!(fs.fd_seek(fd, 0, WHENCE_END), Ok(11));
        assert_eq!(fs.fd_seek(fd, -100, WHENCE_SET), Err(EINVAL));
        let mut pbuf = [0u8; 5];
        assert_eq!(fs.fd_pread(fd, 6, &mut pbuf), Ok(5));
        assert_eq!(&pbuf, b"world");
        assert_eq!(fs.stat_fd(fd).unwrap().1, 11);
        assert_eq!(fs.stat_path(ROOT_FD, "/data/wal.log").unwrap().1, 11);
        // Key lengths ("/" = 1, "/data" = 5, "/data/wal.log" = 13) + 11 data bytes = 30.
        assert_eq!(fs.total_bytes(), 30);
        assert_eq!(fs.dirty_file_count(), 1);

        // fsync commits durable layer; subsequent unsynced write is reverted by power_loss
        assert_eq!(fs.fd_sync(fd), ESUCCESS);
        assert_eq!(fs.dirty_file_count(), 0);
        assert_eq!(fs.fd_set_size(fd, 5, 40), ESUCCESS);
        assert_eq!(fs.stat_fd(fd).unwrap().1, 5);
        assert_eq!(fs.dirty_file_count(), 1);

        // Open dir + fsync dir (POSIX directory durability) + list_dir + ENOTEMPTY on remove_dir
        let dfd = fs.path_open(ROOT_FD, "data", OFLAGS_DIRECTORY, 0, 41).unwrap();
        assert_eq!(fs.fd_sync(dfd), ESUCCESS);
        let entries = fs.list_dir(dfd).unwrap();
        assert_eq!(entries, vec![("wal.log".to_owned(), FILETYPE_REGULAR_FILE)]);
        assert_eq!(fs.remove_dir(ROOT_FD, "data"), ENOTEMPTY);
        assert_eq!(fs.fd_close(dfd), ESUCCESS);

        // Rename + corrupt + power_loss restores durable `/data/wal.log` = "hello world"
        let tmp_fd = fs.path_open(ROOT_FD, "tmp.txt", OFLAGS_CREAT, FDFLAGS_APPEND, 42).unwrap();
        assert_eq!(fs.fd_write(tmp_fd, b"abc", 43), Ok(3));
        assert_eq!(fs.rename(ROOT_FD, "tmp.txt", ROOT_FD, "tmp2.txt"), ESUCCESS);
        assert_eq!(fs.unlink_file(ROOT_FD, "tmp2.txt"), ESUCCESS);
        assert!(fs.corrupt_file("/data/wal.log", 0, 0x01));
        assert_eq!(fs.corrupt_count, 1);

        fs.power_loss();
        assert_eq!(fs.power_loss_count, 1);
        // After power_loss, `/data/wal.log` reverts to durable 11-byte content (with bit 0 flipped)
        let fd2 = fs.path_open(ROOT_FD, "/data/wal.log", 0, 0, 50).unwrap();
        let mut after = [0u8; 16];
        assert_eq!(fs.fd_read(fd2, &mut after), Ok(11));
        assert_eq!(after[0], b'h' ^ 0x01);
        assert_eq!(&after[1..11], b"ello world");

        // Fault injection: EIO countdown, torn write, and ENOSPC quota
        fs.write_err_countdown = Some(1);
        assert_eq!(fs.fd_write(fd2, b"1", 51), Ok(1));
        assert_eq!(fs.fd_write(fd2, b"2", 52), Err(EIO));
        fs.torn_write_max_bytes = Some(2);
        assert_eq!(fs.fd_write(fd2, b"WXYZ", 53), Err(EIO));
        assert_eq!(fs.torn_write_count, 1);
        fs.max_bytes = Some(14);
        assert_eq!(fs.fd_write(fd2, b"exceeds-quota", 54), Err(ENOSPC));
        assert_eq!(fs.enospc_count, 1);
        fs.clear_faults();

        // Remove file + empty dir
        assert_eq!(fs.fd_close(fd2), ESUCCESS);
        assert_eq!(fs.fd_close(ROOT_FD), ESUCCESS);
        assert_eq!(fs.unlink_file(ROOT_FD, "data/wal.log"), ESUCCESS);
        assert_eq!(fs.remove_dir(ROOT_FD, "data"), ESUCCESS);

        // mount_host_dir loads nested host files durably
        let tmp = TestTempDir::new("vfs-mount");
        std::fs::create_dir_all(tmp.path().join("sub")).unwrap();
        std::fs::write(tmp.path().join("sub/hello.txt"), b"mounted").unwrap();
        fs.mount_host_dir(tmp.path(), "/mnt").unwrap();
        let mfd = fs.path_open(ROOT_FD, "/mnt/sub/hello.txt", 0, 0, 60).unwrap();
        let mut mbuf = [0u8; 16];
        assert_eq!(fs.fd_read(mfd, &mut mbuf), Ok(7));
        assert_eq!(&mbuf[..7], b"mounted");
    }

    #[test]
    fn sqlite_dev_handles_sql_udfs_types_snapshots_and_errors() {
        let mut dev = SqliteDev::default();
        let mut rpc = |req: Value| -> Value {
            let mut s = serde_json::to_vec(&req).unwrap();
            s.push(b'\n');
            dev.write(&s);
            let mut out = vec![0u8; 8192];
            let n = dev.read(&mut out);
            serde_json::from_slice(&out[..n]).unwrap()
        };

        assert_eq!(rpc(json!({"op": "version"}))["ok"], json!(true));
        let db = rpc(json!({"op": "open"}))["db"].as_u64().unwrap();

        assert_eq!(
            rpc(json!({
                "op": "exec_batch",
                "db": db,
                "sql": "CREATE TABLE t(id INTEGER PRIMARY KEY, name TEXT, score REAL, raw BLOB, note TEXT);"
            }))["ok"],
            json!(true)
        );
        // Snapshot empty table, insert row with all JSON->SQL types, verify, then restore!
        assert_eq!(rpc(json!({"op": "snapshot"}))["ok"], json!(true));

        let ins = rpc(json!({
            "op": "exec",
            "db": db,
            "sql": "INSERT INTO t VALUES(?1, ?2, ?3, ?4, ?5)",
            "params": [1, "alice", 2.5, {"__blob": [1, 2, 3]}, null]
        }));
        assert_eq!(ins["ok"], json!(true));
        assert_eq!(ins["changes"], json!(1));

        // Duplicate PK -> ConstraintViolation error (code 19)
        let dup = rpc(json!({
            "op": "exec",
            "db": db,
            "sql": "INSERT INTO t(id) VALUES(1)"
        }));
        assert_eq!(dup["ok"], json!(false));
        assert_eq!(dup["code"], json!(19));

        // Built-in deterministic UDFs (`if`, `log10`, `sqrt`) + custom SQL UDF
        assert_eq!(
            rpc(json!({
                "op": "create_sql_function",
                "db": db,
                "name": "double_it",
                "argc": 1,
                "sql": "SELECT ?1 * 2"
            }))["ok"],
            json!(true)
        );
        let q = rpc(json!({
            "op": "exec",
            "db": db,
            "sql": "SELECT id, name, score, raw, note, if(1, 'yes', 'no'), sqrt(9.0), log10(100.0), double_it(21) FROM t"
        }));
        assert_eq!(q["ok"], json!(true));
        let row = &q["rows"][0];
        assert_eq!(row[0], json!(1));
        assert_eq!(row[1], json!("alice"));
        assert_eq!(row[3], json!({"__blob": [1, 2, 3]}));
        assert_eq!(row[5], json!("yes"));
        assert_eq!(row[6], json!(3.0));
        assert_eq!(row[7], json!(2.0));
        assert_eq!(row[8], json!(42));

        // Transaction state & empty SQL
        assert_eq!(
            rpc(json!({"op": "exec", "db": db, "sql": "BEGIN"}))["in_transaction"],
            json!(true)
        );
        assert_eq!(rpc(json!({"op": "in_transaction", "db": db}))["in_transaction"], json!(true));
        assert_eq!(
            rpc(json!({"op": "exec", "db": db, "sql": "COMMIT"}))["in_transaction"],
            json!(false)
        );
        assert_eq!(rpc(json!({"op": "exec", "db": db, "sql": "   "}))["ok"], json!(true));

        // Restore snapshot rolls back the inserted row
        assert_eq!(rpc(json!({"op": "restore"}))["ok"], json!(true));
        let after = rpc(json!({"op": "exec", "db": db, "sql": "SELECT COUNT(*) FROM t"}));
        assert_eq!(after["rows"][0][0], json!(0));

        // Close & error paths
        assert_eq!(rpc(json!({"op": "close", "db": db}))["ok"], json!(true));
        assert_eq!(rpc(json!({"op": "exec", "db": db, "sql": "SELECT 1"}))["ok"], json!(false));
        assert_eq!(rpc(json!({"op": "nope"}))["ok"], json!(false));
    }

    #[test]
    fn ctl_device_exercises_every_control_plane_op() {
        let mut st = SandboxState::new(42, 10, &BTreeMap::new(), &[], VirtualFs::new());
        let mut call = |req: Value| -> Value {
            let mut s = serde_json::to_vec(&req).unwrap();
            s.push(b'\n');
            ctl_write(&mut st, &s);
            let mut out = vec![0u8; 8192];
            let n = ctl_read(&mut st, &mut out);
            serde_json::from_slice(&out[..n]).unwrap()
        };

        assert_eq!(call(json!({"op": "ping"}))["ok"], json!(true));
        assert_eq!(
            call(
                json!({"op": "trace.enable", "channels": ["vfs", "net", "clock", "faults", "snapshot"]})
            )["ok"],
            json!(true)
        );

        assert_eq!(call(json!({"op": "snapshot.save", "name": "s0"}))["ok"], json!(true));
        assert_eq!(call(json!({"op": "vfs.inject_write_err", "count": 1}))["ok"], json!(true));
        assert_eq!(call(json!({"op": "vfs.inject_torn_write", "max_bytes": 4}))["ok"], json!(true));
        assert_eq!(call(json!({"op": "vfs.set_max_bytes", "bytes": 2048}))["ok"], json!(true));
        assert_eq!(
            call(json!({"op": "vfs.corrupt_file", "path": "/missing", "offset": 0}))["changed"],
            json!(false)
        );
        assert_eq!(call(json!({"op": "vfs.power_loss"}))["power_losses"], json!(1));
        assert_eq!(call(json!({"op": "vfs.stats"}))["power_losses"], json!(1));

        let t0 = call(json!({"op": "time.now"}))["mono_ms"].as_u64().unwrap();
        let t1 = call(json!({"op": "time.advance_ms", "ms": 500}))["mono_ms"].as_u64().unwrap();
        assert_eq!(t1, t0 + 500);
        assert_eq!(call(json!({"op": "time.jump_wall_ms", "delta_ms": -1000}))["ok"], json!(true));

        assert_eq!(
            call(json!({"op": "net.partition", "node": 1, "isolated": true}))["ok"],
            json!(true)
        );
        assert_eq!(
            call(
                json!({"op": "net.partition", "from": 1, "to": 2, "blocked": true, "asymmetric": false})
            )["ok"],
            json!(true)
        );
        assert_eq!(
            call(
                json!({"op": "net.set_faults", "drop_pct": 10, "reorder_pct": 20, "duplicate_pct": 5})
            )["ok"],
            json!(true)
        );
        assert_eq!(call(json!({"op": "net.stats"}))["ok"], json!(true));
        assert_eq!(call(json!({"op": "net.heal"}))["ok"], json!(true));

        for intensity in ["low", "medium", "high"] {
            assert_eq!(
                call(
                    json!({"op": "faults.chaos", "intensity": intensity, "domains": ["vfs", "net"]})
                )["ok"],
                json!(true)
            );
        }
        assert_eq!(call(json!({"op": "faults.clear"}))["ok"], json!(true));

        assert_eq!(call(json!({"op": "snapshot.restore", "name": "s0"}))["ok"], json!(true));
        assert_eq!(call(json!({"op": "snapshot.restore", "name": "nope"}))["ok"], json!(false));

        let evs = call(json!({"op": "trace.read", "channel": "faults"}))["events"]
            .as_array()
            .unwrap()
            .len();
        assert!(evs >= 4);
        assert_eq!(call(json!({"op": "trace.disable"}))["ok"], json!(true));
        assert_eq!(call(json!({"op": "unknown_op"}))["ok"], json!(false));

        // Bad JSON line returns ok: false
        ctl_write(&mut st, b"{not json\n");
        let mut err_buf = vec![0u8; 512];
        let n = ctl_read(&mut st, &mut err_buf);
        let err_v: Value = serde_json::from_slice(&err_buf[..n]).unwrap();
        assert_eq!(err_v["ok"], json!(false));
    }

    #[test]
    fn warm_ctrl_snapshots_resets_and_returns_seed_output() {
        let (req_tx, req_rx) = std::sync::mpsc::channel();
        let (resp_tx, resp_rx) = std::sync::mpsc::channel();

        let mut st = SandboxState::new(0, 0, &BTreeMap::new(), &[], VirtualFs::new());
        st.warm_ctrl = Some(WarmCtrl::new(req_rx, resp_tx));

        req_tx.send(warm::WarmSeedReq { seed: 77, steps: 5, faults: BTreeMap::new() }).unwrap();
        drop(req_tx);

        // First warm_read snapshots post-boot state and delivers seed 77 JSON line
        let mut buf = [0u8; 256];
        let (n, refilled) = warm_read(&mut st, DEFAULT_FUEL_LIMIT - 100, &mut buf).unwrap();
        assert!(refilled);
        let req_json: Value = serde_json::from_slice(&buf[..n]).unwrap();
        assert_eq!(req_json["seed"], json!(77));
        assert_eq!(req_json["steps"], json!(5));

        // Guest prints trace output and writes completion sentinel to /dev/spock_seed
        st.stdout.extend_from_slice(b"{\"state\":{\"x\":0}}\n");
        let _ = warm_write(&mut st, DEFAULT_FUEL_LIMIT - 500, b"done\n");
        let out = resp_rx.recv().unwrap();
        assert_eq!(out.stdout, "{\"state\":{\"x\":0}}\n");
        assert_eq!(out.exit_code, 0);

        // Next warm_read sees closed channel -> clean EOF (0 bytes)
        let (n2, refilled2) = warm_read(&mut st, DEFAULT_FUEL_LIMIT, &mut buf).unwrap();
        assert_eq!(n2, 0);
        assert!(!refilled2);
    }

    #[test]
    fn parse_host_flags_stops_at_double_dash() {
        let raw: Vec<String> =
            vec!["--warm", "--", "--vfs-dir=/etc", "--vfs-mount=/tmp:/mnt", "--warm", "guest-arg"]
                .into_iter()
                .map(String::from)
                .collect();
        let flags = parse_host_flags(&raw, true).expect("parse host flags");
        assert!(flags.warm);
        assert!(flags.preopen_dirs.is_empty());
        assert_eq!(
            flags.guest_args,
            vec!["--vfs-dir=/etc", "--vfs-mount=/tmp:/mnt", "--warm", "guest-arg"]
        );

        let raw2: Vec<String> =
            vec!["--", "--warm", "--vfs-dir", "/etc"].into_iter().map(String::from).collect();
        let flags2 = parse_host_flags(&raw2, true).expect("parse host flags 2");
        assert!(!flags2.warm);
        assert!(flags2.preopen_dirs.is_empty());
        assert_eq!(flags2.guest_args, vec!["--warm", "--vfs-dir", "/etc"]);
    }

    // -----------------------------------------------------------------------
    // Round-3 Regression Tests (R3-DST-01 .. R3-DST-14)
    // -----------------------------------------------------------------------

    fn sqlite_rpc(dev: &mut SqliteDev, req: Value) -> Value {
        let mut s = serde_json::to_vec(&req).unwrap();
        s.push(b'\n');
        dev.write(&s);
        let mut out = vec![0u8; 65_536];
        let n = dev.read(&mut out);
        serde_json::from_slice(&out[..n]).unwrap()
    }

    #[test]
    fn r3_dst_01_sqlite_denies_host_fs_escape_and_unsafe_pragmas() {
        let tmp = TestTempDir::new("sqlite-escape");
        let escape_db = tmp.path().join("escaped.sqlite");
        let vacuum_db = tmp.path().join("vacuum.sqlite");

        let mut dev = SqliteDev::new_seeded(42);
        let db = sqlite_rpc(&mut dev, json!({"op": "open"}))["db"].as_u64().unwrap();
        assert_eq!(
            sqlite_rpc(&mut dev, json!({"op": "exec", "db": db, "sql": "CREATE TABLE x(v INT)"}))["ok"],
            json!(true)
        );

        // ATTACH DATABASE must be denied and must not create host files.
        let attach_sql = format!("ATTACH DATABASE '{}' AS hostdb", escape_db.display());
        let res = sqlite_rpc(&mut dev, json!({"op": "exec", "db": db, "sql": attach_sql}));
        assert_eq!(res["ok"], json!(false));
        assert!(!escape_db.exists(), "ATTACH created a host file!");

        // VACUUM INTO must be denied and must not create host files.
        let vacuum_sql = format!("VACUUM INTO '{}'", vacuum_db.display());
        let res = sqlite_rpc(&mut dev, json!({"op": "exec", "db": db, "sql": vacuum_sql}));
        assert_eq!(res["ok"], json!(false));
        assert!(!vacuum_db.exists(), "VACUUM INTO created a host file!");

        // load_extension must be denied.
        let res = sqlite_rpc(
            &mut dev,
            json!({"op": "exec", "db": db, "sql": "SELECT load_extension('/tmp/nope.so')"}),
        );
        assert_eq!(res["ok"], json!(false));

        // Unsafe pragmas must be denied.
        for bad_pragma in [
            "PRAGMA temp_store = FILE",
            "PRAGMA temp_store = 1",
            "PRAGMA journal_mode = WAL",
            "PRAGMA temp_store_directory = '/tmp'",
            "PRAGMA writable_schema = ON",
        ] {
            let res = sqlite_rpc(&mut dev, json!({"op": "exec", "db": db, "sql": bad_pragma}));
            assert_eq!(res["ok"], json!(false), "{bad_pragma} should be denied");
        }

        // Safe allowlisted pragmas must succeed.
        for ok_pragma in [
            "PRAGMA table_info('x')",
            "PRAGMA index_list('x')",
            "PRAGMA foreign_key_list('x')",
            "PRAGMA foreign_keys = ON",
            "PRAGMA user_version = 7",
            "PRAGMA temp_store",
            "PRAGMA temp_store = MEMORY",
        ] {
            let res = sqlite_rpc(&mut dev, json!({"op": "exec", "db": db, "sql": ok_pragma}));
            assert_eq!(res["ok"], json!(true), "{ok_pragma} should be allowed: {res}");
        }

        // Helper connection inside `create_sql_function` must also deny load_extension / unsafe ops.
        assert_eq!(
            sqlite_rpc(
                &mut dev,
                json!({
                    "op": "create_sql_function",
                    "db": db,
                    "name": "evil_udf",
                    "argc": 1,
                    "sql": "SELECT load_extension(?1)"
                })
            )["ok"],
            json!(true)
        );
        let udf_res = sqlite_rpc(
            &mut dev,
            json!({"op": "exec", "db": db, "sql": "SELECT evil_udf('/tmp/x')"}),
        );
        assert_eq!(udf_res["ok"], json!(false));
    }

    #[test]
    fn r3_dst_02_cwasm_cache_dir_security_and_atomic_staging() {
        let tmp = TestTempDir::new("cwasm-sec");
        let good_dir = tmp.path().join("good-cache");
        assert!(ensure_secure_cache_dir(&good_dir));
        assert!(verify_secure_cache_dir(&good_dir));

        // Write atomically twice concurrently/sequentially and verify file permissions.
        write_cwasm_cache_atomic(&good_dir, "testkey", b"payload-1").expect("write 1");
        write_cwasm_cache_atomic(&good_dir, "testkey", b"payload-2").expect("write 2");
        let cached_file = good_dir.join("testkey.cwasm");
        assert!(is_secure_cwasm_file(&cached_file));
        assert_eq!(fs::read(&cached_file).unwrap(), b"payload-2");

        #[cfg(unix)]
        {
            use std::os::unix::fs::{PermissionsExt as _, symlink};

            // Symlink cache dir must be rejected.
            let link_dir = tmp.path().join("link-cache");
            symlink(&good_dir, &link_dir).unwrap();
            assert!(!verify_secure_cache_dir(&link_dir));
            assert!(write_cwasm_cache_atomic(&link_dir, "k", b"x").is_err());

            // World-writable (0o777) cache dir must be rejected.
            let open_dir = tmp.path().join("open-cache");
            fs::create_dir(&open_dir).unwrap();
            fs::set_permissions(&open_dir, fs::Permissions::from_mode(0o777)).unwrap();
            assert!(!verify_secure_cache_dir(&open_dir));

            // Group/world-readable cache file must be rejected.
            fs::set_permissions(&cached_file, fs::Permissions::from_mode(0o644)).unwrap();
            assert!(!is_secure_cwasm_file(&cached_file));
        }

        // `resolve_cwasm_env_file` must return None when SPOCK_CWASM_FILE is unset or unauthorized.
        assert!(resolve_cwasm_env_file(b"wasm-bytes", false).is_none());
    }

    #[test]
    fn r3_dst_03_vfs_mount_skips_symlinks_enforces_depth_budget_and_normalizes_prefix() {
        let tmp = TestTempDir::new("vfs-r3-03");
        let outside = TestTempDir::new("vfs-outside");
        fs::write(outside.path().join("secret.txt"), b"TOP-SECRET").unwrap();

        fs::create_dir_all(tmp.path().join("sub")).unwrap();
        fs::write(tmp.path().join("sub/ok.txt"), b"hello").unwrap();

        #[cfg(unix)]
        {
            use std::os::unix::fs::symlink;
            symlink(outside.path().join("secret.txt"), tmp.path().join("escape.txt")).unwrap();
            symlink(outside.path(), tmp.path().join("escape_dir")).unwrap();
        }

        let mut vfs = VirtualFs::new();
        // Trailing slash normalization: `/app/` -> `/app/sub/ok.txt` (never `/app//sub/ok.txt`).
        vfs.mount_host_dir(tmp.path(), "/app/").unwrap();
        assert!(vfs.nodes.contains_key("/app/sub/ok.txt"));
        assert!(!vfs.nodes.keys().any(|k| k.contains("//")));
        assert!(!vfs.nodes.contains_key("/app/escape.txt"));
        assert!(!vfs.nodes.contains_key("/app/escape_dir"));
        assert!(!vfs.nodes.contains_key("/app/escape_dir/secret.txt"));

        // Depth limit enforced.
        let deep = TestTempDir::new("vfs-depth");
        fs::create_dir_all(deep.path().join("a/b/c")).unwrap();
        fs::write(deep.path().join("a/b/c/f.txt"), b"x").unwrap();
        let mut vfs_depth = VirtualFs::new();
        assert!(vfs_depth.mount_host_dir_with_limits(deep.path(), "/", 2, 1024 * 1024).is_err());

        // Byte budget enforced.
        let mut vfs_budget = VirtualFs::new();
        assert!(vfs_budget.mount_host_dir_with_limits(tmp.path(), "/", 16, 2).is_err());
    }

    #[test]
    fn r3_dst_04_deflate_bomb_vfs_quota_net_ctl_and_store_limits() {
        // 1. Deflate bomb: 1 MiB of zeros compresses to ~1 KiB, but `inflate(..., 1024)` aborts cleanly.
        let zeros = vec![0u8; 1024 * 1024];
        let bomb = crypto::deflate(&zeros).expect("deflate zeros");
        assert!(bomb.len() < 4096);
        let err = crypto::inflate(&bomb, 1024).expect_err("deflate bomb must fail cap");
        assert_eq!(err.kind(), io::ErrorKind::WriteZero);

        // 2. VirtualFs default quota + `fd_set_size` + torn write quota enforcement.
        let mut fs = VirtualFs::new();
        assert_eq!(fs.max_bytes, Some(vfs::DEFAULT_MAX_BYTES));
        fs.max_bytes = Some(16);
        let fd = fs.path_open(ROOT_FD, "f.bin", vfs::OFLAGS_CREAT, 0, 1).unwrap();
        assert_eq!(fs.fd_set_size(fd, 100, 2), vfs::ENOSPC);
        fs.torn_write_max_bytes = Some(8);
        assert_eq!(fs.fd_pwrite(fd, 100, b"12345678", 3), Err(vfs::ENOSPC));
        fs.clear_faults();
        assert_eq!(fs.max_bytes, Some(vfs::DEFAULT_MAX_BYTES));

        // 3. VirtualNet queue cap.
        let mut net = VirtualNet::default();
        let mut rng = SplitMix64::new(1);
        let huge = vec![0u8; net::MAX_NET_PACKET_BYTES + 1];
        assert_eq!(net.send(1, 2, huge, 10, || rng.next_u64()), 0);
        assert_eq!(net.dropped_count, 1);

        // 4. CtlState snapshot limit & buffer cap.
        let mut st = SandboxState::new(1, 1, &BTreeMap::new(), &[], VirtualFs::new());
        for i in 0..ctl::MAX_CTL_SNAPSHOTS {
            let mut req =
                serde_json::to_vec(&json!({"op": "snapshot.save", "name": format!("s{i}")}))
                    .unwrap();
            req.push(b'\n');
            ctl_write(&mut st, &req);
        }
        let mut drain = vec![0u8; 4096];
        while ctl_read(&mut st, &mut drain) > 0 {}
        let mut over =
            serde_json::to_vec(&json!({"op": "snapshot.save", "name": "extra"})).unwrap();
        over.push(b'\n');
        ctl_write(&mut st, &over);
        let n = ctl_read(&mut st, &mut drain);
        let resp: Value = serde_json::from_slice(&drain[..n]).unwrap();
        assert_eq!(resp["ok"], json!(false));

        // 5. P1 stdio buffer cap.
        let mut buf = Vec::new();
        let big_chunk = vec![b'A'; MAX_STDIO_BYTES + 4096];
        append_capped_stdio(&mut buf, &big_chunk);
        assert_eq!(buf.len(), MAX_STDIO_BYTES);

        // 6. StoreLimits blocks runaway memory.grow inside Wasmtime Store.
        let config = build_p1_config();
        let engine = Engine::new(&config).expect("engine");
        let mut linker: Linker<SandboxState> = Linker::new(&engine);
        register_deterministic_wasi(&mut linker).unwrap();
        register_spock_dst_extensions(&mut linker).unwrap();

        // Module whose `_start` tries `memory.grow(5000)` (~320 MiB > 256 MiB StoreLimits)
        // and traps with unreachable if grow succeeds (i.e. != -1).
        let mut wasm = vec![0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00];
        push_wasm_section(&mut wasm, 1, &[1, 0x60, 0, 0]);
        push_wasm_section(&mut wasm, 3, &[1, 0]);
        push_wasm_section(&mut wasm, 5, &[1, 0x00, 1]);
        let mut exp = vec![2];
        exp.push(b"memory".len() as u8);
        exp.extend_from_slice(b"memory");
        exp.extend_from_slice(&[0x02, 0x00]);
        exp.push(b"_start".len() as u8);
        exp.extend_from_slice(b"_start");
        exp.extend_from_slice(&[0x00, 0x00]);
        push_wasm_section(&mut wasm, 7, &exp);
        // i32.const 5000 (0x88, 0x27), memory.grow 0, i32.const -1 (0x7f), i32.ne (0x47), if unreachable end
        let body = vec![
            0x00, 0x41, 0x88, 0x27, 0x40, 0x00, 0x41, 0x7f, 0x47, 0x04, 0x40, 0x00, 0x0b, 0x0b,
        ];
        let mut code = vec![1, body.len() as u8];
        code.extend_from_slice(&body);
        push_wasm_section(&mut wasm, 10, &code);

        let module = Module::new(&engine, &wasm).unwrap();
        let pre = linker.instantiate_pre(&module).unwrap();
        let out = run_seed_fresh(&engine, &pre, 0, 1, &BTreeMap::new(), &[], &VirtualFs::new())
            .expect("StoreLimits should deny 5000-page grow by returning -1");
        assert_eq!(out.exit_code, 0);
    }

    #[test]
    fn r3_dst_05_sqlite_progress_handler_and_limits_abort_runaway_queries() {
        let mut dev = SqliteDev::new_seeded(7);
        let db = sqlite_rpc(&mut dev, json!({"op": "open"}))["db"].as_u64().unwrap();

        // Infinite recursive CTE must be aborted deterministically by `progress_handler`.
        let runaway = sqlite_rpc(
            &mut dev,
            json!({
                "op": "exec",
                "db": db,
                "sql": "WITH RECURSIVE cnt(x) AS (SELECT 1 UNION ALL SELECT x+1 FROM cnt) SELECT SUM(x) FROM cnt"
            }),
        );
        assert_eq!(runaway["ok"], json!(false), "runaway recursive CTE should be aborted");
        assert_eq!(runaway["code"], json!(9), "expected SQLITE_INTERRUPT (9): {runaway}");

        // Normal query right after still works because progress counter resets per query.
        let ok = sqlite_rpc(&mut dev, json!({"op": "exec", "db": db, "sql": "SELECT 1 + 1"}));
        assert_eq!(ok["ok"], json!(true));
        assert_eq!(ok["rows"][0][0], json!(2));

        // Open connection cap enforced.
        for _ in 1..sqlite_dev::MAX_SQLITE_CONNS {
            assert_eq!(sqlite_rpc(&mut dev, json!({"op": "open"}))["ok"], json!(true));
        }
        let over_conn = sqlite_rpc(&mut dev, json!({"op": "open"}));
        assert_eq!(over_conn["ok"], json!(false));

        // Deeply nested expression rejected by SQLITE_LIMIT_EXPR_DEPTH.
        let mut deep_expr = "1".to_owned();
        for _ in 0..200 {
            deep_expr = format!("({deep_expr} + 1)");
        }
        let deep_res = sqlite_rpc(
            &mut dev,
            json!({"op": "exec", "db": db, "sql": format!("SELECT {deep_expr}")}),
        );
        assert_eq!(deep_res["ok"], json!(false));
    }

    #[test]
    fn r3_dst_06_snapshot_validation_rejects_bad_headers_sizes_and_sha256() {
        let tmp = TestTempDir::new("snap-val");

        // 1. Bad version
        let bad_ver = tmp.path().join("bad_ver.snap");
        let meta = WasiSnapshotMeta {
            version: 99,
            seed: 1,
            steps: 1,
            virtual_ns: 1_000_000_000,
            rng_state: 1,
            memory_pages: 0,
            memory_bytes: 0,
            prefix_ndjson: String::new(),
            wasm_sha256: None,
        };
        save_snapshot_file(&bad_ver, &meta, &[]).unwrap();
        assert!(load_snapshot_file(&bad_ver).is_err());

        // 2. memory_pages > MAX_SNAPSHOT_PAGES
        let huge_pages = tmp.path().join("huge_pages.snap");
        let mut m2 = meta.clone();
        m2.version = 1;
        m2.memory_pages = MAX_SNAPSHOT_PAGES + 1;
        m2.memory_bytes = ((MAX_SNAPSHOT_PAGES + 1) * 65_536) as usize;
        save_snapshot_file(&huge_pages, &m2, &[]).unwrap();
        assert!(load_snapshot_file(&huge_pages).is_err());

        // 3. memory_pages * 65536 != memory_bytes
        let mismatch = tmp.path().join("mismatch.snap");
        let mut m3 = meta.clone();
        m3.version = 1;
        m3.memory_pages = 1;
        m3.memory_bytes = 1234;
        save_snapshot_file(&mismatch, &m3, &vec![0u8; 1234]).unwrap();
        assert!(load_snapshot_file(&mismatch).is_err());

        // 4. Valid 1-page snapshot rejected on wasm_sha256 mismatch or module page mismatch.
        let valid = tmp.path().join("valid.snap");
        let mut m4 = meta.clone();
        m4.version = 1;
        m4.memory_pages = 1;
        m4.memory_bytes = 65_536;
        m4.wasm_sha256 = Some("deadbeef".to_owned());
        save_snapshot_file(&valid, &m4, &vec![0u8; 65_536]).unwrap();
        let loaded = load_snapshot_file(&valid).expect("valid snapshot loads");

        let config = build_p1_config();
        let engine = Engine::new(&config).unwrap();
        let mut linker: Linker<SandboxState> = Linker::new(&engine);
        register_deterministic_wasi(&mut linker).unwrap();
        register_spock_dst_extensions(&mut linker).unwrap();

        // Build a 2-page module to also verify instance.len() != snapshot.len() bails instead of truncating.
        let mut wasm = vec![0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00];
        push_wasm_section(&mut wasm, 1, &[1, 0x60, 0, 0]);
        push_wasm_section(&mut wasm, 3, &[1, 0]);
        push_wasm_section(&mut wasm, 5, &[1, 0x00, 2]); // 2 pages!
        let mut exp = vec![2];
        exp.push(b"memory".len() as u8);
        exp.extend_from_slice(b"memory");
        exp.extend_from_slice(&[0x02, 0x00]);
        exp.push(b"_start".len() as u8);
        exp.extend_from_slice(b"_start");
        exp.extend_from_slice(&[0x00, 0x00]);
        push_wasm_section(&mut wasm, 7, &exp);
        push_wasm_section(&mut wasm, 10, &[1, 2, 0x00, 0x0b]);
        let module = Module::new(&engine, &wasm).unwrap();

        // SHA-256 mismatch must bail.
        assert!(
            run_seed_with_snapshot(
                &engine,
                &linker,
                &module,
                Some("00000000"),
                0,
                1,
                &BTreeMap::new(),
                &[],
                &VirtualFs::new(),
                &loaded,
            )
            .is_err()
        );
        // Matching SHA-256 but 2-page instance vs 1-page snapshot must bail (not silently truncate).
        assert!(
            run_seed_with_snapshot(
                &engine,
                &linker,
                &module,
                Some("deadbeef"),
                0,
                1,
                &BTreeMap::new(),
                &[],
                &VirtualFs::new(),
                &loaded,
            )
            .is_err()
        );
    }

    #[test]
    fn r3_dst_07_snapshot_runner_isolates_non_exported_mutable_globals_and_restores_env() {
        let config = build_p1_config();
        let engine = Engine::new(&config).unwrap();
        let mut linker: Linker<SandboxState> = Linker::new(&engine);
        register_deterministic_wasi(&mut linker).unwrap();
        register_spock_dst_extensions(&mut linker).unwrap();

        // Module with a NON-EXPORTED mutable i32 global initialized to 0.
        // `spock_run` prints `'0' + g` and increments `g += 1`.
        let mut wasm = vec![0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00];
        push_wasm_section(
            &mut wasm,
            1,
            &[2, 0x60, 4, 0x7f, 0x7f, 0x7f, 0x7f, 1, 0x7f, 0x60, 2, 0x7e, 0x7e, 0],
        );
        let mut imp = vec![1];
        imp.push(b"wasi_snapshot_preview1".len() as u8);
        imp.extend_from_slice(b"wasi_snapshot_preview1");
        imp.push(b"fd_write".len() as u8);
        imp.extend_from_slice(b"fd_write");
        imp.extend_from_slice(&[0x00, 0x00]);
        push_wasm_section(&mut wasm, 2, &imp);
        push_wasm_section(&mut wasm, 3, &[1, 1]);
        push_wasm_section(&mut wasm, 5, &[1, 0x00, 1]);
        // Global section (id=6): 1 mutable i32 global = 0 (NOT exported!)
        push_wasm_section(&mut wasm, 6, &[1, 0x7f, 0x01, 0x41, 0x00, 0x0b]);
        let mut exp = vec![2];
        exp.push(b"memory".len() as u8);
        exp.extend_from_slice(b"memory");
        exp.extend_from_slice(&[0x02, 0x00]);
        exp.push(b"spock_run".len() as u8);
        exp.extend_from_slice(b"spock_run");
        exp.extend_from_slice(&[0x00, 0x01]);
        push_wasm_section(&mut wasm, 7, &exp);
        let body: Vec<u8> = vec![
            0x00, // 0 locals
            // mem[16] = '0' + global.get 0
            0x41, 16, 0x23, 0x00, 0x41, 48, 0x6a, 0x3a, 0x00, 0x00,
            // global.set 0 (global.get 0 + 1)
            0x23, 0x00, 0x41, 1, 0x6a, 0x24, 0x00,
            // iov = { ptr: 16, len: 1 } at offset 0
            0x41, 0, 0x41, 16, 0x36, 0x02, 0x00, 0x41, 4, 0x41, 1, 0x36, 0x02, 0x00,
            // fd_write(1, 0, 1, 8)
            0x41, 1, 0x41, 0, 0x41, 1, 0x41, 8, 0x10, 0x00, 0x1a, 0x0b,
        ];
        let mut code = vec![1, body.len() as u8];
        code.extend_from_slice(&body);
        push_wasm_section(&mut wasm, 10, &code);

        let module = Module::new(&engine, &wasm).unwrap();
        let mut runner = SnapshotRunner::try_new_with_bytes(
            &engine,
            &linker,
            &module,
            Some(&wasm),
            &[],
            &VirtualFs::new(),
        )
        .unwrap()
        .unwrap();
        assert!(
            !runner.can_reuse_in_place(),
            "non-exported mutable global must disable in-place reuse"
        );

        let faults = BTreeMap::new();
        assert_eq!(runner.run_seed(0, 1, &faults, &[]).unwrap().stdout, "0");
        assert_eq!(runner.run_seed(1, 1, &faults, &[]).unwrap().stdout, "0");
        assert_eq!(runner.run_seed(0, 1, &faults, &[]).unwrap().stdout, "0");

        // Verify `SandboxState::reset_for_seed` preserves `wall_offset_ns`, `HOME=/`, `TMPDIR=/tmp`.
        let mut st = SandboxState::new(0, 0, &faults, &[], VirtualFs::new());
        st.reset_for_seed(
            5,
            10,
            &faults,
            &[],
            VirtualFs::new(),
            2_000_000_000,
            -500_000_000,
            VirtualNet::default(),
        );
        assert_eq!(st.wall_offset_ns, -500_000_000);
        assert!(st.envs.contains(&"HOME=/".to_owned()));
        assert!(st.envs.contains(&"TMPDIR=/tmp".to_owned()));
    }

    #[test]
    fn r3_dst_08_warm_ctrl_reset_empty_read_reentry_drop_and_sqlite_boot_snapshots() {
        let (req_tx, req_rx) = std::sync::mpsc::channel();
        let (resp_tx, resp_rx) = std::sync::mpsc::channel();

        let mut st = SandboxState::new(0, 0, &BTreeMap::new(), &[], VirtualFs::new());
        st.wall_offset_ns = 123_000_000;
        let db = sqlite_rpc(&mut st.sqlite_dev, json!({"op": "open"}))["db"].as_u64().unwrap();
        assert_eq!(
            sqlite_rpc(
                &mut st.sqlite_dev,
                json!({"op": "exec_batch", "db": db, "sql": "CREATE TABLE boot_t(v INT); INSERT INTO boot_t VALUES(1);"})
            )["ok"],
            json!(true)
        );
        st.warm_ctrl = Some(WarmCtrl::new(req_rx, resp_tx));

        // 1. Empty read slice must NOT pop a seed or snapshot.
        let (n0, refill0) = warm_read(&mut st, DEFAULT_FUEL_LIMIT, &mut []).unwrap();
        assert_eq!(n0, 0);
        assert!(!refill0);

        req_tx.send(warm::WarmSeedReq { seed: 10, steps: 5, faults: BTreeMap::new() }).unwrap();
        req_tx.send(warm::WarmSeedReq { seed: 20, steps: 6, faults: BTreeMap::new() }).unwrap();

        let mut buf = [0u8; 256];
        let (n, refill) = warm_read(&mut st, DEFAULT_FUEL_LIMIT, &mut buf).unwrap();
        assert!(n > 0 && refill);
        assert!(st.envs.contains(&"SPOCK_SEED=10".to_owned()));
        assert!(st.envs.contains(&"HOME=/".to_owned()));
        assert!(st.envs.contains(&"TMPDIR=/tmp".to_owned()));
        assert_eq!(st.wall_offset_ns, 123_000_000);

        // 2. Reading again while `in_seed == true` must return an error (not deadlock).
        assert!(warm_read(&mut st, DEFAULT_FUEL_LIMIT, &mut buf).is_err());

        // 3. Mutate wall_offset_ns, ctl, and close + create temp table + open txn + UDF on sqlite_dev.
        st.wall_offset_ns = 999_000_000;
        ctl_write(&mut st, b"{\"op\":\"trace.enable\",\"channels\":[\"*\"]}\n");
        let _ = sqlite_rpc(&mut st.sqlite_dev, json!({"op": "exec", "db": db, "sql": "BEGIN"}));
        let _ = sqlite_rpc(
            &mut st.sqlite_dev,
            json!({"op": "exec", "db": db, "sql": "CREATE TEMP TABLE tmp_leak(x INT)"}),
        );
        let _ = sqlite_rpc(&mut st.sqlite_dev, json!({"op": "close", "db": db}));
        let _ = sqlite_rpc(&mut st.sqlite_dev, json!({"op": "open"}));

        // 4. Finish seed with multiple newlines in one `warm_write` call.
        warm_write(&mut st, DEFAULT_FUEL_LIMIT - 10, b"done\nextra\n");
        let out1 = resp_rx.recv().unwrap();
        assert_eq!(out1.exit_code, 0);

        // 5. Next seed resets wall_offset_ns, ctl, envs, AND recreates sqlite_dev from `boot_snapshots`!
        let (n2, _) = warm_read(&mut st, DEFAULT_FUEL_LIMIT, &mut buf).unwrap();
        assert!(n2 > 0);
        assert_eq!(st.wall_offset_ns, 123_000_000);
        assert!(st.ctl.trace_channels.is_empty());
        assert!(st.envs.contains(&"SPOCK_SEED=20".to_owned()));
        // Original boot db `db` is back open, not in transaction, TEMP table gone, next_id reset!
        let in_tx = sqlite_rpc(&mut st.sqlite_dev, json!({"op": "in_transaction", "db": db}));
        assert_eq!(in_tx["ok"], json!(true));
        assert_eq!(in_tx["in_transaction"], json!(false));
        let tmp_gone = sqlite_rpc(
            &mut st.sqlite_dev,
            json!({"op": "exec", "db": db, "sql": "SELECT * FROM tmp_leak"}),
        );
        assert_eq!(tmp_gone["ok"], json!(false));
        let next_db = sqlite_rpc(&mut st.sqlite_dev, json!({"op": "open"}))["db"].as_u64().unwrap();
        assert_eq!(next_db, db + 1);

        drop(req_tx);

        // 6. WarmRunner::drop must not hang even if the warm guest loops forever in Wasm!
        let config = build_p1_config();
        let engine = Engine::new(&config).unwrap();
        let mut linker: Linker<SandboxState> = Linker::new(&engine);
        register_deterministic_wasi(&mut linker).unwrap();
        register_spock_dst_extensions(&mut linker).unwrap();

        let mut inf_wasm = vec![0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00];
        push_wasm_section(&mut inf_wasm, 1, &[1, 0x60, 0, 0]);
        push_wasm_section(&mut inf_wasm, 3, &[1, 0]);
        let mut exp = vec![1];
        exp.push(b"_start".len() as u8);
        exp.extend_from_slice(b"_start");
        exp.extend_from_slice(&[0x00, 0x00]);
        push_wasm_section(&mut inf_wasm, 7, &exp);
        // loop { br 0 }
        push_wasm_section(&mut inf_wasm, 10, &[1, 7, 0x00, 0x03, 0x40, 0x0c, 0x00, 0x0b, 0x0b]);
        let module = Module::new(&engine, &inf_wasm).unwrap();

        let t0 = Instant::now();
        {
            let _runner = WarmRunner::spawn(engine, linker, module, vec![], VirtualFs::new())
                .expect("spawn warm");
            std::thread::sleep(std::time::Duration::from_millis(20));
        }
        assert!(
            t0.elapsed() < std::time::Duration::from_secs(2),
            "WarmRunner::drop hung on spinning guest"
        );
    }

    #[test]
    fn r3_dst_10_sqlite_random_and_now_are_deterministic() {
        let mut dev_a = SqliteDev::new_seeded(12345);
        let mut dev_b = SqliteDev::new_seeded(12345);
        dev_a.set_wall_ns(VIRTUAL_EPOCH_NS + 5_000_000_000);
        dev_b.set_wall_ns(VIRTUAL_EPOCH_NS + 5_000_000_000);

        let dba = sqlite_rpc(&mut dev_a, json!({"op": "open"}))["db"].as_u64().unwrap();
        let dbb = sqlite_rpc(&mut dev_b, json!({"op": "open"}))["db"].as_u64().unwrap();

        let sql = "SELECT random(), randomblob(8), datetime('now'), unixepoch('now'), date('now', '+1 day'), strftime('%Y-%m-%d %H:%M:%S', 'now')";
        let ra = sqlite_rpc(&mut dev_a, json!({"op": "exec", "db": dba, "sql": sql}));
        let rb = sqlite_rpc(&mut dev_b, json!({"op": "exec", "db": dbb, "sql": sql}));
        assert_eq!(ra["ok"], json!(true));
        assert_eq!(ra["rows"], rb["rows"], "SQLite random/datetime must be bit-for-bit identical");
        assert_eq!(ra["rows"][0][2], json!("2025-01-01 00:00:05"));
        assert_eq!(ra["rows"][0][3], json!(1_735_689_605));
        assert_eq!(ra["rows"][0][4], json!("2025-01-02"));
        assert_eq!(ra["rows"][0][5], json!("2025-01-01 00:00:05"));
    }

    #[test]
    fn r3_dst_12_poll_oneoff_clock_validation_wall_offset_and_checked_ptrs() {
        let config = build_p1_config();
        let engine = Engine::new(&config).unwrap();
        let mut linker: Linker<SandboxState> = Linker::new(&engine);
        register_deterministic_wasi(&mut linker).unwrap();
        register_spock_dst_extensions(&mut linker).unwrap();

        // Build a Wasm module exporting `memory` and `test_poll(clock_id, timeout_lo, timeout_hi, flags) -> i32`.
        let mut wasm = vec![0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00];
        push_wasm_section(
            &mut wasm,
            1,
            &[
                2, 0x60, 4, 0x7f, 0x7f, 0x7f, 0x7f, 1,
                0x7f, // poll_oneoff(i32,i32,i32,i32)->i32
                0x60, 3, 0x7f, 0x7e, 0x7f, 1,
                0x7f, // test_poll(clock_id: i32, timeout: i64, flags: i32) -> i32
            ],
        );
        let mut imp = vec![1];
        imp.push(b"wasi_snapshot_preview1".len() as u8);
        imp.extend_from_slice(b"wasi_snapshot_preview1");
        imp.push(b"poll_oneoff".len() as u8);
        imp.extend_from_slice(b"poll_oneoff");
        imp.extend_from_slice(&[0x00, 0x00]);
        push_wasm_section(&mut wasm, 2, &imp);
        push_wasm_section(&mut wasm, 3, &[1, 1]);
        push_wasm_section(&mut wasm, 5, &[1, 0x00, 1]);
        let mut exp = vec![2];
        exp.push(b"memory".len() as u8);
        exp.extend_from_slice(b"memory");
        exp.extend_from_slice(&[0x02, 0x00]);
        exp.push(b"test_poll".len() as u8);
        exp.extend_from_slice(b"test_poll");
        exp.extend_from_slice(&[0x00, 0x01]);
        push_wasm_section(&mut wasm, 7, &exp);
        // Write subscription at offset 0:
        // [0..8] userdata = 7
        // [8] tag = 0 (CLOCK)
        // [16..20] clock_id = local 0
        // [24..32] timeout = local 1
        // [40..42] flags = local 2
        // call poll_oneoff(0, 64, 1, 128)
        let body: Vec<u8> = vec![
            0x00, 0x41, 0, 0x42, 7, 0x37, 0x03, 0x00, // i64.store 0 = 7
            0x41, 8, 0x41, 0, 0x3a, 0x00, 0x00, // i32.store8 8 = 0
            0x41, 16, 0x20, 0, 0x36, 0x02, 0x00, // i32.store 16 = clock_id
            0x41, 24, 0x20, 1, 0x37, 0x03, 0x00, // i64.store 24 = timeout
            0x41, 40, 0x20, 2, 0x3b, 0x01, 0x00, // i32.store16 40 = flags
            0x41, 0, 0x41, 0xc0, 0x00, 0x41, 1, 0x41, 0x80, 0x01, 0x10,
            0x00, // call poll_oneoff(0, 64, 1, 128)
            0x0b,
        ];
        let mut code = vec![1, body.len() as u8];
        code.extend_from_slice(&body);
        push_wasm_section(&mut wasm, 10, &code);

        let module = Module::new(&engine, &wasm).unwrap();
        let mut state = SandboxState::new(0, 0, &BTreeMap::new(), &[], VirtualFs::new());
        state.wall_offset_ns = -5_000_000_000; // -5 seconds wall offset
        let mut store = Store::new(&engine, state);
        configure_p1_store(&mut store).unwrap();
        let inst = linker.instantiate(&mut store, &module).unwrap();
        let test_poll =
            inst.get_typed_func::<(i32, i64, i32), i32>(&mut store, "test_poll").unwrap();

        // Invalid clock_id (99) must return EINVAL.
        let rc_bad = test_poll.call(&mut store, (99, 1000, 0)).unwrap();
        assert_eq!(rc_bad, EINVAL);

        // CLOCK_REALTIME | ABSTIME with wall_offset_ns = -5s:
        // cur_wall = VIRTUAL_EPOCH_NS + 1s - 5s = VIRTUAL_EPOCH_NS - 4s.
        // Sleep until VIRTUAL_EPOCH_NS - 2s -> must warp exactly 2 seconds!
        let target_wall = (VIRTUAL_EPOCH_NS - 2_000_000_000) as i64;
        let rc_ok = test_poll
            .call(&mut store, (CLOCK_REALTIME, target_wall, i32::from(SUBCLOCKFLAGS_ABSTIME)))
            .unwrap();
        assert_eq!(rc_ok, ESUCCESS);
        assert_eq!(store.data().warped_ns, 2_000_000_000);

        // Checked pointer math rejects u32::MAX overflow without panicking.
        let mut small = [0u8; 64];
        assert!(write_filestat(&mut small, u32::MAX - 2, 0, 0, 0).is_err());
    }

    #[test]
    fn r3_dst_13_vfs_fd_cap_skip_dev_range_separate_is_dir_rename_and_pwrite_chaos() {
        use vfs::*;

        // 1. FD cap (MAX_OPEN_FDS) and skipping reserved device range >= 1_000_000.
        let mut fs = VirtualFs::new();
        let _ = fs.path_open(ROOT_FD, "f.txt", OFLAGS_CREAT, 0, 1).unwrap();
        fs.next_fd = RESERVED_DEV_FD_START - 1;
        let fd_a = fs.path_open(ROOT_FD, "f.txt", 0, 0, 2).unwrap();
        let fd_b = fs.path_open(ROOT_FD, "f.txt", 0, 0, 3).unwrap();
        assert_eq!(fd_a, RESERVED_DEV_FD_START - 1);
        assert!(fd_b < RESERVED_DEV_FD_START, "FD collided with device range: {fd_b}");

        let mut fs_cap = VirtualFs::new();
        let _ = fs_cap.path_open(ROOT_FD, "x", OFLAGS_CREAT, 0, 1).unwrap();
        while fs_cap.fds.len() < MAX_OPEN_FDS {
            let _ = fs_cap.path_open(ROOT_FD, "x", 0, 0, 1).unwrap();
        }
        assert_eq!(fs_cap.path_open(ROOT_FD, "x", 0, 0, 1), Err(EMFILE));

        // 2. Separate dirty_is_dir and durable_is_dir across power_loss.
        let mut fs2 = VirtualFs::new();
        let f = fs2.path_open(ROOT_FD, "item", OFLAGS_CREAT, 0, 10).unwrap();
        assert_eq!(fs2.fd_write(f, b"durable", 11), Ok(7));
        assert_eq!(fs2.fd_sync(f), ESUCCESS);
        assert_eq!(fs2.unlink_file(ROOT_FD, "item"), ESUCCESS);
        assert_eq!(fs2.create_dir(ROOT_FD, "item", 12), ESUCCESS);
        assert_eq!(fs2.stat_path(ROOT_FD, "item").unwrap().0, FILETYPE_DIRECTORY);
        // Power loss reverts `/item` back to the durable REGULAR FILE!
        fs2.power_loss();
        let (ft, sz, _) = fs2.stat_path(ROOT_FD, "item").unwrap();
        assert_eq!(ft, FILETYPE_REGULAR_FILE);
        assert_eq!(sz, 7);

        // 3. Rename validation: forbid `/`, validate dst parent, relocate subtree on dir rename.
        let mut fs3 = VirtualFs::new();
        assert_eq!(fs3.create_dir(ROOT_FD, "src", 1), ESUCCESS);
        let sf = fs3.path_open(ROOT_FD, "src/a.txt", OFLAGS_CREAT, 0, 2).unwrap();
        assert_eq!(fs3.fd_write(sf, b"abc", 3), Ok(3));
        assert_eq!(fs3.rename(ROOT_FD, "/", ROOT_FD, "/x"), EINVAL);
        assert_eq!(fs3.rename(ROOT_FD, "src", ROOT_FD, "/"), EINVAL);
        assert_eq!(fs3.rename(ROOT_FD, "src", ROOT_FD, "missing_parent/dst"), ENOENT);
        assert_eq!(fs3.rename(ROOT_FD, "src", ROOT_FD, "src/child"), EINVAL);
        assert_eq!(fs3.rename(ROOT_FD, "src", ROOT_FD, "dst"), ESUCCESS);
        assert!(fs3.stat_path(ROOT_FD, "src/a.txt").is_err());
        assert_eq!(fs3.stat_path(ROOT_FD, "dst/a.txt").unwrap().1, 3);

        // 4. `fd_pwrite` enforces `chaos_write_err_pct = 100`.
        let config = build_p1_config();
        let engine = Engine::new(&config).unwrap();
        let mut linker: Linker<SandboxState> = Linker::new(&engine);
        register_deterministic_wasi(&mut linker).unwrap();
        register_spock_dst_extensions(&mut linker).unwrap();

        let mut wasm = vec![0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00];
        push_wasm_section(
            &mut wasm,
            1,
            &[
                2, 0x60, 5, 0x7f, 0x7f, 0x7f, 0x7e, 0x7f, 1, 0x7f, // fd_pwrite
                0x60, 1, 0x7f, 1, 0x7f, // do_pwrite(fd) -> errno
            ],
        );
        let mut imp = vec![1];
        imp.push(b"wasi_snapshot_preview1".len() as u8);
        imp.extend_from_slice(b"wasi_snapshot_preview1");
        imp.push(b"fd_pwrite".len() as u8);
        imp.extend_from_slice(b"fd_pwrite");
        imp.extend_from_slice(&[0x00, 0x00]);
        push_wasm_section(&mut wasm, 2, &imp);
        push_wasm_section(&mut wasm, 3, &[1, 1]);
        push_wasm_section(&mut wasm, 5, &[1, 0x00, 1]);
        let mut exp = vec![2];
        exp.push(b"memory".len() as u8);
        exp.extend_from_slice(b"memory");
        exp.extend_from_slice(&[0x02, 0x00]);
        exp.push(b"do_pwrite".len() as u8);
        exp.extend_from_slice(b"do_pwrite");
        exp.extend_from_slice(&[0x00, 0x01]);
        push_wasm_section(&mut wasm, 7, &exp);
        let body: Vec<u8> = vec![
            0x00, 0x41, 0, 0x41, 16, 0x36, 0x02, 0x00, 0x41, 4, 0x41, 1, 0x36, 0x02, 0x00, 0x20, 0,
            0x41, 0, 0x41, 1, 0x42, 0, 0x41, 8, 0x10, 0x00, 0x0b,
        ];
        let mut code = vec![1, body.len() as u8];
        code.extend_from_slice(&body);
        push_wasm_section(&mut wasm, 10, &code);

        let module = Module::new(&engine, &wasm).unwrap();
        let mut vfs_c = VirtualFs::new();
        let pfd = vfs_c.path_open(ROOT_FD, "p.bin", OFLAGS_CREAT, 0, 1).unwrap();
        vfs_c.chaos_write_err_pct = 100;
        let state = SandboxState::new(1, 1, &BTreeMap::new(), &[], vfs_c);
        let mut store = Store::new(&engine, state);
        configure_p1_store(&mut store).unwrap();
        let inst = linker.instantiate(&mut store, &module).unwrap();
        let do_pwrite = inst.get_typed_func::<i32, i32>(&mut store, "do_pwrite").unwrap();
        assert_eq!(do_pwrite.call(&mut store, pfd).unwrap(), EIO);
    }

    #[test]
    fn r3_dst_14_unsupported_snapshot_mode_lazy_vfs_and_sqlite_multiline_write() {
        // 1. Multi-line `SqliteDev::write` processes every request and appends all responses.
        let mut dev = SqliteDev::new_seeded(1);
        dev.write(b"{\"op\":\"version\"}\n{\"op\":\"open\"}\n");
        let mut out = vec![0u8; 4096];
        let n = dev.read(&mut out);
        let text = std::str::from_utf8(&out[..n]).unwrap();
        let lines: Vec<&str> = text.lines().collect();
        assert_eq!(lines.len(), 2, "expected 2 replies from multi-line write: {text:?}");
        let r0: Value = serde_json::from_str(lines[0]).unwrap();
        let r1: Value = serde_json::from_str(lines[1]).unwrap();
        assert_eq!(r0["ok"], json!(true));
        assert_eq!(r1["db"], json!(1));

        // 2. Lazy VFS preload via `HostFlags::ensure_vfs_loaded`.
        let tmp = TestTempDir::new("lazy-vfs");
        fs::write(tmp.path().join("lazy.txt"), b"loaded").unwrap();
        let raw = vec![format!("--vfs-dir={}", tmp.path().display())];
        let mut flags = parse_host_flags(&raw, true).unwrap();
        assert!(!flags.vfs_loaded);
        assert!(flags.vfs.stat_path(ROOT_FD, "/lazy.txt").is_err());
        flags.ensure_vfs_loaded().unwrap();
        assert!(flags.vfs_loaded);
        assert_eq!(flags.vfs.stat_path(ROOT_FD, "/lazy.txt").unwrap().1, 6);

        // 3. Unsupported runner mode with `SPOCK_WASI_SNAPSHOT` returns an explicit error.
        let config = build_p1_config();
        let engine = Engine::new(&config).unwrap();
        let mut linker: Linker<SandboxState> = Linker::new(&engine);
        register_deterministic_wasi(&mut linker).unwrap();
        register_spock_dst_extensions(&mut linker).unwrap();

        let mut wasm = vec![0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00];
        push_wasm_section(&mut wasm, 1, &[1, 0x60, 2, 0x7e, 0x7e, 0]);
        push_wasm_section(&mut wasm, 3, &[1, 0]);
        push_wasm_section(&mut wasm, 5, &[1, 0x00, 1]);
        let mut exp = vec![2];
        exp.push(b"memory".len() as u8);
        exp.extend_from_slice(b"memory");
        exp.extend_from_slice(&[0x02, 0x00]);
        exp.push(b"spock_run".len() as u8);
        exp.extend_from_slice(b"spock_run");
        exp.extend_from_slice(&[0x00, 0x00]);
        push_wasm_section(&mut wasm, 7, &exp);
        push_wasm_section(&mut wasm, 10, &[1, 2, 0x00, 0x0b]);

        let module = Module::new(&engine, &wasm).unwrap();
        let snap_runner = SnapshotRunner::try_new_with_bytes(
            &engine,
            &linker,
            &module,
            Some(&wasm),
            &[],
            &VirtualFs::new(),
        )
        .unwrap()
        .unwrap();
        let mut runner = CachedRunner::Snapshot(Box::new(snap_runner));
        let dummy_snap = LoadedSnapshot {
            meta: WasiSnapshotMeta {
                version: 1,
                seed: 0,
                steps: 0,
                virtual_ns: 1_000_000_000,
                rng_state: 0,
                memory_pages: 1,
                memory_bytes: 65_536,
                prefix_ndjson: String::new(),
                wasm_sha256: None,
            },
            memory: vec![0u8; 65_536],
        };
        let err = runner
            .run_seed_with_loaded_snapshot(
                &engine,
                &linker,
                0,
                1,
                &BTreeMap::new(),
                &[],
                &VirtualFs::new(),
                &dummy_snap,
            )
            .err()
            .expect("SnapshotRunner with SPOCK_WASI_SNAPSHOT must return an error");
        assert!(err.to_string().contains("SPOCK_WASI_SNAPSHOT"));
    }

    // -----------------------------------------------------------------------
    // Round-4 Regression Tests (R4-B-01 .. R4-B-05, R4-B-09)
    // -----------------------------------------------------------------------

    #[test]
    fn r4_b_09_disable_host_flags_blocks_flags_env_and_dash_paths() {
        assert!(parse_disable_host_flags(Some("1")));
        assert!(parse_disable_host_flags(Some("true")));
        assert!(parse_disable_host_flags(Some(" TRUE ")));
        assert!(!parse_disable_host_flags(None));
        assert!(!parse_disable_host_flags(Some("")));
        assert!(!parse_disable_host_flags(Some("0")));
        assert!(!parse_disable_host_flags(Some("false")));

        let tmp = TestTempDir::new("r4-b-09");
        fs::write(tmp.path().join("secret.txt"), b"host").unwrap();
        let tmp_str = tmp.path().display().to_string();

        // When disabled, SPOCK_VFS_DIR is ignored and no host files are mounted.
        let flags = parse_host_flags_with_policy(
            &["guest1".to_owned(), "--".to_owned(), "--vfs-dir=/etc".to_owned()],
            false,
            true,
            Some(&tmp_str),
        )
        .expect("guest args and ignored SPOCK_VFS_DIR should succeed");
        assert!(flags.preopen_dirs.is_empty());
        assert!(flags.vfs.stat_path(ROOT_FD, "/secret.txt").is_err());
        assert_eq!(flags.guest_args, vec!["guest1", "--vfs-dir=/etc"]);

        // Every disallowed host flag before `--` is rejected.
        for bad_argv in [
            vec![format!("--vfs-dir={tmp_str}")],
            vec!["--vfs-dir".to_owned(), tmp_str.clone()],
            vec!["--vfs-dir".to_owned()],
            vec![format!("--vfs-mount={tmp_str}:/mnt")],
            vec!["--vfs-mount".to_owned()],
            vec!["--precompile".to_owned()],
            vec!["--snapshot-save".to_owned()],
            vec!["--bench".to_owned()],
        ] {
            assert!(
                parse_host_flags_with_policy(&bad_argv, true, true, None).is_err(),
                "expected {bad_argv:?} to be rejected when host flags disabled"
            );
        }

        // `wasm_path` / worker `entry` starting with `-` is rejected when disabled.
        for bad_path in [
            "--precompile",
            "--snapshot-save",
            "--bench",
            "--vfs-dir=/etc",
            "--vfs-mount=/tmp:/mnt",
            "--help",
            "-h",
            "-malicious.wasm",
            "-",
        ] {
            assert!(
                validate_wasm_path_arg(bad_path, true).is_err(),
                "expected {bad_path:?} to be rejected"
            );
        }
        assert!(validate_wasm_path_arg("app.wasm", true).is_ok());
        assert!(validate_wasm_path_arg("./dir/app.wasm", true).is_ok());
        assert!(validate_wasm_path_arg("/abs/app.wasm", true).is_ok());

        // When NOT disabled, SPOCK_VFS_DIR and `-`-prefixed paths behave normally.
        assert!(validate_wasm_path_arg("-weird.wasm", false).is_ok());
        let enabled = parse_host_flags_with_policy(&[], false, false, Some(&tmp_str)).unwrap();
        assert_eq!(enabled.vfs.stat_path(ROOT_FD, "/secret.txt").unwrap().1, 4);
    }

    #[test]
    fn r4_b_01_sqlite_current_time_timediff_and_localtime_rejection() {
        let mut dev_a = SqliteDev::new_seeded(99);
        let mut dev_b = SqliteDev::new_seeded(99);
        let t0 = VIRTUAL_EPOCH_NS + 5_500_000_000; // 2025-01-01 00:00:05.500
        dev_a.set_wall_ns(t0);
        dev_b.set_wall_ns(t0);

        let dba = sqlite_rpc(&mut dev_a, json!({"op": "open"}))["db"].as_u64().unwrap();
        let dbb = sqlite_rpc(&mut dev_b, json!({"op": "open"}))["db"].as_u64().unwrap();

        let sql = "SELECT CURRENT_TIMESTAMP, CURRENT_DATE, CURRENT_TIME";
        let ra = sqlite_rpc(&mut dev_a, json!({"op": "exec", "db": dba, "sql": sql}));
        let rb = sqlite_rpc(&mut dev_b, json!({"op": "exec", "db": dbb, "sql": sql}));
        assert_eq!(ra["ok"], json!(true), "current_* query failed: {ra}");
        assert_eq!(ra["rows"], rb["rows"]);
        assert_eq!(ra["rows"][0], json!(["2025-01-01 00:00:05", "2025-01-01", "00:00:05"]));

        // Works inside table DEFAULT CURRENT_TIMESTAMP under trusted_schema = OFF.
        assert_eq!(
            sqlite_rpc(
                &mut dev_a,
                json!({
                    "op": "exec_batch",
                    "db": dba,
                    "sql": "CREATE TABLE ev(id INT, ts TEXT DEFAULT CURRENT_TIMESTAMP); INSERT INTO ev(id) VALUES (1);"
                })
            )["ok"],
            json!(true)
        );
        let def_res =
            sqlite_rpc(&mut dev_a, json!({"op": "exec", "db": dba, "sql": "SELECT ts FROM ev"}));
        assert_eq!(def_res["rows"][0][0], json!("2025-01-01 00:00:05"));

        // Advance virtual clock by 60 seconds and verify `timediff` replaces `'now'` in both args 0 and 1.
        dev_a.set_wall_ns(t0 + 60_000_000_000); // 2025-01-01 00:01:05.500
        let td = sqlite_rpc(
            &mut dev_a,
            json!({
                "op": "exec",
                "db": dba,
                "sql": "SELECT CURRENT_TIMESTAMP, timediff('now', '2025-01-01 00:00:05.500'), timediff('2025-01-01 00:02:05.500', 'now'), timediff('now', 'now')"
            }),
        );
        assert_eq!(td["ok"], json!(true), "timediff failed: {td}");
        assert_eq!(
            td["rows"][0],
            json!([
                "2025-01-01 00:01:05",
                "+0000-00-00 00:01:00.000",
                "+0000-00-00 00:01:00.000",
                "+0000-00-00 00:00:00.000"
            ])
        );

        // `localtime` modifier must be rejected across all datetime functions.
        for bad_sql in [
            "SELECT datetime('now', 'localtime')",
            "SELECT date('2025-01-01', 'LOCALTIME')",
            "SELECT time('12:00:00', ' localtime ')",
            "SELECT strftime('%H:%M', 'now', 'localtime')",
            "SELECT unixepoch('2025-01-01 00:00:00', 'localtime')",
            "SELECT julianday('now', '+1 hour', 'localtime')",
        ] {
            let res = sqlite_rpc(&mut dev_a, json!({"op": "exec", "db": dba, "sql": bad_sql}));
            assert_eq!(res["ok"], json!(false), "{bad_sql} must reject localtime: {res}");
        }
    }

    #[test]
    fn r4_b_02_sqlite_udf_cap_shared_helper_and_shared_progress() {
        let mut dev = SqliteDev::new_seeded(42);
        dev.set_wall_ns(VIRTUAL_EPOCH_NS + 10_000_000_000);
        let db1 = sqlite_rpc(&mut dev, json!({"op": "open"}))["db"].as_u64().unwrap();
        let db2 = sqlite_rpc(&mut dev, json!({"op": "open"}))["db"].as_u64().unwrap();

        // Register 3 UDFs on db1 and verify they all reuse the single shared helper Connection.
        assert_eq!(
            sqlite_rpc(
                &mut dev,
                json!({
                    "op": "create_sql_function",
                    "db": db1,
                    "name": "burn",
                    "argc": 1,
                    "sql": "WITH RECURSIVE c(x) AS (SELECT 1 UNION ALL SELECT x+1 FROM c WHERE x < ?1) SELECT SUM(x) FROM c"
                })
            )["ok"],
            json!(true)
        );
        assert_eq!(
            sqlite_rpc(
                &mut dev,
                json!({
                    "op": "create_sql_function",
                    "db": db1,
                    "name": "double_it",
                    "argc": 1,
                    "sql": "SELECT ?1 * 2"
                })
            )["ok"],
            json!(true)
        );
        assert_eq!(
            sqlite_rpc(
                &mut dev,
                json!({
                    "op": "create_sql_function",
                    "db": db1,
                    "name": "udf_now",
                    "argc": 0,
                    "sql": "SELECT datetime('now')"
                })
            )["ok"],
            json!(true)
        );

        let r1 = sqlite_rpc(&mut dev, json!({"op": "exec", "db": db1, "sql": "SELECT burn(10)"}));
        assert_eq!(r1["rows"][0][0], json!(55));
        let helper_ptr_1 = dev.udf_helper_ptr(db1 as u32).expect("helper initialized");

        let r2 = sqlite_rpc(
            &mut dev,
            json!({"op": "exec", "db": db1, "sql": "SELECT double_it(21), udf_now()"}),
        );
        assert_eq!(r2["ok"], json!(true), "udf call failed: {r2}");
        assert_eq!(r2["rows"][0][0], json!(42));
        assert_eq!(r2["rows"][0][1], json!("2025-01-01 00:00:10"));
        let helper_ptr_2 = dev.udf_helper_ptr(db1 as u32).expect("helper still initialized");
        assert_eq!(
            helper_ptr_1, helper_ptr_2,
            "all UDFs on a ManagedConn must share a single helper Connection"
        );

        // Single call `burn(5000)` succeeds under MAX_SQLITE_VM_STEPS,
        // but calling it 200 times in one parent query must accumulate into the SHARED
        // ProgressState (never resetting inside UDF callbacks) and abort!
        let single =
            sqlite_rpc(&mut dev, json!({"op": "exec", "db": db1, "sql": "SELECT burn(5000)"}));
        assert_eq!(single["ok"], json!(true), "single burn(5000) should succeed: {single}");

        let nested_dos = sqlite_rpc(
            &mut dev,
            json!({
                "op": "exec",
                "db": db1,
                "sql": "WITH RECURSIVE o(i) AS (SELECT 1 UNION ALL SELECT i+1 FROM o WHERE i < 200) SELECT SUM(burn(5000 + i)) FROM o"
            }),
        );
        assert_eq!(
            nested_dos["ok"],
            json!(false),
            "nested UDF loop must hit shared ProgressState limit and abort"
        );

        // Top-level exec resets ProgressState so subsequent normal queries still work.
        let after =
            sqlite_rpc(&mut dev, json!({"op": "exec", "db": db1, "sql": "SELECT burn(10)"}));
        assert_eq!(after["ok"], json!(true));
        assert_eq!(after["rows"][0][0], json!(55));

        // Total UDF cap (MAX_SQLITE_UDFS = 64) enforced across the entire SqliteDev.
        for i in 3..sqlite_dev::MAX_SQLITE_UDFS {
            let target_db = if i % 2 == 0 { db1 } else { db2 };
            let res = sqlite_rpc(
                &mut dev,
                json!({
                    "op": "create_sql_function",
                    "db": target_db,
                    "name": format!("f_{i}"),
                    "argc": 1,
                    "sql": "SELECT ?1"
                }),
            );
            assert_eq!(res["ok"], json!(true), "udf {i} should succeed: {res}");
        }
        let over_cap = sqlite_rpc(
            &mut dev,
            json!({
                "op": "create_sql_function",
                "db": db2,
                "name": "one_too_many",
                "argc": 1,
                "sql": "SELECT ?1"
            }),
        );
        assert_eq!(over_cap["ok"], json!(false), "UDF beyond MAX_SQLITE_UDFS must be rejected");
    }

    #[test]
    fn r4_b_03_vfs_durable_key_accounting_node_cap_and_path_limit() {
        use vfs::*;

        let mut fs = VirtualFs::new();
        assert_eq!(fs.total_bytes(), 1); // "/" key length = 1

        let fd = fs.path_open(ROOT_FD, "a.bin", OFLAGS_CREAT, 0, 1).unwrap();
        assert_eq!(fs.fd_write(fd, &[7u8; 100], 2), Ok(100));
        // "/" (1) + "/a.bin" (6) + dirty_data (100) = 107.
        assert_eq!(fs.total_bytes(), 107);

        // After fsync, dirty_data and durable_data share the same Arc: must NOT double-count.
        assert_eq!(fs.fd_sync(fd), ESUCCESS);
        assert_eq!(fs.total_bytes(), 107);

        // CoW split quota check: overwriting a synced 100-byte file duplicates the buffer (+100 -> 207).
        fs.max_bytes = Some(150);
        assert_eq!(fs.fd_pwrite(fd, 0, b"x", 3), Err(ENOSPC));
        fs.max_bytes = Some(DEFAULT_MAX_BYTES);

        // Overwriting now splits dirty_data from durable_data: both 100-byte buffers are counted (207).
        assert_eq!(fs.fd_pwrite(fd, 0, b"x", 4), Ok(1));
        assert_eq!(fs.total_bytes(), 207);

        // Unlinking clears dirty_data, but durable_data (100 bytes) + keys (7) remain counted (107).
        assert_eq!(fs.unlink_file(ROOT_FD, "a.bin"), ESUCCESS);
        assert_eq!(fs.total_bytes(), 107);

        // MAX_PATH_BYTES enforced in `read_str` and all VFS path ops.
        let overlong = "a".repeat(MAX_PATH_BYTES + 1);
        let mem = vec![b'a'; MAX_PATH_BYTES + 16];
        assert_eq!(read_str(&mem, 0, (MAX_PATH_BYTES + 1) as u32).unwrap(), Err(ENAMETOOLONG));
        assert_eq!(fs.resolve_path(ROOT_FD, &overlong), Err(ENAMETOOLONG));
        assert_eq!(fs.path_open(ROOT_FD, &overlong, OFLAGS_CREAT, 0, 5), Err(ENAMETOOLONG));
        assert_eq!(fs.create_dir(ROOT_FD, &overlong, 5), ENAMETOOLONG);
        assert_eq!(fs.unlink_file(ROOT_FD, &overlong), ENAMETOOLONG);
        assert_eq!(fs.remove_dir(ROOT_FD, &overlong), ENAMETOOLONG);
        assert_eq!(fs.rename(ROOT_FD, "a.bin", ROOT_FD, &overlong), ENAMETOOLONG);

        // MAX_VFS_NODES enforced on path_open, create_dir, and rename.
        let mut cap_fs = VirtualFs::new();
        let existing_fd = cap_fs.path_open(ROOT_FD, "src", OFLAGS_CREAT, 0, 1).unwrap();
        let _ = cap_fs.fd_close(existing_fd);
        let template = cap_fs.nodes.get("/src").unwrap().clone();
        for i in 0..(MAX_VFS_NODES - cap_fs.nodes.len()) {
            cap_fs.nodes.insert(format!("/n{i}"), template.clone());
        }
        assert_eq!(cap_fs.nodes.len(), MAX_VFS_NODES);
        assert_eq!(cap_fs.path_open(ROOT_FD, "overflow", OFLAGS_CREAT, 0, 2), Err(ENOSPC));
        assert_eq!(cap_fs.create_dir(ROOT_FD, "overflow_dir", 2), ENOSPC);
        assert_eq!(cap_fs.rename(ROOT_FD, "src", ROOT_FD, "overflow_dst"), ENOSPC);
    }

    #[test]
    fn r4_b_04_snapshot_rejects_in_place_reuse_for_passive_or_malformed_data_section() {
        let config = build_p1_config();
        let engine = Engine::new(&config).unwrap();
        let mut linker: Linker<SandboxState> = Linker::new(&engine);
        register_deterministic_wasi(&mut linker).unwrap();
        register_spock_dst_extensions(&mut linker).unwrap();

        let make_base = || {
            let mut w = vec![0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00];
            push_wasm_section(&mut w, 1, &[1, 0x60, 2, 0x7e, 0x7e, 0]);
            push_wasm_section(&mut w, 3, &[1, 0]);
            push_wasm_section(&mut w, 5, &[1, 0x00, 1]);
            let mut exp = vec![2];
            exp.push(b"memory".len() as u8);
            exp.extend_from_slice(b"memory");
            exp.extend_from_slice(&[0x02, 0x00]);
            exp.push(b"spock_run".len() as u8);
            exp.extend_from_slice(b"spock_run");
            exp.extend_from_slice(&[0x00, 0x00]);
            push_wasm_section(&mut w, 7, &exp);
            w
        };

        // 1. Active data segment (flags == 0x00): safe to reuse in-place.
        let mut active_wasm = make_base();
        push_wasm_section(&mut active_wasm, 10, &[1, 2, 0x00, 0x0b]);
        // Section 11: 1 active segment at i32.const 0, 2 bytes "ok".
        push_wasm_section(&mut active_wasm, 11, &[1, 0x00, 0x41, 0x00, 0x0b, 2, b'o', b'k']);
        let active_mod = Module::new(&engine, &active_wasm).unwrap();
        assert!(snapshot::module_can_reuse_in_place(&active_mod, Some(&active_wasm)));

        // 2. Passive data segment (flags == 0x01) with `memory.init` + `data.drop`:
        //    must return `false` and cleanly re-instantiate so seed 1 does NOT trap!
        let mut passive_wasm = make_base();
        // Section 12 (DataCount = 1) must precede Section 10 (Code) for bulk-memory validation.
        push_wasm_section(&mut passive_wasm, 12, &[1]);
        // Body: memory.init seg=0 mem=0 (dest=0, src=0, len=2); data.drop seg=0; end
        let body = [
            0x00, // 0 locals
            0x41, 0x00, // i32.const 0 (dest)
            0x41, 0x00, // i32.const 0 (src)
            0x41, 0x02, // i32.const 2 (len)
            0xfc, 0x08, 0x00, 0x00, // memory.init 0 0
            0xfc, 0x09, 0x00, // data.drop 0
            0x0b, // end
        ];
        let mut code = vec![1, body.len() as u8];
        code.extend_from_slice(&body);
        push_wasm_section(&mut passive_wasm, 10, &code);
        // Section 11: 1 passive segment (flags = 0x01), 2 bytes "hi".
        push_wasm_section(&mut passive_wasm, 11, &[1, 0x01, 2, b'h', b'i']);

        let passive_mod = Module::new(&engine, &passive_wasm).unwrap();
        assert!(!snapshot::module_can_reuse_in_place(&passive_mod, Some(&passive_wasm)));

        let mut runner = SnapshotRunner::try_new_with_bytes(
            &engine,
            &linker,
            &passive_mod,
            Some(&passive_wasm),
            &[],
            &VirtualFs::new(),
        )
        .unwrap()
        .unwrap();
        assert!(!runner.can_reuse_in_place());
        let faults = BTreeMap::new();
        assert_eq!(runner.run_seed(0, 1, &faults, &[]).unwrap().exit_code, 0);
        assert_eq!(runner.run_seed(1, 1, &faults, &[]).unwrap().exit_code, 0);

        // 3. Malformed section 11 (unknown flags / truncated) conservatively returns `false`.
        let mut bad_flags_wasm = make_base();
        push_wasm_section(&mut bad_flags_wasm, 10, &[1, 2, 0x00, 0x0b]);
        push_wasm_section(&mut bad_flags_wasm, 11, &[1, 0x03, 0x00]);
        assert!(!snapshot::module_can_reuse_in_place(&active_mod, Some(&bad_flags_wasm)));

        let mut trunc_data_wasm = make_base();
        push_wasm_section(&mut trunc_data_wasm, 10, &[1, 2, 0x00, 0x0b]);
        push_wasm_section(&mut trunc_data_wasm, 11, &[1, 0x00, 0x41, 0x00, 0x0b, 10, b'x']);
        assert!(!snapshot::module_can_reuse_in_place(&active_mod, Some(&trunc_data_wasm)));
    }

    #[test]
    fn r4_b_05_vfs_rename_regular_file_updates_open_fds() {
        use vfs::*;

        let mut fs = VirtualFs::new();
        let fd1 = fs.path_open(ROOT_FD, "a.txt", OFLAGS_CREAT, 0, 1).unwrap();
        assert_eq!(fs.fd_write(fd1, b"hello", 2), Ok(5));
        assert_eq!(fs.fd_seek(fd1, 0, WHENCE_SET), Ok(0));
        let fd2 = fs.path_open(ROOT_FD, "a.txt", 0, FDFLAGS_APPEND, 3).unwrap();
        let fd_other = fs.path_open(ROOT_FD, "other.txt", OFLAGS_CREAT, 0, 4).unwrap();
        assert_eq!(fs.fd_write(fd_other, b"stay", 5), Ok(4));

        assert_eq!(fs.rename(ROOT_FD, "a.txt", ROOT_FD, "b.txt"), ESUCCESS);
        assert!(fs.stat_path(ROOT_FD, "a.txt").is_err());

        // Both open FDs for `a.txt` now track `b.txt`, while `other.txt` is untouched.
        let mut buf = [0u8; 16];
        assert_eq!(fs.fd_read(fd1, &mut buf), Ok(5));
        assert_eq!(&buf[..5], b"hello");
        assert_eq!(fs.fd_write(fd2, b" world", 6), Ok(6));
        assert_eq!(fs.stat_fd(fd1).unwrap().1, 11);
        assert_eq!(fs.stat_path(ROOT_FD, "b.txt").unwrap().1, 11);
        assert_eq!(fs.fd_sync(fd1), ESUCCESS);

        // After power loss, durable `b.txt` persists with `"hello world"`.
        fs.power_loss();
        let fd_after = fs.path_open(ROOT_FD, "b.txt", 0, 0, 7).unwrap();
        let mut after = [0u8; 16];
        assert_eq!(fs.fd_read(fd_after, &mut after), Ok(11));
        assert_eq!(&after[..11], b"hello world");
    }

    // -----------------------------------------------------------------------
    // Round-5 Regression Tests (R5-C-01 .. R5-C-07)
    // -----------------------------------------------------------------------

    #[test]
    fn r5_c_01_02_03_sqlite_subsec_utc_blob_and_nul_hardening() {
        let mut dev = SqliteDev::new_seeded(77);
        let t0 = VIRTUAL_EPOCH_NS + 10_250_000_000; // 2025-01-01 00:00:10.250
        dev.set_wall_ns(t0);
        let db = sqlite_rpc(&mut dev, json!({"op": "open"}))["db"].as_u64().unwrap();

        // [R5-C-01] `subsec` / `subsecond` time-value synonyms must use virtual clock with ms precision.
        let sub = sqlite_rpc(
            &mut dev,
            json!({
                "op": "exec",
                "db": db,
                "sql": "SELECT datetime('subsec'), datetime('SUBSECOND'), datetime(' subsec ', '+1 day'), time('subsec'), date('subsec'), unixepoch('subsec'), strftime('%Y-%m-%d %H:%M:%f', 'subsec'), timediff('subsec', '2025-01-01 00:00:00.000'), timediff('2025-01-01 00:01:10.250', 'SUBSECOND')"
            }),
        );
        assert_eq!(sub["ok"], json!(true), "subsec queries failed: {sub}");
        assert_eq!(
            sub["rows"][0],
            json!([
                "2025-01-01 00:00:10.250",
                "2025-01-01 00:00:10.250",
                "2025-01-02 00:00:10.250",
                "00:00:10.250",
                "2025-01-01",
                1_735_689_610.25,
                "2025-01-01 00:00:10.250",
                "+0000-00-00 00:00:10.250",
                "+0000-00-00 00:01:00.000"
            ])
        );

        // Advance virtual clock and verify `subsec` follows the virtual clock deterministically.
        dev.set_wall_ns(t0 + 5_500_000_000); // 2025-01-01 00:00:15.750
        let sub2 = sqlite_rpc(
            &mut dev,
            json!({"op": "exec", "db": db, "sql": "SELECT datetime('subsec')"}),
        );
        assert_eq!(sub2["rows"][0][0], json!("2025-01-01 00:00:15.750"));
        dev.set_wall_ns(t0);

        // [R5-C-02] BOTH `utc` and `localtime` modifiers must be rejected across all datetime funcs.
        for bad_sql in [
            "SELECT datetime('2025-01-01 00:00:00', 'utc')",
            "SELECT datetime('now', 'UTC')",
            "SELECT date('2025-01-01', ' utc ')",
            "SELECT time('12:00:00', 'utc')",
            "SELECT strftime('%H:%M', 'now', 'UTC')",
            "SELECT unixepoch('2025-01-01 00:00:00', 'utc')",
            "SELECT julianday('subsec', '+1 hour', 'utc')",
            "SELECT datetime('subsec', 'localtime')",
        ] {
            let res = sqlite_rpc(&mut dev, json!({"op": "exec", "db": db, "sql": bad_sql}));
            assert_eq!(res["ok"], json!(false), "{bad_sql} must reject host tz modifier: {res}");
        }

        // [R5-C-03] BLOB and NUL-truncated arguments must match SQLite's C-string parsing identically.
        let blob_and_nul = sqlite_rpc(
            &mut dev,
            json!({
                "op": "exec",
                "db": db,
                "sql": "SELECT datetime(X'6e6f77'), datetime(X'737562736563'), datetime(X'6e6f77006a756e6b'), datetime('now' || char(0) || 'trailing'), datetime('subsec' || char(0) || 'trailing'), timediff(X'6e6f770078', '2025-01-01 00:00:00.250'), timediff('2025-01-01 00:00:20.250', 'subsec' || char(0) || 'x'), datetime('2025-01-01 00:00:00', X'2b312064617900757463')"
            }),
        );
        assert_eq!(
            blob_and_nul["ok"],
            json!(true),
            "blob/nul normalized queries failed: {blob_and_nul}"
        );
        assert_eq!(
            blob_and_nul["rows"][0],
            json!([
                "2025-01-01 00:00:10",
                "2025-01-01 00:00:10.250",
                "2025-01-01 00:00:10",
                "2025-01-01 00:00:10",
                "2025-01-01 00:00:10.250",
                "+0000-00-00 00:00:10.000",
                "+0000-00-00 00:00:10.000",
                "2025-01-02 00:00:00"
            ])
        );

        // BLOB and NUL-smuggled `localtime` / `utc` modifiers must be rejected.
        for bad_sql in [
            "SELECT datetime('2025-01-01 00:00:00', X'6c6f63616c74696d65')",
            "SELECT datetime('2025-01-01 00:00:00', X'757463')",
            "SELECT datetime('2025-01-01 00:00:00', 'localtime' || char(0) || 'safe')",
            "SELECT datetime('2025-01-01 00:00:00', 'utc' || char(0) || 'safe')",
            "SELECT datetime('2025-01-01 00:00:00', X'75746300616263')",
            "SELECT strftime('%H:%M', X'6e6f77', X'6c6f63616c74696d650078')",
        ] {
            let res = sqlite_rpc(&mut dev, json!({"op": "exec", "db": db, "sql": bad_sql}));
            assert_eq!(res["ok"], json!(false), "{bad_sql} must reject smuggled host tz: {res}");
        }
    }

    #[test]
    fn r5_c_04_vfs_empty_write_and_corrupt_file_preserve_arc_sharing() {
        use std::sync::Arc;
        use vfs::*;

        let mut fs = VirtualFs::new();
        let fd = fs.path_open(ROOT_FD, "data.bin", OFLAGS_CREAT, 0, 1).unwrap();
        assert_eq!(fs.fd_write(fd, &[0xAAu8; 100], 2), Ok(100));
        assert_eq!(fs.fd_sync(fd), ESUCCESS);
        // "/" (1) + "/data.bin" (9) + shared data (100) = 110.
        assert_eq!(fs.total_bytes(), 110);
        assert!(Arc::ptr_eq(
            &fs.nodes["/data.bin"].dirty_data,
            &fs.nodes["/data.bin"].durable_data
        ));

        // Empty write within `cur_file_len` must update mtime without calling `Arc::make_mut`
        // or splitting the shared Arc even when at exact quota limit.
        fs.max_bytes = Some(110);
        assert_eq!(fs.fd_pwrite(fd, 50, b"", 99), Ok(0));
        assert_eq!(fs.nodes["/data.bin"].mtime_ns, 99);
        assert!(Arc::ptr_eq(
            &fs.nodes["/data.bin"].dirty_data,
            &fs.nodes["/data.bin"].durable_data
        ));
        assert_eq!(fs.total_bytes(), 110);

        // Out-of-bounds `corrupt_file` must return false without splitting the shared Arc.
        assert!(!fs.corrupt_file("/data.bin", 200, 0x01));
        assert_eq!(fs.corrupt_count, 0);
        assert!(Arc::ptr_eq(
            &fs.nodes["/data.bin"].dirty_data,
            &fs.nodes["/data.bin"].durable_data
        ));
        assert_eq!(fs.total_bytes(), 110);

        // In-bounds `corrupt_file` on a synced file clones once, preserves dirty==durable Arc sharing,
        // does not increase `total_bytes()`, and does not mutate external snapshot clones.
        let snap = fs.clone();
        assert!(fs.corrupt_file("/data.bin", 10, 0x5A));
        assert_eq!(fs.corrupt_count, 1);
        assert!(Arc::ptr_eq(
            &fs.nodes["/data.bin"].dirty_data,
            &fs.nodes["/data.bin"].durable_data
        ));
        assert_eq!(fs.total_bytes(), 110);
        assert_eq!(fs.nodes["/data.bin"].dirty_data[10], 0xAA ^ 0x5A);
        assert_eq!(fs.nodes["/data.bin"].durable_data[10], 0xAA ^ 0x5A);
        assert_eq!(snap.nodes["/data.bin"].dirty_data[10], 0xAA);
    }

    #[test]
    fn r5_c_05_vfs_cross_node_arc_dedup_and_rename_cow_quota() {
        use std::sync::Arc;
        use vfs::*;

        let mut fs = VirtualFs::new();
        let fd = fs.path_open(ROOT_FD, "a.bin", OFLAGS_CREAT, 0, 1).unwrap();
        assert_eq!(fs.fd_write(fd, &[1u8; 100], 2), Ok(100));
        assert_eq!(fs.fd_sync(fd), ESUCCESS);
        assert_eq!(fs.total_bytes(), 107); // "/" (1) + "/a.bin" (6) + 100

        // Rename synced `/a.bin` -> `/b.bin`: `/a.bin` keeps durable_data and `/b.bin` shares
        // that exact Arc as dirty_data. `total_bytes()` must deduplicate across nodes!
        assert_eq!(fs.rename(ROOT_FD, "a.bin", ROOT_FD, "b.bin"), ESUCCESS);
        assert!(Arc::ptr_eq(&fs.nodes["/a.bin"].durable_data, &fs.nodes["/b.bin"].dirty_data));
        // "/" (1) + "/a.bin" (6) + "/b.bin" (6) + 100 (shared once!) = 113.
        assert_eq!(fs.total_bytes(), 113);

        // With max_bytes = 150, overwriting `/b.bin` requires CoW split (+100 -> 213 > 150) => ENOSPC!
        fs.max_bytes = Some(150);
        assert_eq!(fs.fd_pwrite(fd, 0, b"x", 3), Err(ENOSPC));
        assert_eq!(fs.total_bytes(), 113);

        // Resizing `/b.bin` to 50 also requires CoW split (+50 -> 163 > 150) => ENOSPC!
        assert_eq!(fs.fd_set_size(fd, 50, 4), ENOSPC);
        assert_eq!(fs.total_bytes(), 113);

        // With max_bytes = 213 (exact fit for CoW split), overwrite succeeds and total_bytes == 213.
        fs.max_bytes = Some(213);
        assert_eq!(fs.fd_pwrite(fd, 0, b"x", 5), Ok(1));
        assert_eq!(fs.total_bytes(), 213);
        assert!(!Arc::ptr_eq(&fs.nodes["/a.bin"].durable_data, &fs.nodes["/b.bin"].dirty_data));

        // External Arc clones (e.g. BootSnapshot) must NOT affect quota determinism for unshared files.
        let _external_snap = fs.clone();
        assert_eq!(fs.fd_pwrite(fd, 1, b"y", 6), Ok(1));
        assert_eq!(fs.total_bytes(), 213);

        // Truncating to 0 never increases total_bytes, even on a shared renamed file at exact quota.
        fs.max_bytes = Some(DEFAULT_MAX_BYTES);
        let fd2 = fs.path_open(ROOT_FD, "c.bin", OFLAGS_CREAT, 0, 7).unwrap();
        assert_eq!(fs.fd_write(fd2, &[2u8; 50], 8), Ok(50));
        assert_eq!(fs.fd_sync(fd2), ESUCCESS);
        assert_eq!(fs.rename(ROOT_FD, "c.bin", ROOT_FD, "d.bin"), ESUCCESS);
        let cur = fs.total_bytes();
        fs.max_bytes = Some(cur);
        assert_eq!(fs.fd_set_size(fd2, 0, 9), ESUCCESS);
        assert_eq!(fs.total_bytes(), cur);
    }

    #[test]
    fn r5_c_06_disable_host_flags_rejects_warm() {
        assert!(is_disabled_host_flag("--warm"));
        assert!(is_disabled_host_flag("--warm=1"));
        assert!(is_disabled_host_flag("--warm=true"));

        assert!(parse_host_flags_with_policy(&["--warm".to_owned()], true, true, None).is_err());
        assert!(parse_host_flags_with_policy(&["--warm=1".to_owned()], true, true, None).is_err());
        assert!(validate_wasm_path_arg("--warm", true).is_err());
        assert!(validate_wasm_path_arg("--warm=1", true).is_err());

        // After `--`, `--warm` is treated as a guest argument, not a host flag.
        let after_dd = parse_host_flags_with_policy(
            &["--".to_owned(), "--warm".to_owned(), "--warm=1".to_owned()],
            true,
            true,
            None,
        )
        .expect("guest args after `--` must be allowed");
        assert!(!after_dd.warm);
        assert_eq!(after_dd.guest_args, vec!["--warm", "--warm=1"]);

        // When host flags are NOT disabled, `--warm` still enables warm mode.
        let enabled = parse_host_flags_with_policy(&["--warm".to_owned()], true, false, None)
            .expect("`--warm` allowed when host flags enabled");
        assert!(enabled.warm);
    }

    #[test]
    fn r5_c_07_snapshot_rejects_mutable_ref_globals_and_propagates_set_errors() {
        let config = build_p1_config();
        let engine = Engine::new(&config).unwrap();
        let mut linker: Linker<SandboxState> = Linker::new(&engine);
        register_deterministic_wasi(&mut linker).unwrap();
        register_spock_dst_extensions(&mut linker).unwrap();

        // 1. Exported mutable `funcref` global initialized to `(ref.func 1)` (`spock_run`),
        //    mutated to `(ref.null func)` on first seed call. Must NOT reuse in-place AND
        //    must NOT attempt cross-store `Global::set` overlay across fresh instances!
        let mut funcref_wasm = vec![0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00];
        // Type section: type 0 = fd_write(i32,i32,i32,i32)->i32, type 1 = spock_run(i64,i64)->()
        push_wasm_section(
            &mut funcref_wasm,
            1,
            &[2, 0x60, 4, 0x7f, 0x7f, 0x7f, 0x7f, 1, 0x7f, 0x60, 2, 0x7e, 0x7e, 0],
        );
        // Import fd_write as func 0
        let mut imp = vec![1];
        imp.push(b"wasi_snapshot_preview1".len() as u8);
        imp.extend_from_slice(b"wasi_snapshot_preview1");
        imp.push(b"fd_write".len() as u8);
        imp.extend_from_slice(b"fd_write");
        imp.extend_from_slice(&[0x00, 0x00]);
        push_wasm_section(&mut funcref_wasm, 2, &imp);
        // Function section: func 1 has type 1 (`spock_run`)
        push_wasm_section(&mut funcref_wasm, 3, &[1, 1]);
        // Memory section: 1 page
        push_wasm_section(&mut funcref_wasm, 5, &[1, 0x00, 1]);
        // Global section: global 0 = (mut funcref) = (ref.func 1)
        push_wasm_section(&mut funcref_wasm, 6, &[1, 0x70, 0x01, 0xd2, 0x01, 0x0b]);
        // Export section: memory, spock_run (func 1), cb (global 0)
        let mut exp = vec![3];
        exp.push(b"memory".len() as u8);
        exp.extend_from_slice(b"memory");
        exp.extend_from_slice(&[0x02, 0x00]);
        exp.push(b"spock_run".len() as u8);
        exp.extend_from_slice(b"spock_run");
        exp.extend_from_slice(&[0x00, 0x01]);
        exp.push(b"cb".len() as u8);
        exp.extend_from_slice(b"cb");
        exp.extend_from_slice(&[0x03, 0x00]);
        push_wasm_section(&mut funcref_wasm, 7, &exp);
        // Body: write '0' + ref.is_null(global.get 0) to stdout, then global.set 0 (ref.null func)
        let body: Vec<u8> = vec![
            0x00, // 0 locals
            // mem[16] = '0' + ref.is_null(global.get 0)  ('0' if non-null, '1' if null)
            0x41, 16, 0x23, 0x00, 0xd1, 0x41, 48, 0x6a, 0x3a, 0x00, 0x00,
            // global.set 0 (ref.null func)
            0xd0, 0x70, 0x24, 0x00, // iov = { ptr: 16, len: 1 } at offset 0
            0x41, 0, 0x41, 16, 0x36, 0x02, 0x00, 0x41, 4, 0x41, 1, 0x36, 0x02, 0x00,
            // fd_write(1, 0, 1, 8)
            0x41, 1, 0x41, 0, 0x41, 1, 0x41, 8, 0x10, 0x00, 0x1a, 0x0b,
        ];
        let mut code = vec![1, body.len() as u8];
        code.extend_from_slice(&body);
        push_wasm_section(&mut funcref_wasm, 10, &code);

        let funcref_mod = Module::new(&engine, &funcref_wasm).unwrap();
        assert!(
            !snapshot::module_can_reuse_in_place(&funcref_mod, Some(&funcref_wasm)),
            "exported mutable funcref global must disable in-place reuse"
        );
        let mut runner = SnapshotRunner::try_new_with_bytes(
            &engine,
            &linker,
            &funcref_mod,
            Some(&funcref_wasm),
            &[],
            &VirtualFs::new(),
        )
        .unwrap()
        .unwrap();
        assert!(!runner.can_reuse_in_place());
        let faults = BTreeMap::new();
        // Both seeds must observe the non-null initial funcref ('0') and succeed cleanly.
        assert_eq!(runner.run_seed(0, 1, &faults, &[]).unwrap().stdout, "0");
        assert_eq!(runner.run_seed(1, 1, &faults, &[]).unwrap().stdout, "0");

        // 2. Immutable `funcref` global is still safe to reuse in-place.
        let mut imm_wasm = vec![0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00];
        push_wasm_section(&mut imm_wasm, 1, &[1, 0x60, 2, 0x7e, 0x7e, 0]);
        push_wasm_section(&mut imm_wasm, 3, &[1, 0]);
        push_wasm_section(&mut imm_wasm, 5, &[1, 0x00, 1]);
        push_wasm_section(&mut imm_wasm, 6, &[1, 0x70, 0x00, 0xd0, 0x70, 0x0b]);
        let mut exp3 = vec![2];
        exp3.push(b"memory".len() as u8);
        exp3.extend_from_slice(b"memory");
        exp3.extend_from_slice(&[0x02, 0x00]);
        exp3.push(b"spock_run".len() as u8);
        exp3.extend_from_slice(b"spock_run");
        exp3.extend_from_slice(&[0x00, 0x00]);
        push_wasm_section(&mut imm_wasm, 7, &exp3);
        push_wasm_section(&mut imm_wasm, 10, &[1, 2, 0x00, 0x0b]);
        let imm_mod = Module::new(&engine, &imm_wasm).unwrap();
        assert!(
            snapshot::module_can_reuse_in_place(&imm_mod, Some(&imm_wasm)),
            "immutable funcref global should still allow in-place reuse"
        );

        // 3. Exported mutable `externref` global (defined in section 6 or imported in section 2)
        //    must also be rejected by `has_unrestorable_instance_state`.
        let mut externref_wasm = vec![0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00];
        push_wasm_section(&mut externref_wasm, 1, &[1, 0x60, 2, 0x7e, 0x7e, 0]);
        push_wasm_section(&mut externref_wasm, 3, &[1, 0]);
        push_wasm_section(&mut externref_wasm, 5, &[1, 0x00, 1]);
        // Global section: global 0 = (mut externref) = (ref.null extern)
        push_wasm_section(&mut externref_wasm, 6, &[1, 0x6f, 0x01, 0xd0, 0x6f, 0x0b]);
        let mut exp2 = vec![3];
        exp2.push(b"memory".len() as u8);
        exp2.extend_from_slice(b"memory");
        exp2.extend_from_slice(&[0x02, 0x00]);
        exp2.push(b"spock_run".len() as u8);
        exp2.extend_from_slice(b"spock_run");
        exp2.extend_from_slice(&[0x00, 0x00]);
        exp2.push(b"ext".len() as u8);
        exp2.extend_from_slice(b"ext");
        exp2.extend_from_slice(&[0x03, 0x00]);
        push_wasm_section(&mut externref_wasm, 7, &exp2);
        push_wasm_section(&mut externref_wasm, 10, &[1, 2, 0x00, 0x0b]);
        assert!(
            !snapshot::module_can_reuse_in_place(&imm_mod, Some(&externref_wasm)),
            "exported mutable externref global must disable in-place reuse"
        );

        let mut imp_externref_wasm = vec![0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00];
        push_wasm_section(&mut imp_externref_wasm, 1, &[1, 0x60, 2, 0x7e, 0x7e, 0]);
        // Import section: 1 imported mutable externref global (`env.g`)
        let mut imp_ext = vec![1];
        imp_ext.push(b"env".len() as u8);
        imp_ext.extend_from_slice(b"env");
        imp_ext.push(b"g".len() as u8);
        imp_ext.extend_from_slice(b"g");
        imp_ext.extend_from_slice(&[0x03, 0x6f, 0x01]);
        push_wasm_section(&mut imp_externref_wasm, 2, &imp_ext);
        push_wasm_section(&mut imp_externref_wasm, 3, &[1, 0]);
        push_wasm_section(&mut imp_externref_wasm, 5, &[1, 0x00, 1]);
        push_wasm_section(&mut imp_externref_wasm, 7, &exp2);
        push_wasm_section(&mut imp_externref_wasm, 10, &[1, 2, 0x00, 0x0b]);
        assert!(
            !snapshot::module_can_reuse_in_place(&imm_mod, Some(&imp_externref_wasm)),
            "imported mutable externref global must disable in-place reuse"
        );
    }
}
