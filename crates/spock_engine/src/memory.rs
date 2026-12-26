//! Host memory awareness and OOM protection for `spock_engine`, `spock_gpu`, and `spockd`.
//!
//! Model checking can allocate gigabytes of seen-state tables, value stores, and GPU buffers.
//! Rather than allowing a check to exhaust host RAM and trigger OS OOM-killing or desktop
//! freezes, [`Budget`] tracks both the process's physical footprint and the host's remaining
//! available memory and stops cleanly with [`OUT_OF_MEMORY`].

use std::sync::atomic::{AtomicBool, Ordering};
#[cfg(not(target_family = "wasm"))]
use std::{sync::Arc, time::Duration};

/// Canonical error message returned when a check stops before exhausting host or configured RAM.
pub const OUT_OF_MEMORY: &str = "Out of available memory";

/// Minimum safety reserve kept free for the host OS (512 MiB).
const MIN_RESERVE_BYTES: u64 = 512 * 1024 * 1024;
/// Maximum default safety reserve kept free for the host OS (4 GiB).
const MAX_RESERVE_BYTES: u64 = 4 * 1024 * 1024 * 1024;

/// Process-wide OOM cancellation latch, tripped by a watchdog (e.g. `spockd`) or an engine check.
static OOM_TRIPPED: AtomicBool = AtomicBool::new(false);

/// Returns `true` if the process-wide OOM watchdog latch has been tripped.
#[inline]
pub fn is_oom_tripped() -> bool {
    OOM_TRIPPED.load(Ordering::Relaxed)
}

/// Trips the process-wide OOM cancellation latch so active searches exit immediately.
pub fn trip_oom() {
    OOM_TRIPPED.store(true, Ordering::Release);
}

/// Clears the process-wide OOM cancellation latch before starting a new check.
pub fn reset_oom() {
    OOM_TRIPPED.store(false, Ordering::Release);
}

/// Instantaneous view of host RAM and this process's physical footprint.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Snapshot {
    /// Total physical RAM installed on the host, in bytes.
    pub total_bytes: u64,
    /// Approximate physical RAM available without heavy swapping, in bytes.
    pub available_bytes: u64,
    /// This process's current physical memory footprint (including shared Metal buffers on macOS).
    pub process_bytes: u64,
}

// A host reserve needs a fresh availability sample but no process footprint.
// Keep these separate so a host-only check never returns an incomplete Snapshot.
struct HostMemory {
    total_bytes: u64,
    available_bytes: u64,
}

impl Snapshot {
    /// Samples the host's current memory state, or `None` on unsupported platforms.
    pub fn current() -> Option<Self> {
        let HostMemory { total_bytes, available_bytes } = platform::host_memory()?;
        Some(Self { total_bytes, available_bytes, process_bytes: platform::process_bytes() })
    }
}

/// Default amount of host RAM kept available as a safety floor (10% of total RAM, clamped to
/// 512 MiB ..= 4 GiB).
pub fn default_min_free_bytes(total_bytes: u64) -> u64 {
    if total_bytes == 0 {
        return 0;
    }
    let tenth = total_bytes / 10;
    // Never demand a reserve larger than half the machine's RAM on tiny containers.
    let cap = (total_bytes / 2).min(MAX_RESERVE_BYTES);
    tenth.clamp(MIN_RESERVE_BYTES.min(cap), cap)
}

/// Parses a human-readable memory limit such as `"16G"`, `"4096M"`, `"512MiB"`, `"1073741824"`,
/// or a percentage of host RAM such as `"75%"`.
pub fn parse_size(raw: &str) -> Result<u64, String> {
    let s = raw.trim();
    if s.is_empty() {
        return Err("empty memory size".to_owned());
    }
    if let Some(pct_str) = s.strip_suffix('%') {
        let pct: f64 =
            pct_str.trim().parse().map_err(|_| format!("invalid memory percentage `{raw}`"))?;
        if !(1.0..=99.0).contains(&pct) {
            return Err(format!("memory percentage `{raw}` must be between 1% and 99%"));
        }
        let total = platform::host_memory()
            .map(|sn| sn.total_bytes)
            .ok_or_else(|| "cannot resolve percentage memory limit on this platform".to_owned())?;
        return Ok(((total as f64) * (pct / 100.0)) as u64);
    }

    let split = s.find(|c: char| !c.is_ascii_digit() && c != '.').unwrap_or(s.len());
    let (num_part, unit_part) = s.split_at(split);
    let value: f64 = num_part.parse().map_err(|_| format!("invalid memory size `{raw}`"))?;
    if !value.is_finite() || value <= 0.0 {
        return Err(format!("memory size `{raw}` must be positive"));
    }
    let mult: u64 = match unit_part.trim().to_ascii_lowercase().as_str() {
        "" | "b" => 1,
        "k" | "kb" | "kib" => 1024,
        "m" | "mb" | "mib" => 1024 * 1024,
        "g" | "gb" | "gib" => 1024 * 1024 * 1024,
        "t" | "tb" | "tib" => 1024 * 1024 * 1024 * 1024,
        other => return Err(format!("unknown memory unit `{other}` in `{raw}`")),
    };
    let bytes = value * (mult as f64);
    if !bytes.is_finite() || bytes >= (u64::MAX as f64) {
        return Err(format!("memory size `{raw}` overflows u64"));
    }
    Ok(bytes as u64)
}

/// Reads `$SPOCK_MAX_MEMORY` if set and valid.
pub fn env_max_memory() -> Option<u64> {
    #[cfg(target_family = "wasm")]
    {
        None
    }
    #[cfg(not(target_family = "wasm"))]
    {
        let raw = std::env::var("SPOCK_MAX_MEMORY").ok()?;
        parse_size(&raw).ok()
    }
}

/// Effective memory ceiling for one model check or daemon instance.
#[derive(Clone, Copy, Debug)]
pub struct Budget {
    /// Explicit per-process physical footprint ceiling (bytes), if configured.
    pub max_bytes: Option<u64>,
    /// Minimum available host RAM to keep free (bytes).
    pub min_free_bytes: u64,
}

impl Budget {
    /// Builds a budget combining an explicit ceiling (or `$SPOCK_MAX_MEMORY`) with the host's
    /// automatic safety reserve.
    pub fn from_max(max_bytes: Option<u64>) -> Self {
        let max_bytes = max_bytes.or_else(env_max_memory);
        let min_free_bytes =
            platform::host_memory().map(|s| default_min_free_bytes(s.total_bytes)).unwrap_or(0);
        Self { max_bytes, min_free_bytes }
    }

    /// Checks whether the current process footprint plus a planned allocation of `pending_bytes`
    /// stays safely within both the configured ceiling and the host's available RAM reserve.
    ///
    /// Returns `Err(OUT_OF_MEMORY)` if proceeding would risk OOMing the host.
    pub fn check(&self, pending_bytes: u64) -> Result<(), &'static str> {
        if is_oom_tripped() {
            return Err(OUT_OF_MEMORY);
        }
        let Some(snap) = platform::host_memory() else {
            if let Some(max) = self.max_bytes
                && pending_bytes > max
            {
                return Err(OUT_OF_MEMORY);
            }
            return Ok(());
        };
        if let Some(max) = self.max_bytes
            && platform::process_bytes().saturating_add(pending_bytes) > max
        {
            return Err(OUT_OF_MEMORY);
        }
        if self.min_free_bytes > 0 {
            if pending_bytes > snap.total_bytes.saturating_sub(self.min_free_bytes) {
                return Err(OUT_OF_MEMORY);
            }
            if snap.available_bytes < self.min_free_bytes.saturating_add(pending_bytes) {
                return Err(OUT_OF_MEMORY);
            }
        }
        Ok(())
    }

    /// Checks only whether the host itself is currently out of available memory (ignoring this
    /// process's footprint, useful when supervising external child processes in `spockd` mesh).
    pub fn check_host_available(&self) -> Result<(), &'static str> {
        let Some(snap) = platform::host_memory() else {
            return Ok(());
        };
        if self.min_free_bytes > 0 && snap.available_bytes < self.min_free_bytes {
            return Err(OUT_OF_MEMORY);
        }
        Ok(())
    }
}

/// Spawns a lightweight background watchdog thread that polls host memory every `interval` and
/// trips [`trip_oom`] if `budget.check(0)` fails. Stops automatically when `stop` is set.
#[cfg(not(target_family = "wasm"))]
pub fn spawn_watchdog(
    budget: Budget,
    interval: Duration,
    stop: Arc<AtomicBool>,
) -> Option<std::thread::JoinHandle<()>> {
    std::thread::Builder::new()
        .name("spock-mem-watchdog".into())
        .spawn(move || {
            while !stop.load(Ordering::Relaxed) {
                if budget.check(0).is_err() {
                    trip_oom();
                }
                std::thread::sleep(interval);
            }
        })
        .ok()
}

#[cfg(target_os = "macos")]
mod platform {
    use super::HostMemory;
    use std::{ffi::c_void, sync::OnceLock};

    const HOST_VM_INFO64: i32 = 4;
    const HOST_VM_INFO64_COUNT: u32 = 104;
    const RUSAGE_INFO_V2: i32 = 2;

    unsafe extern "C" {
        fn sysctlbyname(
            name: *const std::ffi::c_char,
            oldp: *mut c_void,
            oldlenp: *mut usize,
            newp: *mut c_void,
            newlen: usize,
        ) -> i32;
        fn mach_host_self() -> u32;
        fn host_page_size(host: u32, page_size: *mut usize) -> i32;
        fn host_statistics64(
            host: u32,
            flavor: i32,
            host_info_out: *mut u32,
            host_info_out_cnt: *mut u32,
        ) -> i32;
        fn getpid() -> i32;
        fn proc_pid_rusage(pid: i32, flavor: i32, buffer: *mut c_void) -> i32;
    }

    // The RAM and page sizes are fixed for this host. Retry on a failed probe.
    fn sizes(host: u32) -> Option<(u64, usize)> {
        static SIZES: OnceLock<(u64, usize)> = OnceLock::new();
        if let Some(&sizes) = SIZES.get() {
            return Some(sizes);
        }
        let mut total_bytes: u64 = 0;
        let mut len = std::mem::size_of::<u64>();
        let rc = unsafe {
            sysctlbyname(
                c"hw.memsize".as_ptr(),
                (&mut total_bytes as *mut u64).cast::<c_void>(),
                &mut len,
                std::ptr::null_mut(),
                0,
            )
        };
        if rc != 0 || total_bytes == 0 {
            return None;
        }

        let mut page_size: usize = 0;
        if unsafe { host_page_size(host, &mut page_size) } != 0 || page_size == 0 {
            return None;
        }
        Some(*SIZES.get_or_init(|| (total_bytes, page_size)))
    }

    pub(super) fn host_memory() -> Option<HostMemory> {
        // Each mach_host_self call acquires a send right. Keep one for the process
        // instead of leaking one per sample, even when workers sample concurrently.
        static HOST: OnceLock<u32> = OnceLock::new();
        let host = *HOST.get_or_init(|| unsafe { mach_host_self() });
        let (total_bytes, page_size) = sizes(host)?;
        let mut vm = [0u32; HOST_VM_INFO64_COUNT as usize];
        let mut count = HOST_VM_INFO64_COUNT;
        if unsafe { host_statistics64(host, HOST_VM_INFO64, vm.as_mut_ptr(), &mut count) } != 0 {
            return None;
        }
        // `vm_statistics64_data_t`: offset 0 = free_count (u32), offset 8 = inactive_count (u32).
        let free_pages = u64::from(vm[0]);
        let inactive_pages = u64::from(vm[2]);
        let available_bytes = free_pages
            .saturating_add(inactive_pages)
            .saturating_mul(page_size as u64)
            .min(total_bytes);

        Some(HostMemory { total_bytes, available_bytes })
    }

    pub(super) fn process_bytes() -> u64 {
        // `rusage_info_v2`: 160 bytes (20 u64s); offset 72 (index 9) = ri_phys_footprint.
        let mut ri = [0u64; 20];
        unsafe {
            let pid = getpid();
            if proc_pid_rusage(pid, RUSAGE_INFO_V2, ri.as_mut_ptr().cast::<c_void>()) == 0 {
                ri[9]
            } else {
                0
            }
        }
    }
}

#[cfg(target_os = "linux")]
mod platform {
    use super::HostMemory;

    unsafe extern "C" {
        fn sysconf(name: i32) -> isize;
    }

    pub(super) fn host_memory() -> Option<HostMemory> {
        let meminfo = std::fs::read_to_string("/proc/meminfo").ok()?;
        let mut total_kib = None;
        let mut avail_kib = None;
        let mut free_kib = None;
        for line in meminfo.lines() {
            if let Some(rest) = line.strip_prefix("MemTotal:") {
                total_kib = rest.split_whitespace().next()?.parse::<u64>().ok();
            } else if let Some(rest) = line.strip_prefix("MemAvailable:") {
                avail_kib = rest.split_whitespace().next()?.parse::<u64>().ok();
            } else if let Some(rest) = line.strip_prefix("MemFree:") {
                free_kib = rest.split_whitespace().next()?.parse::<u64>().ok();
            }
        }
        let total_bytes = total_kib?.saturating_mul(1024);
        let available_bytes = avail_kib.or(free_kib)?.saturating_mul(1024).min(total_bytes);

        Some(HostMemory { total_bytes, available_bytes })
    }

    pub(super) fn process_bytes() -> u64 {
        let page_size = unsafe {
            sysconf(30 /* _SC_PAGESIZE */)
        }
        .max(4096) as u64;
        std::fs::read_to_string("/proc/self/statm")
            .ok()
            .and_then(|s| s.split_whitespace().nth(1)?.parse::<u64>().ok())
            .map(|pages| pages.saturating_mul(page_size))
            .unwrap_or(0)
    }
}

#[cfg(target_arch = "wasm32")]
mod platform {
    use super::HostMemory;

    pub(super) fn host_memory() -> Option<HostMemory> {
        // No host-reserve heuristics on wasm.
        Some(HostMemory { total_bytes: 0, available_bytes: 0 })
    }

    pub(super) fn process_bytes() -> u64 {
        // Linear memory size in 64 KiB pages enforces explicit ceilings (issue #29).
        (core::arch::wasm32::memory_size(0) as u64).saturating_mul(65_536)
    }
}

#[cfg(not(any(target_os = "macos", target_os = "linux", target_arch = "wasm32")))]
mod platform {
    use super::HostMemory;

    pub(super) fn host_memory() -> Option<HostMemory> {
        None
    }

    pub(super) fn process_bytes() -> u64 {
        0
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parse_size_handles_units_and_percent() {
        assert_eq!(parse_size("1024").unwrap(), 1024);
        assert_eq!(parse_size("512K").unwrap(), 512 * 1024);
        assert_eq!(parse_size("256MiB").unwrap(), 256 * 1024 * 1024);
        assert_eq!(parse_size("4G").unwrap(), 4 * 1024 * 1024 * 1024);
        assert_eq!(parse_size("1.5G").unwrap(), (1.5 * 1024.0 * 1024.0 * 1024.0) as u64);
        assert!(parse_size("0").is_err());
        assert!(parse_size("-4G").is_err());
        assert!(parse_size("100%").is_err());
        if Snapshot::current().is_some() {
            let half = parse_size("50%").unwrap();
            assert!(half > 0);
        }
    }

    #[test]
    fn snapshot_and_budget_enforce_limit() {
        reset_oom();
        let Some(snap) = Snapshot::current() else {
            return;
        };
        assert!(snap.total_bytes > 0);
        assert!(snap.available_bytes <= snap.total_bytes);
        // A host-only budget still enforces its reserve with no explicit process limit.
        let reserve = Budget { max_bytes: None, min_free_bytes: u64::MAX };
        assert_eq!(reserve.check(0), Err(OUT_OF_MEMORY));
        assert_eq!(reserve.check_host_available(), Err(OUT_OF_MEMORY));
        // Tiny budget (1 byte) must fail immediately with OUT_OF_MEMORY.
        let tiny = Budget { max_bytes: Some(1), min_free_bytes: 0 };
        assert_eq!(tiny.check(0), Err(OUT_OF_MEMORY));
        // Pending allocation larger than host RAM must fail immediately with OUT_OF_MEMORY.
        let host = Budget::from_max(None);
        assert_eq!(host.check(snap.total_bytes), Err(OUT_OF_MEMORY));
    }
}
