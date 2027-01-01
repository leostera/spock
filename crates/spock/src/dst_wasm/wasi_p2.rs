//! Deterministic WASI Preview 2 (Component Model) host for `spock-dst-wasm`.
//!
//! Auto-activated whenever the target `.wasm` has the WASM Component header (`\0asm\x0d\x00\x01\x00`),
//! enabling Firefox SpiderMonkey (`StarlingMonkey` / `starling.wasm`), `componentize-py`,
//! `wasm32-wasip2` Rust/Go components, etc. with:
//!   - Seeded `SplitMix64` `RngCore` for `wasi:random/random` & `insecure-random`
//!   - Deterministic virtual `HostWallClock` & `HostMonotonicClock` (with `wall_offset_ns`,
//!     `advance_ms`, and `subscribe_duration`/`subscribe_instant` instant time-warp!)
//!   - In-memory HTTP control plane at `http://spock.ctl/rpc` (`ping`, `time.*`, `faults.*`,
//!     `http.set_faults`, `http.mock`, `http.clear_mocks`, `http.stats`, `trace.*`)
//!   - Hermetic outbound `WasiHttpView::send_request` interception (fault injection + programmable
//!     URL-prefix mocks + `requests`/`faults` trace recording; zero ambient network leakage!)
//!   - Automatic `wasi:http/incoming-handler` (async event loop) & `wasi:cli/run` execution
//!   - `.cwasm` compiled-component disk cache

use std::{
    collections::{BTreeMap, BTreeSet},
    convert::Infallible,
    fs,
    future::Future,
    path::{Path, PathBuf},
    pin::Pin,
    sync::{
        Arc, Mutex,
        atomic::{AtomicI64, AtomicU64, Ordering},
    },
    task::{Context as TaskContext, Poll, Waker},
    time::Duration,
};

use anyhow::{Context as _, Result};
use bytes::Bytes;
use http_body_util::{BodyExt as _, Full};
use rand_core::{CryptoRng, Error as RandError, RngCore};
use serde_json::{Value, json};
use tokio::sync::oneshot;
use wasmtime::{
    Config, Engine, Store, StoreLimits,
    component::{Component, InstancePre, Linker, Resource},
};
use wasmtime_wasi::{
    DirPerms, FilePerms, HostMonotonicClock, HostWallClock, I32Exit, Pollable, ResourceTable,
    Subscribe, WasiCtx, WasiCtxBuilder, WasiView, async_trait,
    bindings::{
        CommandIndices, CommandPre,
        clocks::monotonic_clock::{self, Duration as WasiDuration, Instant as WasiInstant},
    },
    pipe::MemoryOutputPipe,
    subscribe,
};
use wasmtime_wasi_http::{
    HttpResult, WasiHttpCtx, WasiHttpView,
    bindings::{
        Proxy, ProxyIndices, ProxyPre,
        http::types::{ErrorCode, Scheme},
    },
    body::{HyperIncomingBody, HyperOutgoingBody},
    types::{HostFutureIncomingResponse, IncomingResponse, OutgoingRequestConfig},
};

use super::{
    DEFAULT_FUEL_LIMIT, RunOutput, SplitMix64, VIRTUAL_EPOCH_NS, build_store_limits,
    cwasm_cache_key, is_secure_cwasm_file, resolve_cwasm_env_file, secure_cwasm_cache_dir,
    write_cwasm_cache_atomic,
};

const P2_CWASM_CONFIG_TAG: &str = "p2:component_model=true,async_support=true,consume_fuel=true,nan_canon=true,relaxed_simd_det=true";
const MAX_HTTP_DELAY_MS: u64 = 3_600_000;
const MAX_P2_HTTP_BODY_BYTES: usize = 4 * 1024 * 1024;
const MAX_P2_MOCKS: usize = 256;
const MAX_P2_TRACE_EVENTS: usize = 10_000;

fn build_p2_config() -> Config {
    let mut config = Config::new();
    config.wasm_component_model(true);
    config.async_support(true);
    config.consume_fuel(true);
    config.cranelift_nan_canonicalization(true);
    config.relaxed_simd_deterministic(true);
    config
}

/// Tracks Tokio background tasks spawned during a single P2 seed (warp ticks & outbound HTTP)
/// so all of them are deterministically aborted when the seed completes.
#[derive(Clone, Default)]
struct SeedTaskTracker {
    handles: Arc<Mutex<Vec<tokio::task::AbortHandle>>>,
}

impl SeedTaskTracker {
    fn track(&self, handle: tokio::task::AbortHandle) {
        let mut guard = self.handles.lock().expect("task tracker lock");
        if guard.len() >= 128 {
            guard.retain(|h| !h.is_finished());
        }
        guard.push(handle);
    }

    fn abort_all(&self) {
        let handles: Vec<tokio::task::AbortHandle> = {
            let mut guard = self.handles.lock().expect("task tracker lock");
            std::mem::take(&mut *guard)
        };
        for h in handles {
            h.abort();
        }
    }
}

struct AbortTasksOnDrop {
    tracker: SeedTaskTracker,
}

impl Drop for AbortTasksOnDrop {
    fn drop(&mut self) {
        self.tracker.abort_all();
    }
}

/// Detect whether a `.wasm` file is a WASI Preview 2 Component (`\0asm\x0d\x00\x01\x00`)
/// by reading only the 8-byte header (zero full-file allocation on 20–35 MiB interpreters).
pub fn is_wasm_component(path: &Path) -> bool {
    use std::io::Read as _;
    let Ok(mut file) = fs::File::open(path) else { return false };
    let mut header = [0u8; 8];
    file.read_exact(&mut header).is_ok()
        && header[0..4] == *b"\0asm"
        && header[4..8] == [0x0d, 0x00, 0x01, 0x00]
}

/// Deterministic `RngCore + CryptoRng` backed by `SplitMix64` (zero OS entropy).
struct DetRng {
    inner: SplitMix64,
    bytes_emitted: Arc<AtomicU64>,
}

impl RngCore for DetRng {
    fn next_u32(&mut self) -> u32 {
        self.bytes_emitted.fetch_add(4, Ordering::Relaxed);
        self.inner.next_u64() as u32
    }

    fn next_u64(&mut self) -> u64 {
        self.bytes_emitted.fetch_add(8, Ordering::Relaxed);
        self.inner.next_u64()
    }

    fn fill_bytes(&mut self, dest: &mut [u8]) {
        self.bytes_emitted.fetch_add(dest.len() as u64, Ordering::Relaxed);
        self.inner.fill_bytes(dest);
    }

    fn try_fill_bytes(&mut self, dest: &mut [u8]) -> Result<(), RandError> {
        self.fill_bytes(dest);
        Ok(())
    }
}

impl CryptoRng for DetRng {}

// ---------------------------------------------------------------------------
// Deterministic Virtual Clock + Time-Warping Timer Hub
// ---------------------------------------------------------------------------

#[derive(Default)]
struct VirtualTimerHub {
    next_id: u64,
    waiters: BTreeMap<(u64, u64), Waker>,
    warp_scheduled: bool,
}

/// Shared virtual clock (monotonic nanoseconds since virtual boot starting at 1s,
/// plus signed wall-clock offset for NTP skew/jumps and deterministic time-warp timers).
#[derive(Clone)]
struct VirtualClock {
    mono_ns: Arc<AtomicU64>,
    wall_offset_ns: Arc<AtomicI64>,
    warped_ns: Arc<AtomicU64>,
    timers: Arc<Mutex<VirtualTimerHub>>,
    tasks: SeedTaskTracker,
}

impl VirtualClock {
    #[cfg(test)]
    fn new() -> Self {
        Self::with_tasks(SeedTaskTracker::default())
    }

    fn with_tasks(tasks: SeedTaskTracker) -> Self {
        Self {
            mono_ns: Arc::new(AtomicU64::new(1_000_000_000)),
            wall_offset_ns: Arc::new(AtomicI64::new(0)),
            warped_ns: Arc::new(AtomicU64::new(0)),
            timers: Arc::new(Mutex::new(VirtualTimerHub::default())),
            tasks,
        }
    }

    fn mono_now_ns(&self) -> u64 {
        self.mono_ns.load(Ordering::Relaxed)
    }

    fn wall_now_ns(&self) -> u64 {
        let base = VIRTUAL_EPOCH_NS.saturating_add(self.mono_now_ns());
        let off = self.wall_offset_ns.load(Ordering::Relaxed);
        if off >= 0 {
            base.saturating_add(off as u64)
        } else {
            base.saturating_sub(off.unsigned_abs())
        }
    }

    fn warped(&self) -> u64 {
        self.warped_ns.load(Ordering::Relaxed)
    }

    #[allow(deprecated)]
    fn advance_ns(&self, ns: u64) {
        if ns == 0 {
            return;
        }
        let prev = self
            .mono_ns
            .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |cur| Some(cur.saturating_add(ns)))
            .unwrap_or(u64::MAX);
        let new_now = prev.saturating_add(ns);
        let _ = self
            .warped_ns
            .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |cur| Some(cur.saturating_add(ns)));
        self.wake_due_timers(new_now);
    }

    fn advance_ms(&self, ms: u64) {
        self.advance_ns(ms.saturating_mul(1_000_000));
    }

    #[allow(deprecated)]
    fn jump_wall_ms(&self, delta_ms: i64) {
        let delta_ns = delta_ms.saturating_mul(1_000_000);
        let _ = self.wall_offset_ns.fetch_update(Ordering::Relaxed, Ordering::Relaxed, |cur| {
            Some(cur.saturating_add(delta_ns))
        });
    }

    fn wake_due_timers(&self, now_ns: u64) {
        let wakers: Vec<Waker> = {
            let mut hub = self.timers.lock().expect("timer hub lock");
            let ready_keys: Vec<(u64, u64)> =
                hub.waiters.keys().take_while(|(t, _)| *t <= now_ns).copied().collect();
            ready_keys.into_iter().filter_map(|k| hub.waiters.remove(&k)).collect()
        };
        for w in wakers {
            w.wake();
        }
    }

    #[allow(deprecated)]
    fn warp_to_next_timer(&self) {
        let (wakers, schedule_next) = {
            let mut hub = self.timers.lock().expect("timer hub lock");
            hub.warp_scheduled = false;
            let Some(&(next_target, _)) = hub.waiters.keys().next() else {
                return;
            };
            let cur = self.mono_now_ns();
            let effective = next_target.max(cur);
            if effective > cur {
                // Advance atomically under the hub lock so the earliest timer fires cleanly.
                let delta = effective - cur;
                self.mono_ns.store(effective, Ordering::Relaxed);
                let _ =
                    self.warped_ns.fetch_update(Ordering::Relaxed, Ordering::Relaxed, |cur_w| {
                        Some(cur_w.saturating_add(delta))
                    });
            }
            let ready_keys: Vec<(u64, u64)> =
                hub.waiters.keys().take_while(|(t, _)| *t <= effective).copied().collect();
            let wakers: Vec<Waker> =
                ready_keys.into_iter().filter_map(|k| hub.waiters.remove(&k)).collect();
            let schedule_next = if !hub.waiters.is_empty() {
                hub.warp_scheduled = true;
                true
            } else {
                false
            };
            (wakers, schedule_next)
        };
        for w in wakers {
            w.wake();
        }
        if schedule_next {
            self.spawn_warp_tick();
        }
    }

    fn spawn_warp_tick(&self) {
        let clock = self.clone();
        let handle = tokio::spawn(async move {
            // Yield twice so all sibling pollables in the current `wasi:io/poll` call
            // register their deadlines and any immediate in-memory HTTP responses complete
            // before the virtual clock warps to the earliest pending timer.
            tokio::task::yield_now().await;
            tokio::task::yield_now().await;
            clock.warp_to_next_timer();
        });
        self.tasks.track(handle.abort_handle());
    }

    fn sleep_until(&self, target_ns: u64) -> VirtualSleepFuture {
        let id = {
            let mut hub = self.timers.lock().expect("timer hub lock");
            hub.next_id = hub.next_id.wrapping_add(1);
            hub.next_id
        };
        VirtualSleepFuture { clock: self.clone(), target_ns, id, registered: false }
    }

    fn sleep_ms(&self, ms: u64) -> VirtualSleepFuture {
        let target = self.mono_now_ns().saturating_add(ms.saturating_mul(1_000_000));
        self.sleep_until(target)
    }
}

struct VirtualSleepFuture {
    clock: VirtualClock,
    target_ns: u64,
    id: u64,
    registered: bool,
}

impl Future for VirtualSleepFuture {
    type Output = ();

    fn poll(self: Pin<&mut Self>, cx: &mut TaskContext<'_>) -> Poll<Self::Output> {
        let me = self.get_mut();
        if me.clock.mono_now_ns() >= me.target_ns {
            if me.registered {
                let mut hub = me.clock.timers.lock().expect("timer hub lock");
                hub.waiters.remove(&(me.target_ns, me.id));
                me.registered = false;
            }
            return Poll::Ready(());
        }

        let should_spawn = {
            let mut hub = me.clock.timers.lock().expect("timer hub lock");
            // Re-check clock after acquiring lock in case another task just warped.
            if me.clock.mono_now_ns() >= me.target_ns {
                hub.waiters.remove(&(me.target_ns, me.id));
                me.registered = false;
                return Poll::Ready(());
            }
            hub.waiters.insert((me.target_ns, me.id), cx.waker().clone());
            me.registered = true;
            if !hub.warp_scheduled {
                hub.warp_scheduled = true;
                true
            } else {
                false
            }
        };

        if should_spawn {
            me.clock.spawn_warp_tick();
        }

        Poll::Pending
    }
}

impl Drop for VirtualSleepFuture {
    fn drop(&mut self) {
        if self.registered {
            let mut hub = self.clock.timers.lock().expect("timer hub lock");
            hub.waiters.remove(&(self.target_ns, self.id));
            self.registered = false;
        }
    }
}

struct VirtualDeadline {
    clock: VirtualClock,
    target_ns: u64,
}

#[async_trait]
impl Subscribe for VirtualDeadline {
    async fn ready(&mut self) {
        self.clock.sleep_until(self.target_ns).await;
    }
}

impl HostWallClock for VirtualClock {
    fn resolution(&self) -> Duration {
        Duration::from_micros(1)
    }

    fn now(&self) -> Duration {
        Duration::from_nanos(self.wall_now_ns())
    }
}

impl HostMonotonicClock for VirtualClock {
    fn resolution(&self) -> u64 {
        1_000
    }

    fn now(&self) -> u64 {
        self.mono_now_ns()
    }
}

// ---------------------------------------------------------------------------
// In-Memory HTTP Control Plane (`http://spock.ctl/rpc`) + Outbound Faults/Mocks
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
struct HttpFaultConfig {
    status_pct: u8,
    status_codes: Vec<u16>,
    drop_pct: u8,
    disconnect_pct: u8,
    delay_pct: u8,
    delay_min_ms: u64,
    delay_max_ms: u64,
    url_prefix: Option<String>,
}

impl Default for HttpFaultConfig {
    fn default() -> Self {
        Self {
            status_pct: 0,
            status_codes: vec![503],
            drop_pct: 0,
            disconnect_pct: 0,
            delay_pct: 0,
            delay_min_ms: 0,
            delay_max_ms: 0,
            url_prefix: None,
        }
    }
}

impl HttpFaultConfig {
    fn clear(&mut self) {
        *self = Self::default();
    }

    fn matches_url(&self, url: &str) -> bool {
        self.url_prefix.as_deref().is_none_or(|prefix| url.starts_with(prefix))
    }

    fn to_json(&self) -> Value {
        json!({
            "status_pct": self.status_pct,
            "status_codes": self.status_codes,
            "drop_pct": self.drop_pct,
            "disconnect_pct": self.disconnect_pct,
            "delay_pct": self.delay_pct,
            "delay_min_ms": self.delay_min_ms,
            "delay_max_ms": self.delay_max_ms,
            "url_prefix": self.url_prefix,
        })
    }
}

#[derive(Debug, Clone)]
struct HttpMock {
    id: u64,
    prefix: String,
    method: Option<String>,
    status: u16,
    headers: BTreeMap<String, String>,
    body: Vec<u8>,
    delay_ms: u64,
    remaining_times: Option<u32>,
}

#[derive(Debug, Clone, Default)]
struct HttpStats {
    total: u64,
    mocked: u64,
    fault_status: u64,
    fault_dropped: u64,
    fault_disconnected: u64,
    fault_delayed: u64,
    unmocked: u64,
}

struct P2ControlPlane {
    seed: u64,
    steps: u64,
    initial_faults: BTreeMap<String, Value>,
    rng: SplitMix64,
    http_faults: HttpFaultConfig,
    mocks: Vec<HttpMock>,
    next_mock_id: u64,
    http_stats: HttpStats,
    trace_channels: BTreeSet<String>,
    trace_events: Vec<Value>,
}

enum OutboundDecision {
    Response { status: u16, headers: BTreeMap<String, String>, body: Vec<u8>, delay_ms: u64 },
    Error { code: ErrorCode, delay_ms: u64 },
}

impl P2ControlPlane {
    fn new(seed: u64, steps: u64, initial_faults: BTreeMap<String, Value>) -> Self {
        Self {
            seed,
            steps,
            initial_faults,
            rng: SplitMix64::new(seed ^ 0x6c62_272e_07bb_0142),
            http_faults: HttpFaultConfig::default(),
            mocks: Vec::new(),
            next_mock_id: 0,
            http_stats: HttpStats::default(),
            trace_channels: BTreeSet::new(),
            trace_events: Vec::new(),
        }
    }

    fn record(&mut self, channel: &str, at_ms: u64, event: Value) {
        if (self.trace_channels.contains(channel) || self.trace_channels.contains("*"))
            && self.trace_events.len() < MAX_P2_TRACE_EVENTS
        {
            self.trace_events.push(json!({
                "channel": channel,
                "at_ms": at_ms,
                "event": event,
            }));
        }
    }

    fn chance_pct(&mut self, pct: u8) -> bool {
        pct > 0 && (self.rng.next_u64() % 100) < u64::from(pct)
    }

    fn handle_rpc(&mut self, clock: &VirtualClock, req: &Value) -> Value {
        let op = req.get("op").and_then(Value::as_str).unwrap_or("");
        let now_ms = clock.wall_now_ns() / 1_000_000;

        match op {
            "ping" => json!({
                "ok": true,
                "host": "spock-dst-wasm",
                "version": env!("CARGO_PKG_VERSION"),
                "mode": "wasi-p2",
                "seed": self.seed,
                "steps": self.steps,
                "faults": self.initial_faults,
            }),

            "time.now" => {
                let wall_ns = clock.wall_now_ns();
                let mono_ns = clock.mono_now_ns();
                json!({
                    "ok": true,
                    "wall_ns": wall_ns,
                    "wall_ms": wall_ns / 1_000_000,
                    "mono_ns": mono_ns,
                    "mono_ms": mono_ns / 1_000_000,
                    "warped_ms": clock.warped() / 1_000_000,
                })
            }

            "time.advance_ms" => {
                let ms = req.get("ms").and_then(Value::as_u64).unwrap_or(0);
                clock.advance_ms(ms);
                let wall_ms = clock.wall_now_ns() / 1_000_000;
                self.record("clock", wall_ms, json!({ "op": "advance_ms", "ms": ms }));
                json!({
                    "ok": true,
                    "wall_ms": wall_ms,
                    "mono_ms": clock.mono_now_ns() / 1_000_000,
                    "warped_ms": clock.warped() / 1_000_000,
                })
            }

            "time.jump_wall_ms" => {
                let delta_ms = req.get("delta_ms").and_then(Value::as_i64).unwrap_or(0);
                clock.jump_wall_ms(delta_ms);
                let wall_ms = clock.wall_now_ns() / 1_000_000;
                self.record(
                    "clock",
                    wall_ms,
                    json!({ "op": "jump_wall_ms", "delta_ms": delta_ms }),
                );
                json!({
                    "ok": true,
                    "wall_ms": wall_ms,
                    "mono_ms": clock.mono_now_ns() / 1_000_000,
                })
            }

            "faults.chaos" => {
                let intensity = req.get("intensity").and_then(Value::as_str).unwrap_or("medium");
                let domains: Vec<&str> = req
                    .get("domains")
                    .and_then(Value::as_array)
                    .map(|a| a.iter().filter_map(Value::as_str).collect())
                    .unwrap_or_else(|| vec!["http"]);
                if domains.is_empty()
                    || domains.contains(&"http")
                    || domains.contains(&"net")
                    || domains.contains(&"*")
                {
                    let (status_pct, drop_pct, disconnect_pct, delay_pct, dmin, dmax) =
                        match intensity {
                            "low" => (5u8, 3u8, 2u8, 15u8, 10u64, 80u64),
                            "high" => (30u8, 15u8, 15u8, 50u8, 50u64, 1000u64),
                            _ => (15u8, 8u8, 7u8, 30u8, 25u64, 250u64),
                        };
                    self.http_faults.status_pct = status_pct;
                    self.http_faults.status_codes = vec![429, 500, 502, 503];
                    self.http_faults.drop_pct = drop_pct;
                    self.http_faults.disconnect_pct = disconnect_pct;
                    self.http_faults.delay_pct = delay_pct;
                    self.http_faults.delay_min_ms = dmin;
                    self.http_faults.delay_max_ms = dmax;
                }
                self.record(
                    "faults",
                    now_ms,
                    json!({ "op": "chaos", "intensity": intensity, "domains": domains }),
                );
                json!({
                    "ok": true,
                    "intensity": intensity,
                    "http_faults": self.http_faults.to_json(),
                })
            }

            "faults.clear" => {
                self.http_faults.clear();
                self.record("faults", now_ms, json!({ "op": "clear" }));
                json!({ "ok": true })
            }

            "http.set_faults" => {
                if let Some(v) = req.get("status_pct").and_then(Value::as_u64) {
                    self.http_faults.status_pct = v.min(100) as u8;
                }
                if let Some(code) = req.get("status_code").and_then(Value::as_u64) {
                    self.http_faults.status_codes = vec![(code as u16).clamp(100, 599)];
                }
                if let Some(arr) = req.get("status_codes").and_then(Value::as_array) {
                    let codes: Vec<u16> = arr
                        .iter()
                        .filter_map(Value::as_u64)
                        .map(|c| (c as u16).clamp(100, 599))
                        .collect();
                    if !codes.is_empty() {
                        self.http_faults.status_codes = codes;
                    }
                }
                if let Some(v) = req.get("drop_pct").and_then(Value::as_u64) {
                    self.http_faults.drop_pct = v.min(100) as u8;
                }
                if let Some(v) = req.get("disconnect_pct").and_then(Value::as_u64) {
                    self.http_faults.disconnect_pct = v.min(100) as u8;
                }
                let explicit_delay_pct = req.get("delay_pct").and_then(Value::as_u64);
                if let Some(v) = explicit_delay_pct {
                    self.http_faults.delay_pct = v.min(100) as u8;
                }
                if let Some(ms) = req.get("delay_ms").and_then(Value::as_u64) {
                    let capped = ms.min(MAX_HTTP_DELAY_MS);
                    self.http_faults.delay_min_ms = capped;
                    self.http_faults.delay_max_ms = capped;
                    if explicit_delay_pct.is_none() && capped > 0 && self.http_faults.delay_pct == 0
                    {
                        self.http_faults.delay_pct = 100;
                    }
                }
                if let Some(ms) = req.get("delay_min_ms").and_then(Value::as_u64) {
                    self.http_faults.delay_min_ms = ms.min(MAX_HTTP_DELAY_MS);
                }
                if let Some(ms) = req.get("delay_max_ms").and_then(Value::as_u64) {
                    self.http_faults.delay_max_ms = ms.min(MAX_HTTP_DELAY_MS);
                }
                if self.http_faults.delay_max_ms < self.http_faults.delay_min_ms {
                    self.http_faults.delay_max_ms = self.http_faults.delay_min_ms;
                }
                if let Some(prefix_val) = req.get("url_prefix") {
                    self.http_faults.url_prefix = prefix_val.as_str().map(str::to_owned);
                }
                let cfg_json = self.http_faults.to_json();
                self.record(
                    "faults",
                    now_ms,
                    json!({ "op": "http.set_faults", "http_faults": cfg_json }),
                );
                json!({ "ok": true, "http_faults": cfg_json })
            }

            "http.mock" => {
                let clear = req.get("clear").and_then(Value::as_bool).unwrap_or(false);
                let prefix = req
                    .get("prefix")
                    .or_else(|| req.get("url_prefix"))
                    .or_else(|| req.get("url"))
                    .and_then(Value::as_str);

                if clear {
                    if let Some(p) = prefix {
                        self.mocks.retain(|m| m.prefix != p);
                    } else {
                        self.mocks.clear();
                        return json!({ "ok": true, "mocks_count": 0 });
                    }
                }

                let Some(prefix) = prefix else {
                    return json!({
                        "ok": false,
                        "error": "http.mock requires `prefix` (or `clear: true`)"
                    });
                };

                let method =
                    req.get("method").and_then(Value::as_str).map(|s| s.to_ascii_uppercase());
                let status =
                    req.get("status").and_then(Value::as_u64).unwrap_or(200).clamp(100, 599) as u16;
                let mut headers = BTreeMap::new();
                if let Some(obj) = req.get("headers").and_then(Value::as_object) {
                    for (k, v) in obj {
                        if let Some(s) = v.as_str() {
                            headers.insert(k.to_ascii_lowercase(), s.to_owned());
                        }
                    }
                }
                let body = if let Some(json_val) = req.get("json") {
                    headers
                        .entry("content-type".to_owned())
                        .or_insert_with(|| "application/json".to_owned());
                    serde_json::to_vec(json_val).unwrap_or_default()
                } else if let Some(s) = req.get("body").and_then(Value::as_str) {
                    headers
                        .entry("content-type".to_owned())
                        .or_insert_with(|| "text/plain; charset=utf-8".to_owned());
                    s.as_bytes().to_vec()
                } else {
                    Vec::new()
                };
                let delay_ms =
                    req.get("delay_ms").and_then(Value::as_u64).unwrap_or(0).min(MAX_HTTP_DELAY_MS);
                let remaining_times =
                    req.get("times").and_then(Value::as_u64).map(|n| n.min(u32::MAX as u64) as u32);

                if body.len() > MAX_P2_HTTP_BODY_BYTES {
                    return json!({
                        "ok": false,
                        "error": format!("http.mock body exceeds {MAX_P2_HTTP_BODY_BYTES}-byte limit"),
                    });
                }
                if self.mocks.len() >= MAX_P2_MOCKS {
                    return json!({
                        "ok": false,
                        "error": format!("http.mock limit exceeded (max {MAX_P2_MOCKS})"),
                    });
                }

                self.next_mock_id += 1;
                let id = self.next_mock_id;
                self.mocks.push(HttpMock {
                    id,
                    prefix: prefix.to_owned(),
                    method,
                    status,
                    headers,
                    body,
                    delay_ms,
                    remaining_times,
                });
                json!({ "ok": true, "id": id, "mocks_count": self.mocks.len() })
            }

            "http.clear_mocks" => {
                self.mocks.clear();
                json!({ "ok": true, "mocks_count": 0 })
            }

            "http.stats" => json!({
                "ok": true,
                "total": self.http_stats.total,
                "mocked": self.http_stats.mocked,
                "fault_status": self.http_stats.fault_status,
                "fault_dropped": self.http_stats.fault_dropped,
                "fault_disconnected": self.http_stats.fault_disconnected,
                "fault_delayed": self.http_stats.fault_delayed,
                "unmocked": self.http_stats.unmocked,
            }),

            "trace.enable" => {
                if let Some(arr) = req.get("channels").and_then(Value::as_array) {
                    for ch in arr.iter().filter_map(Value::as_str) {
                        self.trace_channels.insert(ch.to_owned());
                    }
                } else {
                    self.trace_channels.insert("*".to_owned());
                }
                json!({ "ok": true })
            }

            "trace.disable" => {
                self.trace_channels.clear();
                json!({ "ok": true })
            }

            "trace.read" => {
                let filter = req.get("channel").and_then(Value::as_str);
                let clear = req.get("clear").and_then(Value::as_bool).unwrap_or(false);
                let events: Vec<Value> = self
                    .trace_events
                    .iter()
                    .filter(|e| {
                        filter.is_none_or(|ch| e.get("channel").and_then(Value::as_str) == Some(ch))
                    })
                    .cloned()
                    .collect();
                if clear {
                    if let Some(ch) = filter {
                        self.trace_events
                            .retain(|e| e.get("channel").and_then(Value::as_str) != Some(ch));
                    } else {
                        self.trace_events.clear();
                    }
                }
                json!({ "ok": true, "events": events })
            }

            _ => json!({ "ok": false, "error": format!("unknown ctl op: {op}") }),
        }
    }

    fn plan_outbound(
        &mut self,
        clock: &VirtualClock,
        method: &str,
        url: &str,
        body_len: usize,
    ) -> OutboundDecision {
        self.http_stats.total += 1;
        let now_ms = clock.wall_now_ns() / 1_000_000;
        let method_upper = method.to_ascii_uppercase();

        // 1. Evaluate injected HTTP faults when URL matches filter.
        let mut delay_ms = 0u64;
        if self.http_faults.matches_url(url) {
            if self.chance_pct(self.http_faults.drop_pct) {
                self.http_stats.fault_dropped += 1;
                self.record(
                    "faults",
                    now_ms,
                    json!({ "op": "http.drop", "method": method_upper, "url": url }),
                );
                self.record(
                    "requests",
                    now_ms,
                    json!({
                        "method": method_upper,
                        "url": url,
                        "body_bytes": body_len,
                        "outcome": "dropped",
                        "fault": "drop",
                    }),
                );
                return OutboundDecision::Error { code: ErrorCode::ConnectionTimeout, delay_ms: 0 };
            }

            if self.chance_pct(self.http_faults.disconnect_pct) {
                self.http_stats.fault_disconnected += 1;
                self.record(
                    "faults",
                    now_ms,
                    json!({ "op": "http.disconnect", "method": method_upper, "url": url }),
                );
                self.record(
                    "requests",
                    now_ms,
                    json!({
                        "method": method_upper,
                        "url": url,
                        "body_bytes": body_len,
                        "outcome": "disconnected",
                        "fault": "disconnect",
                    }),
                );
                return OutboundDecision::Error {
                    code: ErrorCode::ConnectionTerminated,
                    delay_ms: 0,
                };
            }

            if self.http_faults.delay_max_ms > 0 && self.chance_pct(self.http_faults.delay_pct) {
                let span =
                    self.http_faults.delay_max_ms.saturating_sub(self.http_faults.delay_min_ms);
                delay_ms = if span == 0 {
                    self.http_faults.delay_min_ms
                } else if let Some(modulus) = span.checked_add(1) {
                    self.http_faults.delay_min_ms.saturating_add(self.rng.next_u64() % modulus)
                } else {
                    self.http_faults.delay_min_ms.saturating_add(self.rng.next_u64())
                };
                self.http_stats.fault_delayed += 1;
                self.record(
                    "faults",
                    now_ms,
                    json!({
                        "op": "http.delay",
                        "method": method_upper,
                        "url": url,
                        "delay_ms": delay_ms,
                    }),
                );
            }

            if self.chance_pct(self.http_faults.status_pct) {
                let codes = &self.http_faults.status_codes;
                let status = if codes.is_empty() {
                    503
                } else {
                    codes[(self.rng.next_u64() as usize) % codes.len()]
                };
                self.http_stats.fault_status += 1;
                self.record(
                    "faults",
                    now_ms,
                    json!({
                        "op": "http.status",
                        "method": method_upper,
                        "url": url,
                        "status": status,
                        "delay_ms": delay_ms,
                    }),
                );
                self.record(
                    "requests",
                    now_ms,
                    json!({
                        "method": method_upper,
                        "url": url,
                        "body_bytes": body_len,
                        "outcome": "fault_status",
                        "status": status,
                        "delay_ms": delay_ms,
                        "fault": "status",
                    }),
                );
                let mut headers = BTreeMap::new();
                headers.insert("content-type".to_owned(), "application/json".to_owned());
                headers.insert("x-spock-fault".to_owned(), "status".to_owned());
                let body = serde_json::to_vec(&json!({
                    "error": "injected_http_fault",
                    "status": status,
                    "url": url,
                }))
                .unwrap_or_default();
                return OutboundDecision::Response { status, headers, body, delay_ms };
            }
        }

        // 2. Match against registered programmable mocks (longest prefix wins;
        //    among equal-length prefixes, prefer finite-`times` mocks, then newest).
        let best_idx = self
            .mocks
            .iter()
            .enumerate()
            .filter(|(_, m)| {
                m.remaining_times != Some(0)
                    && url.starts_with(&m.prefix)
                    && m.method.as_deref().is_none_or(|mm| mm == method_upper)
            })
            .max_by_key(|(_, m)| {
                let finite_priority = if m.remaining_times.is_some() { 1u8 } else { 0u8 };
                (m.prefix.len(), finite_priority, m.id)
            })
            .map(|(idx, _)| idx);

        if let Some(idx) = best_idx {
            let mock = &mut self.mocks[idx];
            if let Some(rem) = &mut mock.remaining_times {
                *rem = rem.saturating_sub(1);
            }
            let status = mock.status;
            let headers = mock.headers.clone();
            let body = mock.body.clone();
            let total_delay = delay_ms.saturating_add(mock.delay_ms);
            self.http_stats.mocked += 1;
            self.record(
                "requests",
                now_ms,
                json!({
                    "method": method_upper,
                    "url": url,
                    "body_bytes": body_len,
                    "outcome": "mocked",
                    "status": status,
                    "delay_ms": total_delay,
                }),
            );
            return OutboundDecision::Response { status, headers, body, delay_ms: total_delay };
        }

        // 3. No mock registered — NEVER hit the real internet!
        self.http_stats.unmocked += 1;
        self.record(
            "requests",
            now_ms,
            json!({
                "method": method_upper,
                "url": url,
                "body_bytes": body_len,
                "outcome": "unmocked",
                "status": 502,
                "delay_ms": delay_ms,
            }),
        );
        let mut headers = BTreeMap::new();
        headers.insert("content-type".to_owned(), "application/json".to_owned());
        headers.insert("x-spock-unmocked".to_owned(), "1".to_owned());
        let body = serde_json::to_vec(&json!({
            "error": "spock_dst_unmocked_url",
            "url": url,
            "hint": "register an in-memory mock via `http.mock` on http://spock.ctl/rpc",
        }))
        .unwrap_or_default();
        OutboundDecision::Response { status: 502, headers, body, delay_ms }
    }
}

fn build_hyper_response(
    status: u16,
    headers: &BTreeMap<String, String>,
    body: Vec<u8>,
) -> Result<hyper::Response<HyperIncomingBody>, ErrorCode> {
    let mut builder = hyper::Response::builder().status(status);
    for (k, v) in headers {
        builder = builder.header(k.as_str(), v.as_str());
    }
    let incoming_body: HyperIncomingBody =
        Full::new(Bytes::from(body)).map_err(|never: Infallible| match never {}).boxed();
    builder.body(incoming_body).map_err(|e| ErrorCode::InternalError(Some(e.to_string())))
}

// ---------------------------------------------------------------------------
// Store State + WASI / WASI-HTTP / Virtual Monotonic Clock Traits
// ---------------------------------------------------------------------------

struct P2State {
    wasi: WasiCtx,
    http: WasiHttpCtx,
    table: ResourceTable,
    clock: VirtualClock,
    ctl: Arc<Mutex<P2ControlPlane>>,
    limits: StoreLimits,
    tasks: SeedTaskTracker,
}

impl WasiView for P2State {
    fn table(&mut self) -> &mut ResourceTable {
        &mut self.table
    }

    fn ctx(&mut self) -> &mut WasiCtx {
        &mut self.wasi
    }
}

impl monotonic_clock::Host for P2State {
    fn now(&mut self) -> anyhow::Result<WasiInstant> {
        Ok(self.clock.mono_now_ns())
    }

    fn resolution(&mut self) -> anyhow::Result<WasiDuration> {
        Ok(1_000)
    }

    fn subscribe_instant(&mut self, when: WasiInstant) -> anyhow::Result<Resource<Pollable>> {
        let res =
            self.table.push(VirtualDeadline { clock: self.clock.clone(), target_ns: when })?;
        subscribe(&mut self.table, res)
    }

    fn subscribe_duration(&mut self, duration: WasiDuration) -> anyhow::Result<Resource<Pollable>> {
        let target_ns = self.clock.mono_now_ns().saturating_add(duration);
        self.subscribe_instant(target_ns)
    }
}

async fn collect_bounded_outgoing_body(
    mut body: HyperOutgoingBody,
    limit: usize,
) -> Result<Vec<u8>, ErrorCode> {
    let mut out = Vec::new();
    while let Some(frame_res) = body.frame().await {
        let frame = match frame_res {
            Ok(f) => f,
            Err(_) => return Err(ErrorCode::HttpRequestBodySize(None)),
        };
        if let Ok(data) = frame.into_data() {
            if out.len().saturating_add(data.len()) > limit {
                return Err(ErrorCode::HttpRequestBodySize(Some(limit as u64)));
            }
            out.extend_from_slice(&data);
        }
    }
    Ok(out)
}

impl WasiHttpView for P2State {
    fn table(&mut self) -> &mut ResourceTable {
        &mut self.table
    }

    fn ctx(&mut self) -> &mut WasiHttpCtx {
        &mut self.http
    }

    fn send_request(
        &mut self,
        request: hyper::Request<HyperOutgoingBody>,
        config: OutgoingRequestConfig,
    ) -> HttpResult<HostFutureIncomingResponse> {
        let ctl = self.ctl.clone();
        let clock = self.clock.clone();
        let between_bytes_timeout = config.between_bytes_timeout;

        let handle = wasmtime_wasi::runtime::spawn(async move {
            let method = request.method().as_str().to_owned();
            let uri = request.uri().clone();
            let host = uri.host().unwrap_or("").to_ascii_lowercase();
            let url = uri.to_string();

            let body_bytes =
                match collect_bounded_outgoing_body(request.into_body(), MAX_P2_HTTP_BODY_BYTES)
                    .await
                {
                    Ok(b) => b,
                    Err(code) => return Ok(Err(code)),
                };

            // Control plane RPC: `http://spock.ctl/rpc`
            if host == "spock.ctl" {
                let req_val: Value = match serde_json::from_slice(&body_bytes) {
                    Ok(v) => v,
                    Err(e) => {
                        let resp_body = serde_json::to_vec(&json!({
                            "ok": false,
                            "error": format!("invalid json body: {e}"),
                        }))
                        .unwrap_or_default();
                        let mut headers = BTreeMap::new();
                        headers.insert("content-type".to_owned(), "application/json".to_owned());
                        let resp = build_hyper_response(200, &headers, resp_body);
                        return Ok(resp.map(|r| IncomingResponse {
                            resp: r,
                            worker: None,
                            between_bytes_timeout,
                        }));
                    }
                };
                let reply = {
                    let mut guard = ctl.lock().expect("p2 ctl lock");
                    guard.handle_rpc(&clock, &req_val)
                };
                let resp_body = serde_json::to_vec(&reply).unwrap_or_default();
                let mut headers = BTreeMap::new();
                headers.insert("content-type".to_owned(), "application/json".to_owned());
                let resp = build_hyper_response(200, &headers, resp_body);
                return Ok(resp.map(|r| IncomingResponse {
                    resp: r,
                    worker: None,
                    between_bytes_timeout,
                }));
            }

            // All other outbound URLs: hermetic fault injection + mock registry (zero real network).
            let decision = {
                let mut guard = ctl.lock().expect("p2 ctl lock");
                guard.plan_outbound(&clock, &method, &url, body_bytes.len())
            };

            match decision {
                OutboundDecision::Error { code, delay_ms } => {
                    if delay_ms > 0 {
                        clock.sleep_ms(delay_ms).await;
                    }
                    Ok(Err(code))
                }
                OutboundDecision::Response { status, headers, body, delay_ms } => {
                    if delay_ms > 0 {
                        clock.sleep_ms(delay_ms).await;
                    }
                    let resp = build_hyper_response(status, &headers, body);
                    Ok(resp.map(|r| IncomingResponse {
                        resp: r,
                        worker: None,
                        between_bytes_timeout,
                    }))
                }
            }
        });

        self.tasks.track(handle.abort_handle());
        Ok(HostFutureIncomingResponse::pending(handle))
    }
}

// ---------------------------------------------------------------------------
// Component Runner (`wasi:http/incoming-handler` + `wasi:cli/run`)
// ---------------------------------------------------------------------------

enum ComponentEntry {
    /// Exports BOTH `wasi:cli/run` AND `wasi:http/incoming-handler` (e.g. StarlingMonkey
    /// `starling.wasm`). When CLI args are passed (e.g. `sim.js`), `wasi:cli/run` evaluates
    /// that script first, then `wasi:http/incoming-handler` dispatches the async event loop.
    Dual { instance_pre: InstancePre<P2State>, command: CommandIndices, proxy: ProxyIndices },
    /// Exports only `wasi:http/incoming-handler`.
    HttpProxy(ProxyPre<P2State>),
    /// Pure CLI component exporting `wasi:cli/run`.
    CliCommand(CommandPre<P2State>),
}

enum ProxyOutcome {
    Exit(i32),
    /// HTTP 500 with an empty response body (StarlingMonkey plain CLI script without a `fetch` handler).
    EmptyHttp500,
}

/// Apply StarlingMonkey's no-fetch-handler exit-code-0 rewrite ONLY for `ComponentEntry::Dual`
/// when `invoke_http_proxy` returned HTTP 500 with an empty response body, `!extra_args.is_empty()`,
/// and no JS error appeared in `stderr`. Never rewrites `CliCommand` `proc_exit(2)` or inspects `stdout`.
fn resolve_p2_exit_code(
    exit_code: i32,
    dual_empty_500_with_args: bool,
    raw_stderr: String,
) -> (i32, String) {
    if !dual_empty_500_with_args {
        return (exit_code, raw_stderr);
    }
    let has_js_error = raw_stderr.contains("Exception while evaluating top-level script")
        || raw_stderr.contains("Error while running request handler");
    if has_js_error {
        return (1, raw_stderr);
    }
    let filtered_stderr = raw_stderr
        .lines()
        .filter(|l| !l.contains("no fetch-event handler triggered"))
        .collect::<Vec<_>>()
        .join("\n");
    (0, filtered_stderr)
}

pub struct ComponentRunner {
    engine: Engine,
    entry: ComponentEntry,
    rt: tokio::runtime::Runtime,
    preopen_dirs: Vec<(PathBuf, String)>,
}

impl ComponentRunner {
    pub fn open(
        wasm_path: &Path,
        preopen_dirs: Vec<(PathBuf, String)>,
        allow_cwasm_env: bool,
    ) -> Result<(Self, bool)> {
        let config = build_p2_config();
        let engine = Engine::new(&config)?;

        let mut linker: Linker<P2State> = Linker::new(&engine);
        linker.allow_shadowing(true);
        wasmtime_wasi::add_to_linker_async(&mut linker)?;
        wasmtime_wasi_http::add_only_http_to_linker_async(&mut linker)?;
        // Override `wasi:clocks/monotonic-clock` with our deterministic time-warping clock.
        fn as_monotonic_host(state: &mut P2State) -> &mut P2State {
            state
        }
        monotonic_clock::add_to_linker_get_host(&mut linker, as_monotonic_host)?;

        let (component, cache_hit) =
            load_or_compile_component(&engine, wasm_path, allow_cwasm_env)?;
        let instance_pre = linker.instantiate_pre(&component)?;
        let has_proxy = ProxyIndices::new(&component).ok();
        let has_cmd = CommandIndices::new(&component).ok();
        let entry = match (has_cmd, has_proxy) {
            (Some(command), Some(proxy)) => ComponentEntry::Dual { instance_pre, command, proxy },
            (None, Some(_)) => ComponentEntry::HttpProxy(ProxyPre::new(instance_pre)?),
            (Some(_), None) => ComponentEntry::CliCommand(CommandPre::new(instance_pre)?),
            (None, None) => anyhow::bail!(
                "WASI P2 component exports neither `wasi:http/incoming-handler` nor `wasi:cli/run`"
            ),
        };

        let rt = tokio::runtime::Builder::new_current_thread().enable_time().build()?;
        Ok((Self { engine, entry, rt, preopen_dirs }, cache_hit))
    }

    pub fn run_seed(
        &mut self,
        seed: u64,
        steps: u64,
        faults: &BTreeMap<String, Value>,
        extra_args: &[String],
    ) -> Result<RunOutput> {
        let stdout_pipe = MemoryOutputPipe::new(4 * 1024 * 1024);
        let stderr_pipe = MemoryOutputPipe::new(1024 * 1024);
        let rng_bytes = Arc::new(AtomicU64::new(0));
        let tasks = SeedTaskTracker::default();
        let _abort_guard = AbortTasksOnDrop { tracker: tasks.clone() };
        let vclock = VirtualClock::with_tasks(tasks.clone());

        let mut args = Vec::with_capacity(1 + extra_args.len());
        args.push("spock-dst-wasm".to_owned());
        args.extend(extra_args.iter().cloned());

        let faults_json = serde_json::to_string(faults).unwrap_or_else(|_| "{}".to_owned());

        let mut builder = WasiCtxBuilder::new();
        builder
            .args(&args)
            .env("SPOCK_SEED", seed.to_string())
            .env("SPOCK_STEPS", steps.to_string())
            .env("SPOCK_FAULTS", &faults_json)
            .stdout(stdout_pipe.clone())
            .stderr(stderr_pipe.clone())
            .secure_random(DetRng {
                inner: SplitMix64::new(seed),
                bytes_emitted: rng_bytes.clone(),
            })
            .insecure_random(DetRng {
                inner: SplitMix64::new(seed.wrapping_add(1)),
                bytes_emitted: rng_bytes.clone(),
            })
            .insecure_random_seed(
                u128::from(seed) | (u128::from(seed ^ 0x517c_c1b7_2722_0a95) << 64),
            )
            .wall_clock(vclock.clone())
            .monotonic_clock(vclock.clone());

        for (host_dir, guest_dir) in &self.preopen_dirs {
            let guest = guest_dir.trim_start_matches('/');
            let guest = if guest.is_empty() { "." } else { guest };
            builder.preopened_dir(host_dir, guest, DirPerms::READ, FilePerms::READ)?;
        }

        let ctl = Arc::new(Mutex::new(P2ControlPlane::new(seed, steps, faults.clone())));

        let state = P2State {
            wasi: builder.build(),
            http: WasiHttpCtx::new(),
            table: ResourceTable::new(),
            clock: vclock.clone(),
            ctl,
            limits: build_store_limits(),
            tasks: tasks.clone(),
        };

        let mut store = Store::new(&self.engine, state);
        store.limiter(|s| &mut s.limits);
        store.set_fuel(DEFAULT_FUEL_LIMIT)?;

        let run_res: Result<(i32, bool)> = match &self.entry {
            ComponentEntry::CliCommand(cmd_pre) => self.rt.block_on(async {
                let command = cmd_pre.instantiate_async(&mut store).await?;
                let code = match command.wasi_cli_run().call_run(&mut store).await {
                    Ok(Ok(())) => 0,
                    Ok(Err(())) => 1,
                    Err(err) => {
                        if let Some(exit) = err.downcast_ref::<I32Exit>() {
                            exit.0
                        } else {
                            return Err(err);
                        }
                    }
                };
                Ok((code, false))
            }),

            ComponentEntry::Dual { instance_pre, command, proxy } => self.rt.block_on(async {
                let instance = instance_pre.instantiate_async(&mut store).await?;
                if !extra_args.is_empty() {
                    let cmd = command.load(&mut store, &instance)?;
                    match cmd.wasi_cli_run().call_run(&mut store).await {
                        Ok(Ok(())) => {}
                        Ok(Err(())) => return Ok((1, false)),
                        Err(err) => {
                            if let Some(exit) = err.downcast_ref::<I32Exit>() {
                                if exit.0 != 0 {
                                    return Ok((exit.0, false));
                                }
                            } else {
                                return Err(err);
                            }
                        }
                    }
                }
                let proxy = proxy.load(&mut store, &instance)?;
                match invoke_http_proxy(&mut store, &proxy, seed, steps, faults, &faults_json)
                    .await?
                {
                    ProxyOutcome::Exit(code) => Ok((code, false)),
                    ProxyOutcome::EmptyHttp500 => Ok((1, !extra_args.is_empty())),
                }
            }),

            ComponentEntry::HttpProxy(proxy_pre) => self.rt.block_on(async {
                let proxy = proxy_pre.instantiate_async(&mut store).await?;
                let code =
                    match invoke_http_proxy(&mut store, &proxy, seed, steps, faults, &faults_json)
                        .await?
                    {
                        ProxyOutcome::Exit(0) => 0,
                        ProxyOutcome::Exit(_) | ProxyOutcome::EmptyHttp500 => 1,
                    };
                Ok((code, false))
            }),
        };

        // Abort all spawned warp-tick and outbound HTTP tasks before returning and flush cancellation.
        tasks.abort_all();
        self.rt.block_on(tokio::task::yield_now());

        let (raw_exit_code, dual_empty_500_with_args) = run_res?;

        let fuel_used = DEFAULT_FUEL_LIMIT.saturating_sub(store.get_fuel().unwrap_or(0));
        let raw_bytes = stdout_pipe.contents();
        let raw_stdout = String::from_utf8_lossy(&raw_bytes);
        // StarlingMonkey's `console.log` prepends `"Log: "` to each line; strip it for JSONL lines.
        let mut stdout = String::with_capacity(raw_stdout.len());
        for line in raw_stdout.lines() {
            if let Some(rest) = line.strip_prefix("Log: ")
                && rest.starts_with('{')
            {
                stdout.push_str(rest);
            } else {
                stdout.push_str(line);
            }
            stdout.push('\n');
        }
        let raw_stderr = String::from_utf8_lossy(&stderr_pipe.contents()).into_owned();
        let (exit_code, stderr) =
            resolve_p2_exit_code(raw_exit_code, dual_empty_500_with_args, raw_stderr);

        Ok(RunOutput {
            stdout,
            stderr,
            exit_code,
            warped_ns: vclock.warped(),
            random_bytes: rng_bytes.load(Ordering::Relaxed),
            fuel_used,
            used_snapshot: false,
        })
    }
}

async fn invoke_http_proxy(
    store: &mut Store<P2State>,
    proxy: &Proxy,
    seed: u64,
    steps: u64,
    faults: &BTreeMap<String, Value>,
    faults_json: &str,
) -> Result<ProxyOutcome> {
    let payload = serde_json::to_vec(&json!({
        "seed": seed,
        "steps": steps,
        "faults": faults,
    }))
    .unwrap_or_default();
    let req = hyper::Request::builder()
        .method("POST")
        .uri(format!("http://spock.local/__spock_dst?seed={seed}&steps={steps}"))
        .header("host", "spock.local")
        .header("content-type", "application/json")
        .header("x-spock-seed", seed.to_string())
        .header("x-spock-steps", steps.to_string())
        .header("x-spock-faults", faults_json)
        .body(
            Full::new(Bytes::from(payload))
                .map_err(|never: Infallible| -> hyper::Error { match never {} }),
        )?;
    let (tx, mut rx) = oneshot::channel();
    let incoming_req = store.data_mut().new_incoming_request(Scheme::Http, req)?;
    let outparam = store.data_mut().new_response_outparam(tx)?;

    let call_res =
        proxy.wasi_http_incoming_handler().call_handle(&mut *store, incoming_req, outparam).await;

    match call_res {
        Ok(()) => match rx.try_recv() {
            Ok(Ok(resp)) => {
                let status = resp.status().as_u16();
                if status < 400 {
                    Ok(ProxyOutcome::Exit(0))
                } else if status == 500 {
                    // Check whether the 500 response body is empty (without unbounded buffering).
                    let body_is_empty =
                        match collect_bounded_outgoing_body(resp.into_body(), 1).await {
                            Ok(b) => b.is_empty(),
                            Err(_) => false,
                        };
                    if body_is_empty {
                        Ok(ProxyOutcome::EmptyHttp500)
                    } else {
                        Ok(ProxyOutcome::Exit(1))
                    }
                } else {
                    Ok(ProxyOutcome::Exit(1))
                }
            }
            Ok(Err(_)) => Ok(ProxyOutcome::Exit(1)),
            Err(_) => Ok(ProxyOutcome::Exit(0)),
        },
        Err(err) => {
            if let Some(exit) = err.downcast_ref::<I32Exit>() {
                Ok(ProxyOutcome::Exit(exit.0))
            } else {
                Err(err)
            }
        }
    }
}

/// Pre-compile a WASI Preview 2 component into a serialized `.cwasm` artifact for R2 distribution.
pub fn precompile_component(wasm_path: &Path, out_path: &Path) -> Result<usize> {
    let config = build_p2_config();
    let engine = Engine::new(&config)?;
    let comp = Component::from_file(&engine, wasm_path)
        .with_context(|| format!("failed to compile component {}", wasm_path.display()))?;
    let bytes = comp.serialize()?;
    if let Some(parent) = out_path.parent() {
        let _ = fs::create_dir_all(parent);
    }
    fs::write(out_path, &bytes)
        .with_context(|| format!("failed writing {}", out_path.display()))?;
    Ok(bytes.len())
}

fn load_or_compile_component(
    engine: &Engine,
    wasm_path: &Path,
    allow_cwasm_env: bool,
) -> Result<(Component, bool)> {
    let wasm_bytes =
        fs::read(wasm_path).with_context(|| format!("failed to read {}", wasm_path.display()))?;

    if let Some(cwasm_path) = resolve_cwasm_env_file(&wasm_bytes, allow_cwasm_env) {
        // SAFETY: `.cwasm` was explicitly provided via `SPOCK_CWASM_FILE` and verified against
        // target module identity (`default_wasm` or `SPOCK_CWASM_SHA256`).
        if let Ok(comp) = unsafe { Component::deserialize_file(engine, &cwasm_path) } {
            return Ok((comp, true));
        }
    }

    let key = cwasm_cache_key(engine, &wasm_bytes, P2_CWASM_CONFIG_TAG);
    let cache_dir = secure_cwasm_cache_dir();

    if let Some(ref dir) = cache_dir {
        let cache_file = dir.join(format!("{key}.cwasm"));
        if is_secure_cwasm_file(&cache_file) {
            // SAFETY: cache dir is verified per-user 0o700 non-symlink owned by euid, and file is
            // keyed by SHA-256 of component bytes, engine config, target, and wasmtime compat hash.
            if let Ok(comp) = unsafe { Component::deserialize_file(engine, &cache_file) } {
                return Ok((comp, true));
            }
        }
    }

    let comp = Component::new(engine, &wasm_bytes)
        .with_context(|| format!("failed to compile component {}", wasm_path.display()))?;
    if let Some(ref dir) = cache_dir
        && let Ok(bytes) = comp.serialize()
    {
        let _ = write_cwasm_cache_atomic(dir, &key, &bytes);
    }
    Ok((comp, false))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn virtual_clock_advance_and_wall_jump() {
        let clock = VirtualClock::new();
        let w0 = clock.wall_now_ns();
        let m0 = clock.mono_now_ns();

        clock.advance_ms(5_000);
        assert_eq!(clock.mono_now_ns(), m0 + 5_000_000_000);
        assert_eq!(clock.wall_now_ns(), w0 + 5_000_000_000);
        assert_eq!(clock.warped(), 5_000_000_000);

        // Negative wall jump affects ONLY wall clock, never monotonic clock.
        clock.jump_wall_ms(-2_000);
        assert_eq!(clock.mono_now_ns(), m0 + 5_000_000_000);
        assert_eq!(clock.wall_now_ns(), w0 + 3_000_000_000);

        clock.advance_ms(5_000);
        assert_eq!(clock.mono_now_ns(), m0 + 10_000_000_000);
        assert_eq!(clock.warped(), 10_000_000_000);
    }

    #[test]
    fn virtual_clock_timers_warp_in_order() {
        let rt = tokio::runtime::Builder::new_current_thread().enable_time().build().unwrap();
        let clock = VirtualClock::new();
        let start_mono = clock.mono_now_ns();

        let order = rt.block_on(async {
            let log = Arc::new(Mutex::new(Vec::<(&'static str, u64)>::new()));

            let c1 = clock.clone();
            let l1 = log.clone();
            let t1 = tokio::spawn(async move {
                c1.sleep_ms(5_000).await;
                l1.lock().unwrap().push(("slow", (c1.mono_now_ns() - start_mono) / 1_000_000));
            });

            let c2 = clock.clone();
            let l2 = log.clone();
            let t2 = tokio::spawn(async move {
                c2.sleep_ms(1_000).await;
                l2.lock().unwrap().push(("fast", (c2.mono_now_ns() - start_mono) / 1_000_000));
            });

            t1.await.unwrap();
            t2.await.unwrap();
            log.lock().unwrap().clone()
        });

        assert_eq!(order, vec![("fast", 1_000), ("slow", 5_000)]);
        assert_eq!(clock.warped(), 5_000_000_000);
    }

    #[test]
    fn ctl_rpc_mock_faults_and_trace() {
        let clock = VirtualClock::new();
        let mut ctl = P2ControlPlane::new(42, 25, BTreeMap::new());

        let pong = ctl.handle_rpc(&clock, &json!({ "op": "ping" }));
        assert_eq!(pong["ok"], true);
        assert_eq!(pong["seed"], 42);
        assert_eq!(pong["steps"], 25);

        assert_eq!(
            ctl.handle_rpc(
                &clock,
                &json!({ "op": "trace.enable", "channels": ["requests", "faults", "clock"] })
            )["ok"],
            true
        );

        assert_eq!(
            ctl.handle_rpc(
                &clock,
                &json!({
                    "op": "http.mock",
                    "prefix": "https://api.example/v1/items",
                    "method": "POST",
                    "status": 201,
                    "json": { "created": true },
                    "times": 1,
                })
            )["ok"],
            true
        );

        // First matching request hits the one-shot mock.
        match ctl.plan_outbound(&clock, "POST", "https://api.example/v1/items?x=1", 12) {
            OutboundDecision::Response { status, body, .. } => {
                assert_eq!(status, 201);
                let parsed: Value = serde_json::from_slice(&body).unwrap();
                assert_eq!(parsed["created"], true);
            }
            OutboundDecision::Error { .. } => panic!("expected mocked response"),
        }

        // Second request after one-shot mock expires gets deterministic unmocked 502 (never real net).
        match ctl.plan_outbound(&clock, "POST", "https://api.example/v1/items?x=2", 12) {
            OutboundDecision::Response { status, .. } => assert_eq!(status, 502),
            OutboundDecision::Error { .. } => panic!("expected unmocked 502"),
        }

        // 100% status fault overrides everything.
        assert_eq!(
            ctl.handle_rpc(
                &clock,
                &json!({
                    "op": "http.set_faults",
                    "status_pct": 100,
                    "status_code": 503,
                })
            )["ok"],
            true
        );
        match ctl.plan_outbound(&clock, "GET", "https://api.example/v1/health", 0) {
            OutboundDecision::Response { status, .. } => assert_eq!(status, 503),
            OutboundDecision::Error { .. } => panic!("expected 503 status fault"),
        }

        // Clear faults & verify trace events were recorded.
        assert_eq!(ctl.handle_rpc(&clock, &json!({ "op": "faults.clear" }))["ok"], true);
        let reqs = ctl.handle_rpc(&clock, &json!({ "op": "trace.read", "channel": "requests" }));
        assert_eq!(reqs["events"].as_array().unwrap().len(), 3);
    }

    #[test]
    fn p2_component_detection_and_cwasm_precompile_roundtrip() {
        let dir = std::env::temp_dir()
            .join(format!("spock-dst-wasm-p2-cwasm-test-{}", std::process::id()));
        let _ = fs::create_dir_all(&dir);
        let core_path = dir.join("core.wasm");
        let comp_path = dir.join("empty.component.wasm");
        let cwasm_path = dir.join("empty.component.cwasm");

        // Core WASM module header: \0asm \x01\0\0\0
        fs::write(&core_path, [0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00]).unwrap();
        assert!(!is_wasm_component(&core_path));

        // Empty valid WASI P2 Component binary: \0asm \x0d\x00\x01\x00
        fs::write(&comp_path, [0x00, 0x61, 0x73, 0x6d, 0x0d, 0x00, 0x01, 0x00]).unwrap();
        assert!(is_wasm_component(&comp_path));

        let size = precompile_component(&comp_path, &cwasm_path).expect("precompile_component");
        assert!(size > 0);
        assert!(cwasm_path.is_file());

        // Deserialize the precompiled P2 component `.cwasm` exactly as `SPOCK_CWASM_FILE` does.
        let cfg = build_p2_config();
        let engine = Engine::new(&cfg).unwrap();
        let _loaded = unsafe { Component::deserialize_file(&engine, &cwasm_path) }
            .expect("deserialize precompiled P2 component .cwasm");

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn r3_dst_09_delay_span_overflow_and_cap_do_not_panic() {
        let clock = VirtualClock::new();
        let mut ctl = P2ControlPlane::new(99, 10, BTreeMap::new());

        // Setting extreme delay_max_ms via RPC is capped to MAX_HTTP_DELAY_MS.
        let r = ctl.handle_rpc(
            &clock,
            &json!({
                "op": "http.set_faults",
                "delay_pct": 100,
                "delay_min_ms": 0,
                "delay_max_ms": u64::MAX,
            }),
        );
        assert_eq!(r["ok"], true);
        assert_eq!(ctl.http_faults.delay_max_ms, MAX_HTTP_DELAY_MS);

        // Even if struct fields are directly set to 0..=u64::MAX, span + 1 never overflows/panics.
        ctl.http_faults.delay_min_ms = 0;
        ctl.http_faults.delay_max_ms = u64::MAX;
        match ctl.plan_outbound(&clock, "GET", "https://example.test/a", 0) {
            OutboundDecision::Response { status, .. } => assert_eq!(status, 502),
            OutboundDecision::Error { .. } => panic!("unexpected error"),
        }
    }

    #[test]
    fn r3_dst_11_starling_rewrite_restricted_to_dual_empty_500_with_args() {
        // CliCommand proc_exit(2) must NEVER be rewritten to 0.
        let (code, err) = resolve_p2_exit_code(2, false, "some error".to_owned());
        assert_eq!(code, 2);
        assert_eq!(err, "some error");

        // Dual empty HTTP 500 with extra_args and no JS error -> clean exit 0, filtering notice from stderr.
        let (code, err) =
            resolve_p2_exit_code(1, true, "no fetch-event handler triggered\n".to_owned());
        assert_eq!(code, 0);
        assert_eq!(err, "");

        // Dual empty HTTP 500 with JS exception in stderr -> stays exit 1.
        let (code, err) = resolve_p2_exit_code(
            1,
            true,
            "Exception while evaluating top-level script\nno fetch-event handler triggered"
                .to_owned(),
        );
        assert_eq!(code, 1);
        assert!(err.contains("Exception while evaluating top-level script"));
    }

    #[test]
    fn r3_dst_12_virtual_clock_saturates_without_wraparound() {
        let clock = VirtualClock::new();
        clock.advance_ns(u64::MAX);
        assert_eq!(clock.mono_now_ns(), u64::MAX);
        assert_eq!(clock.warped(), u64::MAX);
        clock.advance_ns(12345);
        assert_eq!(clock.mono_now_ns(), u64::MAX);

        clock.jump_wall_ms(i64::MAX);
        assert_eq!(clock.wall_offset_ns.load(Ordering::Relaxed), i64::MAX);
        clock.jump_wall_ms(i64::MAX);
        assert_eq!(clock.wall_offset_ns.load(Ordering::Relaxed), i64::MAX);
    }

    #[test]
    fn r3_dst_10_seed_task_tracker_aborts_pending_tasks() {
        let rt = tokio::runtime::Builder::new_current_thread().enable_time().build().unwrap();
        let tracker = SeedTaskTracker::default();
        let completed = Arc::new(std::sync::atomic::AtomicBool::new(false));
        let completed_clone = completed.clone();

        rt.block_on(async {
            let h = tokio::spawn(async move {
                tokio::time::sleep(Duration::from_secs(60)).await;
                completed_clone.store(true, Ordering::SeqCst);
            });
            tracker.track(h.abort_handle());
            tracker.abort_all();
            let res = h.await;
            assert!(res.is_err() && res.unwrap_err().is_cancelled());
        });
        assert!(!completed.load(Ordering::SeqCst));
    }
}
