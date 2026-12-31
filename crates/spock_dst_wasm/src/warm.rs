//! Warm-Interpreter Snapshot Loop (`/dev/spock_seed`) for large unmodified WASI interpreters
//! (Ruby on Rails, Python/Django, PHP, etc.).
//!
//! Boots the heavy framework ONCE (parsing Ruby/Rails + loading schema), automatically
//! snapshots `VirtualFs` + `SqliteDev` + `virtual_ns` + `wall_offset_ns` on the first read
//! of `/dev/spock_seed`, then executes each seed in milliseconds with deterministic PRNG,
//! clock, VirtualNet, Copy-on-Write VFS, control plane, env, and SQLite `:memory:` snapshot restore!

use std::{
    collections::BTreeMap,
    sync::{
        Arc,
        atomic::{AtomicBool, Ordering},
        mpsc::{self, Receiver, Sender},
    },
    thread::{self, JoinHandle},
    time::{Duration, Instant},
};

use anyhow::{Context as _, Result, bail};
use serde_json::{Value, json};
use wasmtime::{Engine, Linker, Module, Store, UpdateDeadline};

use super::{
    DEFAULT_FUEL_LIMIT, RunOutput, SandboxState, SplitMix64, WasiExit, ctl::CtlState,
    net::VirtualNet, vfs::VirtualFs,
};

pub const WARM_DEV_PATH: &str = "/dev/spock_seed";
pub const WARM_DEV_FD: i32 = 1_000_001;

const MAX_WARM_WRITE_BUF: usize = 64 * 1024;
const WARM_DROP_JOIN_TIMEOUT: Duration = Duration::from_millis(500);

pub(crate) struct WarmSeedReq {
    pub seed: u64,
    pub steps: u64,
    pub faults: BTreeMap<String, Value>,
}

pub(crate) struct WarmCtrl {
    req_rx: Receiver<WarmSeedReq>,
    resp_tx: Sender<RunOutput>,
    stop: Arc<AtomicBool>,
    snap_vfs: Option<VirtualFs>,
    snap_virtual_ns: u64,
    snap_wall_offset_ns: i64,
    boot_fuel: u64,
    seed_start_fuel: u64,
    in_seed: bool,
    line_buf: Vec<u8>,
    line_pos: usize,
    write_buf: Vec<u8>,
}

impl WarmCtrl {
    #[cfg(test)]
    pub fn new(req_rx: Receiver<WarmSeedReq>, resp_tx: Sender<RunOutput>) -> Self {
        Self::with_stop(req_rx, resp_tx, Arc::new(AtomicBool::new(false)))
    }

    pub fn with_stop(
        req_rx: Receiver<WarmSeedReq>,
        resp_tx: Sender<RunOutput>,
        stop: Arc<AtomicBool>,
    ) -> Self {
        Self {
            req_rx,
            resp_tx,
            stop,
            snap_vfs: None,
            snap_virtual_ns: 1_000_000_000,
            snap_wall_offset_ns: 0,
            boot_fuel: 0,
            seed_start_fuel: DEFAULT_FUEL_LIMIT,
            in_seed: false,
            line_buf: Vec::new(),
            line_pos: 0,
            write_buf: Vec::new(),
        }
    }
}

/// Read next seed JSON line from `/dev/spock_seed` inside `fd_read`.
/// Returns `Ok((bytes_read, need_refill_fuel))`.
pub(crate) fn warm_read(
    st: &mut SandboxState,
    fuel_remaining: u64,
    out: &mut [u8],
) -> Result<(usize, bool)> {
    // Never pop a seed or alter state on a zero-length read.
    if out.is_empty() {
        return Ok((0, false));
    }

    // If we still have buffered bytes from the current seed request line, serve them.
    if let Some(ctrl) = st.warm_ctrl.as_mut()
        && ctrl.line_pos < ctrl.line_buf.len()
    {
        let avail = ctrl.line_buf.len() - ctrl.line_pos;
        let take = avail.min(out.len());
        out[..take].copy_from_slice(&ctrl.line_buf[ctrl.line_pos..ctrl.line_pos + take]);
        ctrl.line_pos += take;
        return Ok((take, false));
    }

    // Guard against protocol deadlock: if the guest reads `/dev/spock_seed` again while a seed
    // is still in flight (without having written a completion newline), fail explicitly instead
    // of blocking forever on `req_rx.recv()`.
    if let Some(ctrl) = st.warm_ctrl.as_ref() {
        if ctrl.stop.load(Ordering::Acquire) {
            return Ok((0, false));
        }
        if ctrl.in_seed {
            bail!(
                "warm guest read {WARM_DEV_PATH} again before signaling completion of the current seed"
            );
        }
    }

    // First time guest reaches `/dev/spock_seed` after boot: capture post-boot snapshots!
    let need_snap = st.warm_ctrl.as_ref().is_some_and(|c| c.snap_vfs.is_none());
    if need_snap {
        st.vfs.sync_all();
        st.sqlite_dev.snapshot_all();
        let snap_vfs = st.vfs.clone();
        let snap_ns = st.virtual_ns;
        let snap_wall_offset_ns = st.wall_offset_ns;
        let boot_fuel = DEFAULT_FUEL_LIMIT.saturating_sub(fuel_remaining);
        if let Some(ctrl) = st.warm_ctrl.as_mut() {
            ctrl.snap_vfs = Some(snap_vfs);
            ctrl.snap_virtual_ns = snap_ns;
            ctrl.snap_wall_offset_ns = snap_wall_offset_ns;
            ctrl.boot_fuel = boot_fuel;
        }
    }

    // Wait for the host to send the next seed request.
    let req = {
        let Some(ctrl) = st.warm_ctrl.as_mut() else {
            return Ok((0, false));
        };
        match ctrl.req_rx.recv() {
            Ok(r) => r,
            Err(_) => return Ok((0, false)), // Host closed channel -> EOF -> clean guest exit.
        }
    };

    // Atomically reset sandbox state to exact post-boot snapshot + fresh seeded PRNG!
    let (snap_vfs, snap_ns, snap_wall_offset_ns) = {
        let ctrl = st.warm_ctrl.as_ref().expect("warm_ctrl");
        (ctrl.snap_vfs.clone().expect("snap_vfs"), ctrl.snap_virtual_ns, ctrl.snap_wall_offset_ns)
    };
    st.rng = SplitMix64::new(req.seed);
    st.virtual_ns = snap_ns;
    st.wall_offset_ns = snap_wall_offset_ns;
    st.vfs = snap_vfs;
    st.net = VirtualNet::from_faults(&req.faults);
    st.sqlite_dev.set_wall_ns(st.wall_now_ns());
    st.sqlite_dev.reseed(req.seed);
    st.sqlite_dev.restore_all();
    st.ctl = CtlState::new();
    let faults_json = serde_json::to_string(&req.faults).unwrap_or_else(|_| "{}".to_owned());
    st.envs = vec![
        format!("SPOCK_SEED={}", req.seed),
        format!("SPOCK_STEPS={}", req.steps),
        format!("SPOCK_FAULTS={faults_json}"),
        "HOME=/".to_owned(),
        "TMPDIR=/tmp".to_owned(),
    ];
    st.stdout.clear();
    st.stderr.clear();
    st.warped_ns = 0;
    st.random_bytes = 0;

    let mut line = serde_json::to_vec(&json!({
        "seed": req.seed,
        "steps": req.steps,
        "faults": req.faults,
    }))
    .unwrap_or_else(|_| b"{}".to_vec());
    line.push(b'\n');

    let ctrl = st.warm_ctrl.as_mut().expect("warm_ctrl");
    ctrl.in_seed = true;
    ctrl.seed_start_fuel = DEFAULT_FUEL_LIMIT;
    ctrl.line_buf = line;
    ctrl.line_pos = 0;

    let take = ctrl.line_buf.len().min(out.len());
    out[..take].copy_from_slice(&ctrl.line_buf[..take]);
    ctrl.line_pos = take;
    Ok((take, true))
}

/// Write completion marker (`done\n`) to `/dev/spock_seed` inside `fd_write`.
pub(crate) fn warm_write(st: &mut SandboxState, fuel_remaining: u64, bytes: &[u8]) -> usize {
    let mut finish_count = 0usize;
    if let Some(ctrl) = st.warm_ctrl.as_mut() {
        if ctrl.write_buf.len().saturating_add(bytes.len()) > MAX_WARM_WRITE_BUF {
            ctrl.write_buf.clear();
        }
        ctrl.write_buf.extend_from_slice(bytes);
        while let Some(nl) = ctrl.write_buf.iter().position(|&b| b == b'\n') {
            ctrl.write_buf.drain(..=nl);
            if ctrl.in_seed {
                ctrl.in_seed = false;
                finish_count += 1;
            }
        }
    }
    if finish_count > 0 {
        let out = RunOutput {
            stdout: String::from_utf8_lossy(&st.stdout).into_owned(),
            stderr: String::from_utf8_lossy(&st.stderr).into_owned(),
            exit_code: 0,
            warped_ns: st.warped_ns,
            random_bytes: st.random_bytes,
            fuel_used: st
                .warm_ctrl
                .as_ref()
                .map(|c| c.seed_start_fuel.saturating_sub(fuel_remaining))
                .unwrap_or(0),
            used_snapshot: true,
        };
        st.stdout.clear();
        st.stderr.clear();
        if let Some(ctrl) = st.warm_ctrl.as_ref() {
            let _ = ctrl.resp_tx.send(out);
        }
    }
    bytes.len()
}

/// Host handle for a warm-interpreter guest thread.
pub struct WarmRunner {
    engine: Engine,
    stop: Arc<AtomicBool>,
    req_tx: Option<Sender<WarmSeedReq>>,
    resp_rx: Receiver<RunOutput>,
    handle: Option<JoinHandle<()>>,
}

impl WarmRunner {
    pub fn spawn(
        engine: Engine,
        linker: Linker<SandboxState>,
        module: Module,
        extra_args: Vec<String>,
        base_vfs: VirtualFs,
    ) -> Result<Self> {
        let (req_tx, req_rx) = mpsc::channel::<WarmSeedReq>();
        let (resp_tx, resp_rx) = mpsc::channel::<RunOutput>();
        let stop = Arc::new(AtomicBool::new(false));
        let thread_stop = stop.clone();
        let thread_engine = engine.clone();

        let handle = thread::Builder::new()
            .name("spock-dst-wasm-warm".to_owned())
            .stack_size(16 * 1024 * 1024)
            .spawn(move || {
                let init_faults = BTreeMap::new();
                let mut state = SandboxState::new(0, 0, &init_faults, &extra_args, base_vfs);
                state.warm_ctrl =
                    Some(WarmCtrl::with_stop(req_rx, resp_tx.clone(), thread_stop.clone()));
                let mut store = Store::new(&thread_engine, state);
                store.limiter(|s| &mut s.limits);
                let _ = store.set_fuel(DEFAULT_FUEL_LIMIT);
                store.set_epoch_deadline(1);
                let cb_stop = thread_stop.clone();
                store.epoch_deadline_callback(move |_| {
                    if cb_stop.load(Ordering::Acquire) {
                        Err(anyhow::anyhow!("warm runner stopped"))
                    } else {
                        Ok(UpdateDeadline::Continue(1))
                    }
                });

                let run_res = (|| -> Result<i32> {
                    let instance = linker.instantiate(&mut store, &module)?;
                    let start = instance
                        .get_typed_func::<(), ()>(&mut store, "_start")
                        .context("warm guest missing `_start`")?;
                    match start.call(&mut store, ()) {
                        Ok(()) => Ok(0),
                        Err(err) => {
                            if let Some(exit) = err.downcast_ref::<WasiExit>() {
                                Ok(exit.0)
                            } else {
                                Err(err)
                            }
                        }
                    }
                })();

                // If guest exited early or errored while a seed was in-flight (or during boot),
                // report it to the host so `run_seed` never deadlocks.
                let st = store.data();
                let stderr = match run_res {
                    Ok(0) => String::from_utf8_lossy(&st.stderr).into_owned(),
                    Ok(code) => {
                        let se = String::from_utf8_lossy(&st.stderr).into_owned();
                        if se.trim().is_empty() {
                            format!("warm guest exited with code {code}")
                        } else {
                            se
                        }
                    }
                    Err(ref e) => {
                        let se = String::from_utf8_lossy(&st.stderr).into_owned();
                        if se.trim().is_empty() { format!("{e:#}") } else { format!("{se}\n{e:#}") }
                    }
                };
                let exit_code = match run_res {
                    Ok(0) => 1,
                    Ok(c) => c,
                    Err(_) => 1,
                };
                let _ = resp_tx.send(RunOutput {
                    stdout: String::from_utf8_lossy(&st.stdout).into_owned(),
                    stderr,
                    exit_code,
                    warped_ns: st.warped_ns,
                    random_bytes: st.random_bytes,
                    fuel_used: 0,
                    used_snapshot: false,
                });
            })
            .context("failed to spawn warm WASM runner thread")?;

        Ok(Self { engine, stop, req_tx: Some(req_tx), resp_rx, handle: Some(handle) })
    }

    pub fn run_seed(
        &mut self,
        seed: u64,
        steps: u64,
        faults: &BTreeMap<String, Value>,
    ) -> Result<RunOutput> {
        let Some(tx) = self.req_tx.as_ref() else {
            bail!("warm guest already shut down");
        };
        if tx.send(WarmSeedReq { seed, steps, faults: faults.clone() }).is_err() {
            // Guest thread died (e.g. during boot); drain error output if available.
            if let Ok(out) = self.resp_rx.try_recv() {
                return Ok(out);
            }
            bail!("warm guest terminated before accepting seed {seed}");
        }
        match self.resp_rx.recv() {
            Ok(out) => Ok(out),
            Err(_) => bail!("warm guest terminated unexpectedly during seed {seed}"),
        }
    }
}

impl Drop for WarmRunner {
    fn drop(&mut self) {
        // Signal shutdown, close request channel (EOF on `/dev/spock_seed`), and bump the
        // wasmtime epoch so any guest spinning in Wasm bytecode traps immediately instead of
        // hanging `Drop` forever.
        self.stop.store(true, Ordering::Release);
        self.req_tx.take();
        self.engine.increment_epoch();
        if let Some(h) = self.handle.take() {
            let deadline = Instant::now() + WARM_DROP_JOIN_TIMEOUT;
            while !h.is_finished() && Instant::now() < deadline {
                self.engine.increment_epoch();
                thread::sleep(Duration::from_millis(5));
            }
            if h.is_finished() {
                let _ = h.join();
            }
        }
    }
}
