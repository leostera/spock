//! Hardened JSON-RPC 2.0 `spock daemon` server built on `jsonrpc-core` + `notify` background cache warming.
//!
//! Architecture & hardening:
//! - Standard JSON-RPC 2.0 dispatch via `jsonrpc_core::IoHandler` (serving Unix domain sockets
//!   with `0o600` permissions, plus `--stdio` mode on all platforms).
//! - Single dedicated engine actor thread owns all Cranelift JIT `Session`s and live trace/drive
//!   sessions (zero cross-thread JIT contention).
//! - Background `notify::RecommendedWatcher` watches directories of cached/registered `.spock`
//!   specs and pre-warms modified models automatically the moment a file is saved.
//! - Defensive bounds: 16 MiB max RPC line cap, max 128 concurrent live sessions with automatic
//!   idle session eviction, and stale-socket checks preventing clobbering a live daemon.

use std::{
    collections::{BTreeMap, BTreeSet, HashMap, VecDeque},
    fs,
    io::{self, BufRead, BufReader, Read as _, Write as _},
    path::{Path, PathBuf},
    sync::{
        Arc, Mutex,
        atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering},
        mpsc,
    },
    thread,
    time::{Duration, Instant, SystemTime, UNIX_EPOCH},
};

#[cfg(unix)]
use std::os::unix::{
    fs::{FileTypeExt as _, OpenOptionsExt as _, PermissionsExt as _},
    io::AsRawFd as _,
    net::{UnixListener, UnixStream},
};

use jsonrpc_core::{Error as RpcError, ErrorCode, IoHandler, Params, Value};
use notify::{Event as NotifyEvent, EventKind, RecommendedWatcher, RecursiveMode, Watcher as _};
use serde_json::json;
use spock_engine::trace::{
    GenerateOptions, GenerateStrategy, Options as TraceOptions, Outcome as TraceOutcome, Session,
    SessionMark,
};
use spock_ir::{Program, Ty, Type, TypeDefKind, Value as IrValue};
use spock_report::{Sources, TraceFile, json as report_json, json::TraceCoverage};
use spock_smt::{ProveOptions, ProveOutcome, Solver};

use crate::daemon::protocol::{
    CachedModelInfo, CheckParams, CheckResult, CoverageSummary, EnabledStepInfo,
    GeneratedTraceJson, PingInfo, ProveParams, ProveResult, SessionChooseParams,
    SessionChooseResult, SessionEvalParams, SessionEvalResult, SessionFinishParams,
    SessionFinishResult, SessionHistoryEntry, SessionOpenParams, SessionOpenResult,
    SessionPushParams, SessionPushResult, SessionRewindParams, SessionRewindResult,
    SessionStateParams, SessionStateResult, SessionStepParams, SessionStepResult,
    SessionStepsParams, SessionStepsResult, SessionSummary, StatusInfo, TraceCheckParams,
    TraceCheckResult, TraceGenParams, TraceGenResult, ViolationSummary, WatchParams, WatchResult,
};

const MAX_RECENT_VIOLATIONS: usize = 50;
const MAX_ACTIVE_SESSIONS: usize = 128;
const MAX_RPC_LINE_BYTES: u64 = 16 * 1024 * 1024; // 16 MiB
#[cfg(unix)]
const MAX_UNIX_CLIENTS: usize = 64;
const SESSION_IDLE_TTL: Duration = Duration::from_secs(30 * 60);

pub struct ServeOptions {
    pub socket: PathBuf,
    pub idle_timeout_secs: u64,
    pub initial_watch: Vec<PathBuf>,
    pub max_memory_bytes: Option<u64>,
}

enum EngineMsg {
    Rpc { method: String, params: Value, reply: mpsc::Sender<Result<Value, String>> },
    FileChanged(PathBuf),
    Shutdown,
}

#[derive(Hash, PartialEq, Eq, Clone)]
struct CacheKey {
    spec: PathBuf,
    model: Option<String>,
    root: Option<PathBuf>,
    max_states: usize,
}

struct CachedModel {
    spec_display: String,
    model_name: String,
    /// Fingerprints of the entry spec plus all transitively `use`-imported `.spock` files.
    dependencies: Vec<(PathBuf, [u8; 32])>,
    source: String,
    program: Program,
    session: Session,
    compile_ms: f64,
    hits: u64,
}

struct LiveSession {
    id: String,
    name: Option<String>,
    spec: String,
    spec_path: PathBuf,
    root_path: Option<PathBuf>,
    model: String,
    source: String,
    program: Program,
    session: Session,
    opened_at: Instant,
    last_touched: Instant,
    events_ndjson: String,
    history_lines: Vec<String>,
    history_actions: Vec<Option<String>>,
    checkpoints: Vec<SessionMark>,
    status: String,
    last_outcome: Option<String>,
    action_hits: HashMap<String, usize>,
    rng_state: u64,
}

struct EngineState {
    socket: PathBuf,
    max_memory_bytes: Option<u64>,
    started_at: Instant,
    last_activity: Instant,
    requests_served: u64,
    prewarmed_count: u64,
    next_session_id: u64,
    next_violation_id: u64,
    cache: HashMap<CacheKey, CachedModel>,
    sessions: BTreeMap<String, LiveSession>,
    violations: VecDeque<ViolationSummary>,
    watched_dirs: BTreeMap<PathBuf, RecursiveMode>,
    watcher: Option<RecommendedWatcher>,
}

pub(super) fn epoch_ms() -> u64 {
    SystemTime::now().duration_since(UNIX_EPOCH).map(|d| d.as_millis() as u64).unwrap_or(0)
}

fn build_rpc_handler(
    tx: mpsc::Sender<EngineMsg>,
    shutdown: Arc<AtomicBool>,
    last_activity: Arc<AtomicU64>,
) -> IoHandler {
    let mut io = IoHandler::new();

    // Handle `ping` and `shutdown` directly on the RPC handler thread so they never block
    // behind a long-running check/prove on the engine actor thread.
    {
        let activity = Arc::clone(&last_activity);
        io.add_sync_method("ping", move |_params: Params| {
            activity.store(epoch_ms(), Ordering::Relaxed);
            to_val(PingInfo {
                pong: true,
                version: env!("CARGO_PKG_VERSION").to_owned(),
                pid: std::process::id(),
            })
            .map_err(|msg| RpcError {
                code: ErrorCode::InternalError,
                message: msg,
                data: None,
            })
        });
    }
    {
        let tx = tx.clone();
        let sd = Arc::clone(&shutdown);
        let activity = Arc::clone(&last_activity);
        io.add_sync_method("shutdown", move |_params: Params| {
            activity.store(epoch_ms(), Ordering::Relaxed);
            sd.store(true, Ordering::SeqCst);
            let _ = tx.send(EngineMsg::Shutdown);
            Ok(json!({ "ok": true }))
        });
    }

    for method in [
        "status",
        "watch.add",
        "check",
        "prove",
        "trace.check",
        "trace.gen",
        "session.open",
        "session.state",
        "session.step",
        "session.rewind",
        "session.eval",
        "session.steps",
        "session.choose",
        "session.push",
        "session.finish",
        "session.list",
        "violations.list",
    ] {
        let tx = tx.clone();
        let activity = Arc::clone(&last_activity);
        let method_owned = method.to_owned();
        io.add_sync_method(method, move |params: Params| {
            activity.store(epoch_ms(), Ordering::Relaxed);
            let val = match params {
                Params::None => json!({}),
                Params::Map(m) => Value::Object(m),
                Params::Array(a) => Value::Array(a),
            };
            let (reply_tx, reply_rx) = mpsc::channel();
            tx.send(EngineMsg::Rpc { method: method_owned.clone(), params: val, reply: reply_tx })
                .map_err(|_| RpcError {
                    code: ErrorCode::InternalError,
                    message: "spock daemon engine channel closed".into(),
                    data: None,
                })?;
            let result = reply_rx.recv().map_err(|_| RpcError {
                code: ErrorCode::InternalError,
                message: "spock daemon engine dropped reply".into(),
                data: None,
            })?;
            activity.store(epoch_ms(), Ordering::Relaxed);
            result.map_err(|msg| RpcError {
                code: ErrorCode::ServerError(-32000),
                message: msg,
                data: None,
            })
        });
    }

    io
}

#[cfg(unix)]
struct SocketLockGuard {
    _file: fs::File,
    path: PathBuf,
}

#[cfg(unix)]
impl Drop for SocketLockGuard {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.path);
    }
}

#[cfg(unix)]
fn acquire_socket_lock(socket_path: &Path) -> Result<SocketLockGuard, String> {
    let lock_path = socket_lock_path(socket_path);
    if let Ok(meta) = fs::symlink_metadata(&lock_path)
        && meta.file_type().is_symlink()
    {
        return Err(format!("refusing symlinked daemon lockfile {}", lock_path.display()));
    }
    let file = fs::OpenOptions::new()
        .create(true)
        .write(true)
        .truncate(false)
        .mode(0o600)
        .open(&lock_path)
        .map_err(|e| format!("open daemon lockfile {}: {e}", lock_path.display()))?;
    let rc = unsafe { libc::flock(file.as_raw_fd(), libc::LOCK_EX | libc::LOCK_NB) };
    if rc != 0 {
        let err = io::Error::last_os_error();
        if err.kind() == io::ErrorKind::WouldBlock {
            return Err(format!("spock daemon is already running on {}", socket_path.display()));
        }
        return Err(format!("lock daemon lockfile {}: {err}", lock_path.display()));
    }
    Ok(SocketLockGuard { _file: file, path: lock_path })
}

/// The `.lock` sibling that a serving daemon holds until its threads join.
#[cfg(unix)]
pub fn socket_lock_path(socket_path: &Path) -> PathBuf {
    let mut lock_os = socket_path.as_os_str().to_os_string();
    lock_os.push(".lock");
    PathBuf::from(lock_os)
}

/// Whether no daemon holds the socket lock, so a replacement may start.
#[cfg(unix)]
pub fn socket_lock_is_free(lock_path: &Path) -> bool {
    let Ok(file) = fs::OpenOptions::new().read(true).open(lock_path) else {
        // No lockfile means nothing can be holding it.
        return true;
    };
    let rc = unsafe { libc::flock(file.as_raw_fd(), libc::LOCK_EX | libc::LOCK_NB) };
    if rc == 0 {
        let _ = unsafe { libc::flock(file.as_raw_fd(), libc::LOCK_UN) };
        return true;
    }
    false
}

#[cfg(unix)]
struct ClientSlotGuard {
    active: Arc<AtomicUsize>,
}

#[cfg(unix)]
impl Drop for ClientSlotGuard {
    fn drop(&mut self) {
        self.active.fetch_sub(1, Ordering::SeqCst);
    }
}

/// Serves JSON-RPC 2.0 over a Unix domain socket until `shutdown` or idle timeout.
#[cfg(unix)]
pub fn serve_unix(opts: ServeOptions) -> Result<(), String> {
    crate::daemon::ensure_secure_socket_dir(&opts.socket)?;
    let _lock = acquire_socket_lock(&opts.socket)?;

    match fs::symlink_metadata(&opts.socket) {
        Ok(meta) => {
            if meta.file_type().is_symlink() || !meta.file_type().is_socket() {
                return Err(format!(
                    "refusing to remove non-socket path {}",
                    opts.socket.display()
                ));
            }
            // Refuse to clobber an already-live daemon on the same socket.
            if UnixStream::connect(&opts.socket).is_ok() {
                return Err(format!(
                    "spock daemon is already running on {}",
                    opts.socket.display()
                ));
            }
            fs::remove_file(&opts.socket)
                .map_err(|e| format!("remove stale socket {}: {e}", opts.socket.display()))?;
        }
        Err(e) if e.kind() == io::ErrorKind::NotFound => {}
        Err(e) => {
            return Err(format!("stat socket {}: {e}", opts.socket.display()));
        }
    }

    let listener = UnixListener::bind(&opts.socket)
        .map_err(|e| format!("bind {}: {e}", opts.socket.display()))?;
    fs::set_permissions(&opts.socket, fs::Permissions::from_mode(0o600))
        .map_err(|e| format!("chmod 0600 {}: {e}", opts.socket.display()))?;
    listener.set_nonblocking(true).map_err(|e| format!("set_nonblocking: {e}"))?;

    let shutdown = Arc::new(AtomicBool::new(false));
    let last_activity = Arc::new(AtomicU64::new(epoch_ms()));
    let active_clients = Arc::new(AtomicUsize::new(0));
    let watchdog = spock_engine::memory::spawn_watchdog(
        spock_engine::memory::Budget::from_max(opts.max_memory_bytes),
        Duration::from_millis(150),
        Arc::clone(&shutdown),
    );
    let (tx, engine_handle) = spawn_engine(
        opts.socket.clone(),
        opts.initial_watch,
        opts.max_memory_bytes,
        Arc::clone(&shutdown),
        Arc::clone(&last_activity),
    );
    let io = build_rpc_handler(tx.clone(), Arc::clone(&shutdown), Arc::clone(&last_activity));
    // Only the same-user Unix transport can reach the CUDA worker. A
    // separate process cannot honor a budget on the daemon's own RSS.
    #[cfg(all(target_os = "linux", not(target_env = "musl")))]
    let io = {
        let mut io = io;
        if opts.max_memory_bytes.or_else(spock_engine::memory::env_max_memory).is_none() {
            super::cuda::register(&mut io, Arc::clone(&last_activity));
        }
        io
    };
    let io = Arc::new(io);

    let idle_limit_ms = (opts.idle_timeout_secs > 0).then(|| opts.idle_timeout_secs * 1000);

    while !shutdown.load(Ordering::SeqCst) {
        match listener.accept() {
            Ok((stream, _)) => {
                // On macOS/BSD, accepted sockets inherit O_NONBLOCK from the listener!
                let _ = stream.set_nonblocking(false);
                if crate::daemon::verify_peer_uid(&stream).is_err() {
                    continue;
                }
                let cur = active_clients.fetch_add(1, Ordering::SeqCst);
                if cur >= MAX_UNIX_CLIENTS {
                    active_clients.fetch_sub(1, Ordering::SeqCst);
                    continue;
                }
                last_activity.store(epoch_ms(), Ordering::Relaxed);
                let io = Arc::clone(&io);
                let sd = Arc::clone(&shutdown);
                let guard = ClientSlotGuard { active: Arc::clone(&active_clients) };
                thread::spawn(move || {
                    let _guard = guard;
                    handle_unix_client(stream, &io, &sd);
                });
            }
            Err(err) if err.kind() == io::ErrorKind::WouldBlock => {
                if let Some(limit_ms) = idle_limit_ms {
                    let idle = epoch_ms().saturating_sub(last_activity.load(Ordering::Relaxed));
                    if idle >= limit_ms && active_clients.load(Ordering::SeqCst) == 0 {
                        shutdown.store(true, Ordering::SeqCst);
                        break;
                    }
                }
                // Wake on the next connection. Keep the timeout so idle and
                // shutdown checks still run even when no client connects.
                let mut ready =
                    libc::pollfd { fd: listener.as_raw_fd(), events: libc::POLLIN, revents: 0 };
                // SAFETY: ready is one writable pollfd and the listener
                // owns its descriptor throughout this call.
                let result = unsafe { libc::poll(&mut ready, 1, 15) };
                if result < 0 && io::Error::last_os_error().kind() != io::ErrorKind::Interrupted {
                    thread::sleep(Duration::from_millis(15));
                }
            }
            Err(_) => {
                thread::sleep(Duration::from_millis(25));
            }
        }
    }

    shutdown.store(true, Ordering::SeqCst);
    let _ = tx.send(EngineMsg::Shutdown);
    drop(tx);
    let _ = engine_handle.join();
    if let Some(h) = watchdog {
        let _ = h.join();
    }
    let _ = fs::remove_file(&opts.socket);
    Ok(())
}

#[cfg(not(unix))]
pub fn serve_unix(_opts: ServeOptions) -> Result<(), String> {
    Err("spock daemon Unix domain socket mode is only supported on Unix platforms (use --stdio)"
        .into())
}

/// Serves JSON-RPC 2.0 line-by-line over stdin/stdout (works on all platforms).
pub fn serve_stdio(opts: ServeOptions) -> Result<(), String> {
    let shutdown = Arc::new(AtomicBool::new(false));
    let last_activity = Arc::new(AtomicU64::new(epoch_ms()));
    let watchdog = spock_engine::memory::spawn_watchdog(
        spock_engine::memory::Budget::from_max(opts.max_memory_bytes),
        Duration::from_millis(150),
        Arc::clone(&shutdown),
    );
    let (tx, engine_handle) = spawn_engine(
        opts.socket,
        opts.initial_watch,
        opts.max_memory_bytes,
        Arc::clone(&shutdown),
        Arc::clone(&last_activity),
    );
    let io = build_rpc_handler(tx.clone(), Arc::clone(&shutdown), Arc::clone(&last_activity));

    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut reader = BufReader::new(stdin.lock());
    let mut writer = stdout.lock();

    while !shutdown.load(Ordering::SeqCst) {
        match read_bounded_line(&mut reader, MAX_RPC_LINE_BYTES) {
            Ok(None) => break,
            Ok(Some(line)) => {
                let trimmed = line.trim();
                if trimmed.is_empty() {
                    continue;
                }
                if let Some(resp) = io.handle_request_sync(trimmed) {
                    let _ = writeln!(writer, "{resp}");
                    let _ = writer.flush();
                }
            }
            Err(ReadLineError::Timeout) => break,
            Err(ReadLineError::Protocol(msg)) => {
                let err_resp = json!({
                    "jsonrpc": "2.0",
                    "id": null,
                    "error": { "code": -32600, "message": msg }
                });
                let _ = writeln!(writer, "{err_resp}");
                let _ = writer.flush();
                break;
            }
            Err(ReadLineError::Io) => break,
        }
    }

    shutdown.store(true, Ordering::SeqCst);
    let _ = tx.send(EngineMsg::Shutdown);
    drop(tx);
    let _ = engine_handle.join();
    if let Some(h) = watchdog {
        let _ = h.join();
    }
    Ok(())
}

#[cfg(unix)]
fn handle_unix_client(stream: UnixStream, io: &IoHandler, shutdown: &AtomicBool) {
    let _ = stream.set_read_timeout(Some(Duration::from_secs(120)));
    let _ = stream.set_write_timeout(Some(Duration::from_secs(120)));
    let Ok(writer_stream) = stream.try_clone() else {
        return;
    };
    let mut reader = BufReader::new(stream);
    let mut writer = writer_stream;

    while !shutdown.load(Ordering::SeqCst) {
        match read_bounded_line(&mut reader, MAX_RPC_LINE_BYTES) {
            Ok(None) | Err(ReadLineError::Timeout) | Err(ReadLineError::Io) => break,
            Ok(Some(line)) => {
                let trimmed = line.trim();
                if trimmed.is_empty() {
                    continue;
                }
                if let Some(resp) = io.handle_request_sync(trimmed)
                    && (writeln!(writer, "{resp}").is_err() || writer.flush().is_err())
                {
                    break;
                }
            }
            Err(ReadLineError::Protocol(msg)) => {
                let err_resp = json!({
                    "jsonrpc": "2.0",
                    "id": null,
                    "error": { "code": -32600, "message": msg }
                });
                let _ = writeln!(writer, "{err_resp}");
                let _ = writer.flush();
                break;
            }
        }
    }
}

enum ReadLineError {
    Timeout,
    Io,
    Protocol(String),
}

/// Reads a single `\n`-delimited line while refusing lines larger than `max_bytes`.
fn read_bounded_line<R: BufRead>(
    reader: &mut R,
    max_bytes: u64,
) -> Result<Option<String>, ReadLineError> {
    let mut buf = Vec::new();
    let n = match reader.take(max_bytes + 1).read_until(b'\n', &mut buf) {
        Ok(n) => n,
        Err(e) if matches!(e.kind(), io::ErrorKind::TimedOut | io::ErrorKind::WouldBlock) => {
            return Err(ReadLineError::Timeout);
        }
        Err(_) => return Err(ReadLineError::Io),
    };
    if n == 0 {
        return Ok(None);
    }
    if (n as u64) > max_bytes {
        return Err(ReadLineError::Protocol(format!(
            "JSON-RPC request exceeded max line size ({max_bytes} bytes)"
        )));
    }
    String::from_utf8(buf)
        .map(Some)
        .map_err(|e| ReadLineError::Protocol(format!("invalid UTF-8 in JSON-RPC request: {e}")))
}

fn spawn_engine(
    socket: PathBuf,
    initial_watch: Vec<PathBuf>,
    max_memory_bytes: Option<u64>,
    shutdown: Arc<AtomicBool>,
    last_activity: Arc<AtomicU64>,
) -> (mpsc::Sender<EngineMsg>, thread::JoinHandle<()>) {
    let (tx, rx) = mpsc::channel::<EngineMsg>();
    let watch_tx = tx.clone();

    let handle = thread::Builder::new()
        .name("spockd-engine".into())
        .stack_size(16 * 1024 * 1024)
        .spawn(move || {
            let watcher =
                notify::recommended_watcher(move |res: Result<NotifyEvent, notify::Error>| {
                    if let Ok(event) = res
                        && is_mutation_event(&event.kind)
                    {
                        for p in event.paths {
                            if p.extension().and_then(|e| e.to_str()) == Some("spock") {
                                let _ = watch_tx.send(EngineMsg::FileChanged(p));
                            }
                        }
                    }
                })
                .ok();

            let mut state = EngineState {
                socket,
                max_memory_bytes,
                started_at: Instant::now(),
                last_activity: Instant::now(),
                requests_served: 0,
                prewarmed_count: 0,
                next_session_id: 1,
                next_violation_id: 1,
                cache: HashMap::new(),
                sessions: BTreeMap::new(),
                violations: VecDeque::new(),
                watched_dirs: BTreeMap::new(),
                watcher,
            };

            for p in initial_watch {
                let _ = state.watch_path(&p);
            }

            while let Ok(msg) = rx.recv() {
                state.reap_idle_sessions();
                match msg {
                    EngineMsg::Rpc { method, params, reply } => {
                        state.last_activity = Instant::now();
                        last_activity.store(epoch_ms(), Ordering::Relaxed);
                        state.requests_served += 1;
                        let is_shutdown = method == "shutdown";
                        let out = state.dispatch(&method, params);
                        let _ = reply.send(out);
                        if is_shutdown {
                            shutdown.store(true, Ordering::SeqCst);
                            break;
                        }
                    }
                    EngineMsg::FileChanged(path) => {
                        state.handle_file_changed(&path);
                    }
                    EngineMsg::Shutdown => {
                        shutdown.store(true, Ordering::SeqCst);
                        break;
                    }
                }
            }
        })
        .expect("spawn spockd engine thread");

    (tx, handle)
}

impl EngineState {
    fn dispatch(&mut self, method: &str, params: Value) -> Result<Value, String> {
        match method {
            "ping" => to_val(PingInfo {
                pong: true,
                version: env!("CARGO_PKG_VERSION").to_owned(),
                pid: std::process::id(),
            }),
            "status" => to_val(self.status_info()),
            "shutdown" => Ok(json!({ "ok": true })),
            "watch.add" => {
                let p: WatchParams = from_val(params)?;
                to_val(self.watch_path(Path::new(&p.path))?)
            }
            "check" => {
                let p: CheckParams = from_val(params)?;
                to_val(self.handle_check(p)?)
            }
            "prove" => {
                let p: ProveParams = from_val(params)?;
                to_val(self.handle_prove(p)?)
            }
            "trace.check" => {
                let p: TraceCheckParams = from_val(params)?;
                to_val(self.handle_trace_check(p)?)
            }
            "trace.gen" => {
                let p: TraceGenParams = from_val(params)?;
                to_val(self.handle_trace_gen(p)?)
            }
            "session.open" => {
                let p: SessionOpenParams = from_val(params)?;
                to_val(self.handle_session_open(p)?)
            }
            "session.state" => {
                let p: SessionStateParams = from_val(params)?;
                to_val(self.handle_session_state(p)?)
            }
            "session.step" => {
                let p: SessionStepParams = from_val(params)?;
                to_val(self.handle_session_step(p)?)
            }
            "session.rewind" => {
                let p: SessionRewindParams = from_val(params)?;
                to_val(self.handle_session_rewind(p)?)
            }
            "session.eval" => {
                let p: SessionEvalParams = from_val(params)?;
                to_val(self.handle_session_eval(p)?)
            }
            "session.steps" => {
                let p: SessionStepsParams = from_val(params)?;
                to_val(self.handle_session_steps(p)?)
            }
            "session.choose" => {
                let p: SessionChooseParams = from_val(params)?;
                to_val(self.handle_session_choose(p)?)
            }
            "session.push" => {
                let p: SessionPushParams = from_val(params)?;
                to_val(self.handle_session_push(p)?)
            }
            "session.finish" => {
                let p: SessionFinishParams = from_val(params)?;
                to_val(self.handle_session_finish(p)?)
            }
            "session.list" => {
                let list: Vec<SessionSummary> = self
                    .sessions
                    .values()
                    .map(|s| SessionSummary {
                        session_id: s.id.clone(),
                        name: s.name.clone(),
                        spec: s.spec.clone(),
                        model: s.model.clone(),
                        matched: s.session.matched(),
                        status: s.status.clone(),
                        age_ms: s.opened_at.elapsed().as_millis() as u64,
                    })
                    .collect();
                to_val(list)
            }
            "violations.list" => {
                let list: Vec<ViolationSummary> = self.violations.iter().cloned().collect();
                to_val(list)
            }
            other => Err(format!("unknown RPC method: `{other}`")),
        }
    }

    fn status_info(&self) -> StatusInfo {
        let mut cached_models: Vec<CachedModelInfo> = self
            .cache
            .values()
            .map(|m| CachedModelInfo {
                spec: m.spec_display.clone(),
                model: m.model_name.clone(),
                hits: m.hits,
                compile_ms: m.compile_ms,
            })
            .collect();
        cached_models.sort_by(|a, b| a.spec.cmp(&b.spec).then(a.model.cmp(&b.model)));
        let mem = spock_engine::memory::Snapshot::current();
        let budget = spock_engine::memory::Budget::from_max(self.max_memory_bytes);
        StatusInfo {
            version: env!("CARGO_PKG_VERSION").to_owned(),
            pid: std::process::id(),
            socket: self.socket.display().to_string(),
            uptime_ms: self.started_at.elapsed().as_millis() as u64,
            requests_served: self.requests_served,
            prewarmed_count: self.prewarmed_count,
            watched_dirs: self.watched_dirs.keys().map(|d| d.display().to_string()).collect(),
            cached_models,
            active_sessions: self.sessions.len(),
            recent_violations: self.violations.iter().cloned().collect(),
            memory_rss_bytes: mem.map(|s| s.process_bytes),
            memory_available_bytes: mem.map(|s| s.available_bytes),
            memory_limit_bytes: budget.max_bytes,
        }
    }

    fn record_violation(
        &mut self,
        source: &str,
        spec: &str,
        model: &str,
        outcome: &str,
        message: &str,
    ) {
        let id = self.next_violation_id;
        self.next_violation_id += 1;
        if self.violations.len() >= MAX_RECENT_VIOLATIONS {
            self.violations.pop_front();
        }
        self.violations.push_back(ViolationSummary {
            id,
            source: source.to_owned(),
            spec: spec.to_owned(),
            model: model.to_owned(),
            outcome: outcome.to_owned(),
            message: message.to_owned(),
        });
    }

    fn reap_idle_sessions(&mut self) {
        self.sessions.retain(|_, s| s.last_touched.elapsed() < SESSION_IDLE_TTL);
    }

    fn ensure_watching_parent(&mut self, spec_path: &Path) {
        let Some(dir) = spec_path.parent() else {
            return;
        };
        let canon = fs::canonicalize(dir).unwrap_or_else(|_| dir.to_path_buf());
        if self.watched_dirs.contains_key(&canon) {
            return;
        }
        if let Some(watcher) = &mut self.watcher
            && watcher.watch(&canon, RecursiveMode::NonRecursive).is_ok()
        {
            self.watched_dirs.insert(canon, RecursiveMode::NonRecursive);
        }
    }

    fn watch_path(&mut self, path: &Path) -> Result<WatchResult, String> {
        let canon =
            fs::canonicalize(path).map_err(|e| format!("watch path {}: {e}", path.display()))?;
        let mut specs = Vec::new();
        if canon.is_file() {
            if let Some(parent) = canon.parent() {
                self.ensure_watching_dir(parent)?;
            }
            if canon.extension().and_then(|e| e.to_str()) == Some("spock") {
                specs.push(canon.clone());
            }
        } else if canon.is_dir() {
            self.ensure_watching_dir(&canon)?;
            collect_spock_files(&canon, &mut specs);
        }
        let mut prewarmed = 0usize;
        for spec in specs {
            if self.prewarm_spec_file(&spec) {
                prewarmed += 1;
            }
        }
        Ok(WatchResult {
            path: canon.display().to_string(),
            prewarmed,
            watched_dirs: self.watched_dirs.len(),
        })
    }

    fn ensure_watching_dir(&mut self, dir: &Path) -> Result<(), String> {
        let canon = fs::canonicalize(dir).unwrap_or_else(|_| dir.to_path_buf());
        if self.watched_dirs.get(&canon) == Some(&RecursiveMode::Recursive) {
            return Ok(());
        }
        if let Some(watcher) = &mut self.watcher {
            if self.watched_dirs.contains_key(&canon) {
                let _ = watcher.unwatch(&canon);
            }
            watcher
                .watch(&canon, RecursiveMode::Recursive)
                .map_err(|e| format!("watch {}: {e}", canon.display()))?;
            self.watched_dirs.insert(canon, RecursiveMode::Recursive);
        }
        Ok(())
    }

    fn prewarm_spec_file(&mut self, spec_path: &Path) -> bool {
        let spec_str = spec_path.to_string_lossy().to_string();
        match self.get_or_compile(&spec_str, None, None, None) {
            Ok((_, _)) => {
                self.prewarmed_count += 1;
                true
            }
            Err(_) => false,
        }
    }

    fn handle_file_changed(&mut self, changed: &Path) {
        let canon = fs::canonicalize(changed).unwrap_or_else(|_| changed.to_path_buf());
        let matching_keys: Vec<CacheKey> = self
            .cache
            .iter()
            .filter(|(k, entry)| {
                k.spec == canon || entry.dependencies.iter().any(|(dep, _)| dep == &canon)
            })
            .map(|(k, _)| k.clone())
            .collect();
        if matching_keys.is_empty() {
            let _ = self.prewarm_spec_file(&canon);
            return;
        }
        for key in matching_keys {
            if self.cache.get(&key).is_some_and(dependencies_unchanged) {
                continue;
            }
            let spec_str = key.spec.to_string_lossy().to_string();
            let root_str = key.root.as_ref().map(|r| r.to_string_lossy().to_string());
            if let Ok((_, false)) = self.get_or_compile(
                &spec_str,
                key.model.as_deref(),
                root_str.as_deref(),
                Some(key.max_states),
            ) {
                self.prewarmed_count += 1;
            }
        }
    }

    fn get_or_compile(
        &mut self,
        spec: &str,
        model: Option<&str>,
        root: Option<&str>,
        max_states: Option<usize>,
    ) -> Result<(&mut CachedModel, bool), String> {
        let spec_path =
            fs::canonicalize(spec).map_err(|e| format!("cannot access spec `{spec}`: {e}"))?;
        let root_path = match root {
            Some(r) => {
                Some(fs::canonicalize(r).map_err(|e| format!("cannot access root `{r}`: {e}"))?)
            }
            None => None,
        };
        let resolved_max_states = max_states.unwrap_or_else(|| TraceOptions::default().max_states);
        let key = CacheKey {
            spec: spec_path.clone(),
            model: model.map(ToOwned::to_owned),
            root: root_path.clone(),
            max_states: resolved_max_states,
        };
        if let Some(entry) = self.cache.get(&key)
            && dependencies_unchanged(entry)
        {
            let entry = self.cache.get_mut(&key).expect("checked");
            entry.hits += 1;
            return Ok((entry, true));
        }

        let started = Instant::now();
        let (source, loaded, dep_paths) =
            load_program_with_deps(&spec_path, model, root_path.as_deref())?;
        let program = loaded.program;
        let mut dependencies = Vec::with_capacity(dep_paths.len());
        for dep in &dep_paths {
            let fp = file_fingerprint(dep)?;
            dependencies.push((dep.clone(), fp));
        }
        let opts = TraceOptions { max_states: resolved_max_states, ..TraceOptions::default() };
        let session = Session::open(&program, &opts).map_err(|outcome| match outcome {
            TraceOutcome::Error { message, .. } => message,
            other => format!("failed to compile trace session: {other:?}"),
        })?;
        let compile_ms = started.elapsed().as_secs_f64() * 1000.0;
        let model_name = program.model.name.clone();
        for dep in &dep_paths {
            self.ensure_watching_parent(dep);
        }
        self.cache.insert(
            key.clone(),
            CachedModel {
                spec_display: spec_path.display().to_string(),
                model_name,
                dependencies,
                source,
                program,
                session,
                compile_ms,
                hits: 1,
            },
        );
        let entry = self.cache.get_mut(&key).expect("just inserted");
        Ok((entry, false))
    }

    fn handle_check(&mut self, p: CheckParams) -> Result<CheckResult, String> {
        let spec_path = fs::canonicalize(&p.spec)
            .map_err(|e| format!("cannot access spec `{}`: {e}", p.spec))?;
        let root_path = match &p.root {
            Some(r) => {
                Some(fs::canonicalize(r).map_err(|e| format!("cannot access root `{r}`: {e}"))?)
            }
            None => None,
        };
        let effective_max_mem = p.max_memory_bytes.or(self.max_memory_bytes);
        let budget = spock_engine::memory::Budget::from_max(effective_max_mem);
        spock_engine::memory::reset_oom();
        if budget.check(0).is_err() {
            // Reclaim warm JIT cache entries under memory pressure before refusing.
            self.cache.clear();
            if budget.check(0).is_err() {
                return Ok(CheckResult {
                    spec: spec_path.display().to_string(),
                    model: p.model.clone().unwrap_or_default(),
                    status: format!("error:{}", spock_engine::memory::OUT_OF_MEMORY),
                    passed: false,
                    distinct_states: 0,
                    generated_states: 0,
                    depth: 0,
                    elapsed_ms: 0.0,
                    report: Some(format!("error: {}\n", spock_engine::memory::OUT_OF_MEMORY)),
                });
            }
        }
        let (source, loaded, _) =
            load_program_with_deps(&spec_path, p.model.as_deref(), root_path.as_deref())?;
        let program = loaded.program;
        if !loaded.check {
            return Ok(CheckResult {
                spec: spec_path.display().to_string(),
                model: program.model.name.clone(),
                status: "skipped".into(),
                passed: false,
                distinct_states: 0,
                generated_states: 0,
                depth: 0,
                elapsed_ms: 0.0,
                report: Some("not checked (check = false)".into()),
            });
        }
        let mut opts = spock_engine::Options::default();
        if let Some(max) = p.max_states {
            opts.max_distinct = Some(max);
        }
        opts.max_memory_bytes = effective_max_mem;
        if p.exact {
            opts.coi = false;
            opts.por = false;
        }
        let started = Instant::now();
        let checked = spock_check::check(&program, &opts, None);
        if checked.report.outcome.is_out_of_memory() {
            // Drop warm cache entries to release RAM back to the host after an OOM stop.
            self.cache.clear();
            spock_engine::memory::reset_oom();
        }
        let report = checked.report;
        let elapsed_ms = started.elapsed().as_secs_f64() * 1000.0;
        let (status, passed) = match &report.outcome {
            spock_engine::Outcome::Ok => ("ok".to_owned(), true),
            spock_engine::Outcome::AssumptionViolated { name } => {
                (format!("assumption_violated:{name}"), false)
            }
            spock_engine::Outcome::ContractViolated { name, .. } => {
                (format!("contract_violated:{name}"), false)
            }
            spock_engine::Outcome::InvariantViolated { name, .. } => {
                (format!("invariant_violated:{name}"), false)
            }
            spock_engine::Outcome::PropertyViolated { name, .. } => {
                (format!("property_violated:{name}"), false)
            }
            spock_engine::Outcome::TemporalViolated { name, .. } => {
                (format!("temporal_violated:{name}"), false)
            }
            spock_engine::Outcome::Deadlock { .. } => ("deadlock".to_owned(), false),
            spock_engine::Outcome::Error { message, .. } => (format!("error:{message}"), false),
        };
        let spec_str = spec_path.display().to_string();
        let rendered = if !passed {
            let sources = Sources {
                spec: &spec_str,
                source: &source,
                program: &program,
                files: &spock_report::Disk,
                color: false,
            };
            let text = spock_report::check(&sources, &report);
            self.record_violation("check", &spec_str, &program.model.name, &status, &text);
            Some(text)
        } else {
            None
        };
        Ok(CheckResult {
            spec: spec_str,
            model: program.model.name.clone(),
            status,
            passed,
            distinct_states: report.distinct,
            generated_states: report.generated,
            depth: report.depth as u32,
            elapsed_ms,
            report: rendered,
        })
    }

    fn handle_prove(&mut self, p: ProveParams) -> Result<ProveResult, String> {
        let spec_path = fs::canonicalize(&p.spec)
            .map_err(|e| format!("cannot access spec `{}`: {e}", p.spec))?;
        let root_path = match &p.root {
            Some(r) => {
                Some(fs::canonicalize(r).map_err(|e| format!("cannot access root `{r}`: {e}"))?)
            }
            None => None,
        };
        let (_, loaded, _) =
            load_program_with_deps(&spec_path, p.model.as_deref(), root_path.as_deref())?;
        let program = loaded.program;
        let solver = match p.solver.as_deref().unwrap_or("native") {
            "native" => Solver::Native,
            "z3" => Solver::Z3,
            "cvc5" => Solver::Cvc5,
            other => {
                return Err(format!(
                    "unknown solver `{other}` (expected `native`, `z3`, or `cvc5`)"
                ));
            }
        };
        if !loaded.check {
            return Ok(ProveResult {
                spec: spec_path.display().to_string(),
                model: program.model.name.clone(),
                verdict: "skipped".into(),
                proved: false,
                solver: p.solver.unwrap_or_else(|| "native".into()),
                elapsed_ms: 0.0,
                summary: "not checked (check = false)".into(),
            });
        }
        let opts = ProveOptions {
            solver,
            timeout: Duration::from_secs(p.timeout_secs.unwrap_or(10).clamp(1, 300)),
            ..ProveOptions::default()
        };
        let started = Instant::now();
        let report = spock_smt::prove(&program, &opts);
        let elapsed_ms = started.elapsed().as_secs_f64() * 1000.0;
        let (verdict, proved, summary) = match &report.outcome {
            ProveOutcome::Proved => (
                "proved".to_owned(),
                true,
                format!("proved ({}/{} obligations)", report.proved, report.obligations),
            ),
            ProveOutcome::Failed { failures } => {
                let first = failures
                    .first()
                    .map(|f| format!("{:?}: {}", f.kind, f.label))
                    .unwrap_or_else(|| "obligation failed".into());
                (
                    "failed".to_owned(),
                    false,
                    format!("failed ({} failed, {} proved): {first}", report.failed, report.proved),
                )
            }
            ProveOutcome::Unknown { unknowns } => {
                let first = unknowns
                    .first()
                    .map(|u| format!("{}: {}", u.label, u.reason))
                    .unwrap_or_else(|| "unknown".into());
                ("unknown".to_owned(), false, format!("unknown: {first}"))
            }
            ProveOutcome::Aborted { reason } => {
                ("aborted".to_owned(), false, format!("aborted: {reason}"))
            }
            ProveOutcome::Error { message, .. } => ("error".to_owned(), false, message.clone()),
        };
        if !proved {
            self.record_violation(
                "prove",
                &spec_path.display().to_string(),
                &program.model.name,
                &verdict,
                &summary,
            );
        }
        Ok(ProveResult {
            spec: spec_path.display().to_string(),
            model: program.model.name.clone(),
            verdict,
            proved,
            solver: match solver {
                Solver::Z3 => "z3".into(),
                Solver::Cvc5 => "cvc5".into(),
                Solver::Native => "native".into(),
            },
            elapsed_ms,
            summary,
        })
    }

    fn handle_trace_check(&mut self, p: TraceCheckParams) -> Result<TraceCheckResult, String> {
        let started = Instant::now();
        let trace_path_display = p.trace_path.clone().unwrap_or_else(|| "<inline>".to_owned());

        let (entry, cache_hit) =
            self.get_or_compile(&p.spec, p.model.as_deref(), p.root.as_deref(), p.max_states)?;
        let trace = spock_types::trace(&entry.program, &trace_path_display, &p.ndjson).map_err(
            |diags| spock_report::diagnostics(&diags, &trace_path_display, &p.ndjson, false),
        )?;
        let report = entry.session.validate(&trace);

        let behavior = match &report.outcome {
            TraceOutcome::Matches { behavior }
            | TraceOutcome::InvariantViolated { behavior, .. }
            | TraceOutcome::PropertyViolated { behavior, .. }
            | TraceOutcome::Diverges { behavior, .. }
            | TraceOutcome::Error { behavior, .. } => behavior,
        };
        let coverage = Some(TraceCoverage::of(&entry.program, &trace, behavior));
        let coverage_errors = if matches!(report.outcome, TraceOutcome::Matches { .. }) {
            coverage.as_ref().map_or_else(Vec::new, |cov| {
                evaluate_coverage_gates(
                    cov,
                    p.require_all_actions,
                    &p.require_actions,
                    p.require_all_fields,
                    &p.require_fields,
                    p.max_stutters,
                )
            })
        } else {
            Vec::new()
        };

        let (outcome_str, exit_code) = match &report.outcome {
            TraceOutcome::Matches { .. } if coverage_errors.is_empty() => ("matches".to_owned(), 0),
            TraceOutcome::Matches { .. } => ("coverage_failed".to_owned(), 16),
            TraceOutcome::InvariantViolated { name, .. } => {
                (format!("invariant_violated:{name}"), 12)
            }
            TraceOutcome::PropertyViolated { name, .. } => {
                (format!("property_violated:{name}"), 13)
            }
            TraceOutcome::Diverges { at, .. } => (format!("diverges_at_event_{at}"), 14),
            TraceOutcome::Error { message, .. } => (format!("error:{message}"), 150),
        };

        let sources = Sources {
            spec: &entry.spec_display,
            source: &entry.source,
            program: &entry.program,
            files: &spock_report::Disk,
            color: false,
        };
        let file = TraceFile { path: &trace_path_display, text: &p.ndjson, trace: &trace };
        let rendered_report = if exit_code != 0 || !p.want_json_report {
            Some(spock_report::trace(&sources, &file, &report))
        } else {
            None
        };
        let json_report = if p.want_json_report {
            let lines: Vec<u32> = trace.events.iter().map(|e| e.line).collect();
            Some(report_json::trace_report(
                &entry.spec_display,
                &trace_path_display,
                &entry.program,
                &lines,
                &report,
                None,
                coverage.as_ref(),
                &coverage_errors,
            ))
        } else {
            None
        };

        let cov_summary = coverage.map(coverage_to_summary);
        let spec_display = entry.spec_display.clone();
        let model_name = entry.model_name.clone();
        let passed = exit_code == 0;
        let elapsed_ms = started.elapsed().as_secs_f64() * 1000.0;

        if !passed {
            let msg = rendered_report
                .as_deref()
                .unwrap_or(&outcome_str)
                .lines()
                .take(4)
                .collect::<Vec<_>>()
                .join(" | ");
            self.record_violation("trace.check", &spec_display, &model_name, &outcome_str, &msg);
        }

        Ok(TraceCheckResult {
            spec: spec_display,
            model: model_name,
            outcome: outcome_str,
            passed,
            exit_code,
            matched: report.matched,
            cache_hit,
            elapsed_ms,
            coverage: cov_summary,
            coverage_errors,
            report: rendered_report,
            json_report,
        })
    }

    fn handle_trace_gen(&mut self, p: TraceGenParams) -> Result<TraceGenResult, String> {
        let started = Instant::now();
        let strategy_str = p.strategy.as_deref().unwrap_or("coverage");
        let strategy = match strategy_str {
            "coverage" => GenerateStrategy::Coverage,
            "random" => GenerateStrategy::Random,
            "bfs" => GenerateStrategy::Bfs,
            other => {
                return Err(format!(
                    "unknown strategy `{other}` (expected `coverage`, `random`, or `bfs`)"
                ));
            }
        };
        let opts = GenerateOptions {
            strategy,
            count: p.count.unwrap_or(5).clamp(1, 500),
            steps: p.steps.unwrap_or(25).clamp(1, 1000),
            seed: p.seed.unwrap_or(1),
            max_states: p.max_states.unwrap_or(100_000).clamp(1, 2_000_000),
        };
        let (entry, cache_hit) =
            self.get_or_compile(&p.spec, p.model.as_deref(), p.root.as_deref(), None)?;
        let generated = entry.session.generate_traces(&opts).map_err(|outcome| match outcome {
            TraceOutcome::Error { message, .. } => message,
            other => format!("trace generation failed: {other:?}"),
        })?;
        let mut traces = Vec::with_capacity(generated.traces.len());
        for t in &generated.traces {
            let events: Vec<Value> = t
                .states
                .iter()
                .map(|st| report_json::trace_event_json(&entry.program, st, p.include_ghost))
                .collect();
            let ndjson = events
                .iter()
                .map(|ev| serde_json::to_string(ev).expect("event JSON"))
                .collect::<Vec<_>>()
                .join("\n");
            traces.push(GeneratedTraceJson { events, ndjson });
        }
        Ok(TraceGenResult {
            spec: entry.spec_display.clone(),
            model: entry.model_name.clone(),
            strategy: strategy_str.to_owned(),
            seed: opts.seed,
            cache_hit,
            elapsed_ms: started.elapsed().as_secs_f64() * 1000.0,
            covered_actions: generated.covered_actions,
            total_leaf_actions: generated.total_leaf_actions,
            distinct_states: generated.distinct_states,
            traces,
        })
    }

    fn handle_session_open(&mut self, p: SessionOpenParams) -> Result<SessionOpenResult, String> {
        if self.sessions.len() >= MAX_ACTIVE_SESSIONS {
            return Err(format!(
                "maximum active sessions reached ({MAX_ACTIVE_SESSIONS}); finish an existing session first"
            ));
        }
        let spec_path = fs::canonicalize(&p.spec)
            .map_err(|e| format!("cannot access spec `{}`: {e}", p.spec))?;
        let root_path = match &p.root {
            Some(r) => {
                Some(fs::canonicalize(r).map_err(|e| format!("cannot access root `{r}`: {e}"))?)
            }
            None => None,
        };
        let (entry, cache_hit) =
            self.get_or_compile(&p.spec, p.model.as_deref(), p.root.as_deref(), None)?;
        let spec = entry.spec_display.clone();
        let model = entry.model_name.clone();
        let source = entry.source.clone();
        let program = entry.program.clone();
        let session = Session::open(&program, &TraceOptions::default()).map_err(|o| match o {
            TraceOutcome::Error { message, .. } => message,
            other => format!("failed to open session: {other:?}"),
        })?;
        let initial_mark = session.mark();
        let id = format!("sess-{}", self.next_session_id);
        self.next_session_id += 1;
        let now = Instant::now();
        self.sessions.insert(
            id.clone(),
            LiveSession {
                id: id.clone(),
                name: p.name,
                spec: spec.clone(),
                spec_path,
                root_path,
                model: model.clone(),
                source,
                program,
                session,
                opened_at: now,
                last_touched: now,
                events_ndjson: String::new(),
                history_lines: Vec::new(),
                history_actions: Vec::new(),
                checkpoints: vec![initial_mark],
                status: "active".to_owned(),
                last_outcome: None,
                action_hits: HashMap::new(),
                rng_state: 0x517c_c1b7_2722_0a95 ^ self.next_session_id,
            },
        );
        Ok(SessionOpenResult { session_id: id, spec, model, cache_hit })
    }

    fn handle_session_state(
        &mut self,
        p: SessionStateParams,
    ) -> Result<SessionStateResult, String> {
        let sess = self
            .sessions
            .get_mut(&p.session_id)
            .ok_or_else(|| format!("unknown session `{}`", p.session_id))?;
        sess.last_touched = Instant::now();
        let matched = sess.session.matched();
        let (state, initial_states, history) = if matched == 0 {
            let inits = sess
                .session
                .initial_states(16)
                .map_err(|o| match o {
                    TraceOutcome::Error { message, .. } => message,
                    other => format!("failed to enumerate initial states: {other:?}"),
                })?
                .into_iter()
                .map(|st| report_json::state_json(&sess.program, &st, p.include_ghost))
                .collect::<Vec<_>>();
            (None, inits, Vec::new())
        } else {
            let behavior = sess.session.behavior().map_err(|o| match o {
                TraceOutcome::Error { message, .. } => message,
                other => format!("failed to reconstruct session behavior: {other:?}"),
            })?;
            let current = behavior
                .last()
                .map(|m| report_json::state_json(&sess.program, &m.state, p.include_ghost));
            let hist = if p.include_history {
                behavior
                    .iter()
                    .enumerate()
                    .map(|(idx, m)| SessionHistoryEntry {
                        step: idx + 1,
                        action: m
                            .state
                            .action
                            .and_then(|aid| sess.program.actions.get(aid.index()))
                            .map(|a| a.name.clone()),
                        args: m
                            .state
                            .args
                            .iter()
                            .map(|v| report_json::value_json(&sess.program, v))
                            .collect(),
                        state: report_json::state_json(&sess.program, &m.state, p.include_ghost),
                    })
                    .collect()
            } else {
                Vec::new()
            };
            (current, Vec::new(), hist)
        };
        let action_hits =
            sess.action_hits.iter().map(|(k, v)| (k.clone(), *v)).collect::<BTreeMap<_, _>>();
        Ok(SessionStateResult {
            session_id: sess.id.clone(),
            spec: sess.spec.clone(),
            model: sess.model.clone(),
            matched,
            status: sess.status.clone(),
            state,
            initial_states,
            history,
            action_hits,
        })
    }

    fn handle_session_step(&mut self, p: SessionStepParams) -> Result<SessionStepResult, String> {
        let started = Instant::now();
        let sess = self
            .sessions
            .get_mut(&p.session_id)
            .ok_or_else(|| format!("unknown session `{}`", p.session_id))?;
        sess.last_touched = Instant::now();
        let choice = p.choice.unwrap_or(0);

        let wants_init_only =
            p.action.as_deref().is_some_and(|a| a == "init" || a.ends_with("::init"));

        // If the session hasn't been initialized yet:
        // - When no action is specified or action is `init`, initialize to the `choice`-th initial state.
        // - When a step action is specified directly, auto-initialize to initial state 0 and then step.
        if sess.session.matched() == 0 {
            let inits = sess.session.initial_states(64).map_err(|o| match o {
                TraceOutcome::Error { message, .. } => message,
                other => format!("failed to enumerate initial states: {other:?}"),
            })?;
            if inits.is_empty() {
                return Err("model has no valid initial states".into());
            }
            let init_idx =
                if p.action.is_none() || wants_init_only { choice.min(inits.len() - 1) } else { 0 };
            let init_state = &inits[init_idx];
            let state_val = report_json::state_json(&sess.program, init_state, true);
            let event_line = serde_json::to_string(&json!({ "state": state_val }))
                .map_err(|e| format!("serialize init event: {e}"))?;
            let event =
                spock_types::trace_json_event(&sess.program, "<session>", &event_line, 1, true)
                    .map_err(|diag| {
                        spock_report::diagnostics(&[diag], "<session>", &event_line, false)
                    })?;
            match sess.session.push(&event) {
                Ok(_) => {
                    sess.events_ndjson = event_line.clone();
                    sess.history_lines.push(event_line);
                    sess.history_actions.push(None);
                    sess.checkpoints.push(sess.session.mark());
                }
                Err(report) => {
                    let outcome = format_trace_outcome(&report.outcome);
                    sess.status = "violated".to_owned();
                    sess.last_outcome = Some(outcome.clone());
                    let id = sess.id.clone();
                    let matched = sess.session.matched();
                    let spec = sess.spec.clone();
                    let model = sess.model.clone();
                    let out_state =
                        report_json::state_json(&sess.program, init_state, p.include_ghost);
                    self.record_violation("session.step", &spec, &model, &outcome, &outcome);
                    return Ok(SessionStepResult {
                        session_id: id,
                        matched,
                        accepted: false,
                        action: Some("init".into()),
                        args: Vec::new(),
                        state: Some(out_state),
                        outcome: outcome.clone(),
                        error: Some(outcome),
                        enabled_count: 0,
                        elapsed_ms: started.elapsed().as_secs_f64() * 1000.0,
                    });
                }
            }
            if p.action.is_none() || wants_init_only {
                let enabled_count = sess.session.enabled_steps(256).map(|s| s.len()).unwrap_or(0);
                let out_state = report_json::state_json(&sess.program, init_state, p.include_ghost);
                return Ok(SessionStepResult {
                    session_id: sess.id.clone(),
                    matched: sess.session.matched(),
                    accepted: true,
                    action: Some("init".into()),
                    args: Vec::new(),
                    state: Some(out_state),
                    outcome: "matches".into(),
                    error: None,
                    enabled_count,
                    elapsed_ms: started.elapsed().as_secs_f64() * 1000.0,
                });
            }
        }

        let enabled = sess.session.enabled_steps(256).map_err(|o| match o {
            TraceOutcome::Error { message, .. } => message,
            other => format!("failed to enumerate enabled steps: {other:?}"),
        })?;
        if enabled.is_empty() {
            return Ok(SessionStepResult {
                session_id: sess.id.clone(),
                matched: sess.session.matched(),
                accepted: false,
                action: p.action,
                args: p.args,
                state: None,
                outcome: "deadlock".into(),
                error: Some("no enabled actions from current state (deadlock)".into()),
                enabled_count: 0,
                elapsed_ms: started.elapsed().as_secs_f64() * 1000.0,
            });
        }

        let matches: Vec<usize> = enabled
            .iter()
            .enumerate()
            .filter(|(_, st)| {
                let action_ok = match p.action.as_deref() {
                    None => true,
                    Some(req) => {
                        st.action_name == req || st.action_name.ends_with(&format!("::{req}"))
                    }
                };
                if !action_ok {
                    return false;
                }
                if p.args.is_empty() {
                    return true;
                }
                let rendered_args: Vec<Value> =
                    st.args.iter().map(|v| report_json::value_json(&sess.program, v)).collect();
                rendered_args == p.args
            })
            .map(|(i, _)| i)
            .collect();

        if matches.is_empty() {
            let available: Vec<String> =
                enabled.iter().take(12).map(|s| s.action_name.clone()).collect();
            return Err(format!(
                "action `{}` with args {:?} is not enabled from current state (enabled: {})",
                p.action.as_deref().unwrap_or("<any>"),
                p.args,
                available.join(", ")
            ));
        }

        let chosen_idx = matches.get(choice).copied().unwrap_or(matches[0]);
        let chosen = &enabled[chosen_idx];
        let chosen_action = chosen.action_name.clone();
        let chosen_args: Vec<Value> =
            chosen.args.iter().map(|v| report_json::value_json(&sess.program, v)).collect();
        let state_full = report_json::state_json(&sess.program, &chosen.next_state, true);
        let state_out = report_json::state_json(&sess.program, &chosen.next_state, p.include_ghost);
        let event_obj = if chosen_args.is_empty() {
            json!({ "action": chosen_action, "state": state_full })
        } else {
            json!({ "action": chosen_action, "args": chosen_args, "state": state_full })
        };
        let event_line =
            serde_json::to_string(&event_obj).map_err(|e| format!("serialize step event: {e}"))?;
        let line_no = (sess.session.matched() + 1) as u32;
        let event =
            spock_types::trace_json_event(&sess.program, "<session>", &event_line, line_no, false)
                .map_err(|diag| {
                    spock_report::diagnostics(&[diag], "<session>", &event_line, false)
                })?;

        match sess.session.push(&event) {
            Ok(_) => {
                if !sess.events_ndjson.is_empty() {
                    sess.events_ndjson.push('\n');
                }
                sess.events_ndjson.push_str(&event_line);
                sess.history_lines.push(event_line);
                sess.history_actions.push(Some(chosen_action.clone()));
                sess.checkpoints.push(sess.session.mark());
                *sess.action_hits.entry(chosen_action.clone()).or_insert(0) += 1;
                let next_enabled = sess.session.enabled_steps(256).map(|s| s.len()).unwrap_or(0);
                Ok(SessionStepResult {
                    session_id: sess.id.clone(),
                    matched: sess.session.matched(),
                    accepted: true,
                    action: Some(chosen_action),
                    args: chosen_args,
                    state: Some(state_out),
                    outcome: "matches".into(),
                    error: None,
                    enabled_count: next_enabled,
                    elapsed_ms: started.elapsed().as_secs_f64() * 1000.0,
                })
            }
            Err(report) => {
                let outcome = format_trace_outcome(&report.outcome);
                let mut combined = sess.events_ndjson.clone();
                if !combined.is_empty() {
                    combined.push('\n');
                }
                combined.push_str(&event_line);
                let rendered = spock_types::trace(&sess.program, "<session>", &combined)
                    .ok()
                    .map(|trace| {
                        let sources = Sources {
                            spec: &sess.spec,
                            source: &sess.source,
                            program: &sess.program,
                            files: &spock_report::Disk,
                            color: false,
                        };
                        let file = TraceFile { path: "<session>", text: &combined, trace: &trace };
                        spock_report::trace(&sources, &file, &report)
                    })
                    .unwrap_or_else(|| outcome.clone());
                sess.status = "violated".to_owned();
                sess.last_outcome = Some(outcome.clone());
                let id = sess.id.clone();
                let matched = sess.session.matched();
                let spec = sess.spec.clone();
                let model = sess.model.clone();
                self.record_violation("session.step", &spec, &model, &outcome, &rendered);
                Ok(SessionStepResult {
                    session_id: id,
                    matched,
                    accepted: false,
                    action: Some(chosen_action),
                    args: chosen_args,
                    state: Some(state_out),
                    outcome,
                    error: Some(rendered),
                    enabled_count: 0,
                    elapsed_ms: started.elapsed().as_secs_f64() * 1000.0,
                })
            }
        }
    }

    fn handle_session_rewind(
        &mut self,
        p: SessionRewindParams,
    ) -> Result<SessionRewindResult, String> {
        let sess = self
            .sessions
            .get_mut(&p.session_id)
            .ok_or_else(|| format!("unknown session `{}`", p.session_id))?;
        sess.last_touched = Instant::now();
        let from_step = sess.session.matched();
        let target = match p.to_step {
            Some(t) => {
                if t > from_step {
                    return Err(format!(
                        "cannot rewind forward to step {t} (session is at step {from_step})"
                    ));
                }
                t
            }
            None => from_step.saturating_sub(p.steps_back.unwrap_or(1)),
        };
        let mark = sess
            .checkpoints
            .get(target)
            .cloned()
            .ok_or_else(|| format!("no checkpoint recorded for step {target}"))?;
        sess.session.rewind(mark);
        sess.checkpoints.truncate(target + 1);
        sess.history_lines.truncate(target);
        sess.history_actions.truncate(target);
        sess.events_ndjson = sess.history_lines.join("\n");
        sess.action_hits.clear();
        for act in sess.history_actions.iter().flatten() {
            *sess.action_hits.entry(act.clone()).or_insert(0) += 1;
        }
        sess.status = "active".to_owned();
        sess.last_outcome = None;

        let state = if target == 0 {
            None
        } else {
            sess.session.behavior().ok().and_then(|b| {
                b.last().map(|m| report_json::state_json(&sess.program, &m.state, p.include_ghost))
            })
        };

        Ok(SessionRewindResult {
            session_id: sess.id.clone(),
            from_step,
            to_step: target,
            status: sess.status.clone(),
            state,
        })
    }

    fn handle_session_eval(&mut self, p: SessionEvalParams) -> Result<SessionEvalResult, String> {
        let expr = p.expr.trim();
        if expr.is_empty() {
            return Err("expression must not be empty".into());
        }
        let sess = self
            .sessions
            .get_mut(&p.session_id)
            .ok_or_else(|| format!("unknown session `{}`", p.session_id))?;
        sess.last_touched = Instant::now();
        let matched = sess.session.matched();
        let state = if matched == 0 {
            let inits = sess.session.initial_states(1).map_err(|o| match o {
                TraceOutcome::Error { message, .. } => message,
                other => format!("failed to enumerate initial state for eval: {other:?}"),
            })?;
            inits
                .into_iter()
                .next()
                .ok_or_else(|| "model has no valid initial states".to_owned())?
        } else {
            let behavior = sess.session.behavior().map_err(|o| match o {
                TraceOutcome::Error { message, .. } => message,
                other => format!("failed to inspect current state for eval: {other:?}"),
            })?;
            behavior
                .into_iter()
                .last()
                .map(|m| m.state)
                .ok_or_else(|| "session has no current state".to_owned())?
        };

        let (ty_str, value_json, rendered) = eval_expr_on_state(
            &sess.spec_path,
            sess.root_path.as_deref(),
            &sess.source,
            &sess.model,
            &sess.program,
            &state,
            expr,
        )?;
        Ok(SessionEvalResult {
            session_id: sess.id.clone(),
            matched,
            expr: expr.to_owned(),
            ty: ty_str,
            value: value_json,
            rendered,
        })
    }

    fn handle_session_steps(
        &mut self,
        p: SessionStepsParams,
    ) -> Result<SessionStepsResult, String> {
        let sess = self
            .sessions
            .get_mut(&p.session_id)
            .ok_or_else(|| format!("unknown session `{}`", p.session_id))?;
        sess.last_touched = Instant::now();
        let limit = p.limit.unwrap_or(64).clamp(1, 512);
        let raw = sess.session.enabled_steps(limit).map_err(|o| match o {
            TraceOutcome::Error { message, .. } => message,
            other => format!("failed to enumerate enabled steps: {other:?}"),
        })?;
        let steps: Vec<EnabledStepInfo> = raw
            .into_iter()
            .map(|st| EnabledStepInfo {
                action: st.action_name,
                args: st.args.iter().map(|v| report_json::value_json(&sess.program, v)).collect(),
                next_state: p.include_next_state.then(|| {
                    report_json::state_json(&sess.program, &st.next_state, p.include_ghost)
                }),
            })
            .collect();
        Ok(SessionStepsResult {
            session_id: sess.id.clone(),
            matched: sess.session.matched(),
            deadlock: steps.is_empty(),
            steps,
        })
    }

    fn handle_session_choose(
        &mut self,
        p: SessionChooseParams,
    ) -> Result<SessionChooseResult, String> {
        let sess = self
            .sessions
            .get_mut(&p.session_id)
            .ok_or_else(|| format!("unknown session `{}`", p.session_id))?;
        sess.last_touched = Instant::now();
        if let Some(seed) = p.seed {
            sess.rng_state ^= seed.wrapping_mul(0x9e37_79b9_7f4a_7c15);
        }
        let raw = sess.session.enabled_steps(256).map_err(|o| match o {
            TraceOutcome::Error { message, .. } => message,
            other => format!("failed to enumerate enabled steps: {other:?}"),
        })?;
        let enabled_count = raw.len();
        if raw.is_empty() {
            return Ok(SessionChooseResult {
                session_id: sess.id.clone(),
                matched: sess.session.matched(),
                deadlock: true,
                step: None,
                enabled_count: 0,
            });
        }
        let strategy = p.strategy.as_deref().unwrap_or("coverage");
        let idx = match strategy {
            "random" => next_rng_index(&mut sess.rng_state, raw.len()),
            "coverage" => {
                let mut best = usize::MAX;
                let mut candidates = Vec::new();
                for (i, st) in raw.iter().enumerate() {
                    let hits = sess.action_hits.get(&st.action_name).copied().unwrap_or(0);
                    if hits < best {
                        best = hits;
                        candidates.clear();
                        candidates.push(i);
                    } else if hits == best {
                        candidates.push(i);
                    }
                }
                candidates[next_rng_index(&mut sess.rng_state, candidates.len())]
            }
            other => {
                return Err(format!(
                    "unknown choose strategy `{other}` (expected `coverage` or `random`)"
                ));
            }
        };
        let chosen = &raw[idx];
        *sess.action_hits.entry(chosen.action_name.clone()).or_insert(0) += 1;
        let info = EnabledStepInfo {
            action: chosen.action_name.clone(),
            args: chosen.args.iter().map(|v| report_json::value_json(&sess.program, v)).collect(),
            next_state: p
                .include_next_state
                .then(|| report_json::state_json(&sess.program, &chosen.next_state, false)),
        };
        Ok(SessionChooseResult {
            session_id: sess.id.clone(),
            matched: sess.session.matched(),
            deadlock: false,
            step: Some(info),
            enabled_count,
        })
    }

    fn handle_session_push(&mut self, p: SessionPushParams) -> Result<SessionPushResult, String> {
        let started = Instant::now();
        let sess = self
            .sessions
            .get_mut(&p.session_id)
            .ok_or_else(|| format!("unknown session `{}`", p.session_id))?;
        sess.last_touched = Instant::now();
        let line = p.event_json.trim();
        let is_first = sess.session.matched() == 0;
        let line_no = (sess.session.matched() + 1) as u32;
        let event =
            spock_types::trace_json_event(&sess.program, "<session>", line, line_no, is_first)
                .map_err(|diag| spock_report::diagnostics(&[diag], "<session>", line, false))?;
        match sess.session.push(&event) {
            Ok(candidates) => {
                if !sess.events_ndjson.is_empty() {
                    sess.events_ndjson.push('\n');
                }
                sess.events_ndjson.push_str(line);
                sess.history_lines.push(line.to_owned());
                let pushed_action = event
                    .action
                    .as_ref()
                    .and_then(|(aid, _)| sess.program.actions.get(aid.index()))
                    .map(|a| a.name.clone());
                if let Some(act_name) = &pushed_action {
                    *sess.action_hits.entry(act_name.clone()).or_insert(0) += 1;
                }
                sess.history_actions.push(pushed_action);
                sess.checkpoints.push(sess.session.mark());
                Ok(SessionPushResult {
                    session_id: sess.id.clone(),
                    accepted: true,
                    matched: sess.session.matched(),
                    candidate_states: candidates,
                    outcome: "matches".to_owned(),
                    error: None,
                    elapsed_ms: started.elapsed().as_secs_f64() * 1000.0,
                })
            }
            Err(report) => {
                let outcome = match &report.outcome {
                    TraceOutcome::InvariantViolated { name, .. } => {
                        format!("invariant_violated:{name}")
                    }
                    TraceOutcome::PropertyViolated { name, .. } => {
                        format!("property_violated:{name}")
                    }
                    TraceOutcome::Diverges { at, .. } => format!("diverges_at_event_{at}"),
                    TraceOutcome::Error { message, .. } => format!("error:{message}"),
                    TraceOutcome::Matches { .. } => "matches".to_owned(),
                };
                let mut combined = sess.events_ndjson.clone();
                if !combined.is_empty() {
                    combined.push('\n');
                }
                combined.push_str(line);
                let rendered = spock_types::trace(&sess.program, "<session>", &combined)
                    .ok()
                    .map(|trace| {
                        let sources = Sources {
                            spec: &sess.spec,
                            source: &sess.source,
                            program: &sess.program,
                            files: &spock_report::Disk,
                            color: false,
                        };
                        let file = TraceFile { path: "<session>", text: &combined, trace: &trace };
                        spock_report::trace(&sources, &file, &report)
                    })
                    .unwrap_or_else(|| outcome.clone());
                sess.status = "violated".to_owned();
                sess.last_outcome = Some(outcome.clone());
                let spec = sess.spec.clone();
                let model = sess.model.clone();
                let matched = sess.session.matched();
                let id = sess.id.clone();
                self.record_violation("session.push", &spec, &model, &outcome, &rendered);
                Ok(SessionPushResult {
                    session_id: id,
                    accepted: false,
                    matched,
                    candidate_states: 0,
                    outcome,
                    error: Some(rendered),
                    elapsed_ms: started.elapsed().as_secs_f64() * 1000.0,
                })
            }
        }
    }

    fn handle_session_finish(
        &mut self,
        p: SessionFinishParams,
    ) -> Result<SessionFinishResult, String> {
        let mut sess = self
            .sessions
            .remove(&p.session_id)
            .ok_or_else(|| format!("unknown session `{}`", p.session_id))?;
        let matched = sess.session.matched();
        let mut coverage: Option<TraceCoverage> = None;
        let mut coverage_errors: Vec<String> = Vec::new();
        let mut reconstruction_failed = false;

        if sess.status == "active" {
            if matched == 0 {
                let empty_cov = TraceCoverage::of(&sess.program, &spock_ir::Trace::default(), &[]);
                coverage_errors = evaluate_coverage_gates(
                    &empty_cov,
                    p.require_all_actions,
                    &p.require_actions,
                    p.require_all_fields,
                    &p.require_fields,
                    p.max_stutters,
                );
                coverage = Some(empty_cov);
            } else {
                let behavior = sess.session.behavior();
                let trace = spock_types::trace(&sess.program, "<session>", &sess.events_ndjson);
                match (trace, behavior) {
                    (Ok(t), Ok(b)) => {
                        let cov = TraceCoverage::of(&sess.program, &t, &b);
                        coverage_errors = evaluate_coverage_gates(
                            &cov,
                            p.require_all_actions,
                            &p.require_actions,
                            p.require_all_fields,
                            &p.require_fields,
                            p.max_stutters,
                        );
                        coverage = Some(cov);
                    }
                    (trace_res, behavior_res) => {
                        reconstruction_failed = true;
                        let mut reasons = Vec::new();
                        if let Err(diags) = trace_res {
                            reasons.push(format!(
                                "trace parse failed ({} diagnostic(s))",
                                diags.len()
                            ));
                        }
                        if let Err(err) = behavior_res {
                            reasons.push(format!("behavior reconstruction failed: {err:?}"));
                        }
                        coverage_errors.push(format!(
                            "failed to reconstruct trace/behavior for coverage: {}",
                            reasons.join("; ")
                        ));
                    }
                }
            }
        }
        let passed =
            sess.status == "active" && !reconstruction_failed && coverage_errors.is_empty();
        let status = if passed {
            "passed".to_owned()
        } else if reconstruction_failed {
            "error".to_owned()
        } else if !coverage_errors.is_empty() {
            "coverage_failed".to_owned()
        } else {
            sess.last_outcome.unwrap_or(sess.status)
        };
        Ok(SessionFinishResult {
            session_id: sess.id,
            passed,
            matched,
            status,
            coverage: coverage.map(coverage_to_summary),
            coverage_errors,
        })
    }
}

fn next_rng_index(state: &mut u64, len: usize) -> usize {
    *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    let val = z ^ (z >> 31);
    if len <= 1 { 0 } else { (val as usize) % len }
}

fn coverage_to_summary(c: TraceCoverage) -> CoverageSummary {
    CoverageSummary {
        actions: c.actions,
        leaf_actions: c.leaf_actions,
        missing_actions: c.missing_actions,
        observed_fields: c.observed_fields,
        spec_fields: c.spec_fields,
        missing_fields: c.missing_fields,
        stutters: c.stutters,
    }
}

fn field_is_observed(cov: &TraceCoverage, wanted: &str) -> bool {
    if cov.observed_fields.iter().any(|f| f == wanted) {
        return true;
    }
    let prefix = format!("{wanted}.");
    let matching: Vec<&String> =
        cov.spec_fields.iter().filter(|f| f.starts_with(&prefix)).collect();
    !matching.is_empty()
        && matching.iter().all(|leaf| cov.observed_fields.iter().any(|obs| obs == *leaf))
}

fn action_matches(observed: &[String], req: &str) -> bool {
    if observed.iter().any(|name| name == req) {
        return true;
    }
    let suffix = format!("::{req}");
    observed.iter().any(|name| name.ends_with(&suffix))
}

pub fn evaluate_coverage_gates(
    cov: &TraceCoverage,
    require_all_actions: bool,
    require_actions: &[String],
    require_all_fields: bool,
    require_fields: &[String],
    max_stutters: Option<usize>,
) -> Vec<String> {
    let mut errors = Vec::new();
    let mut missing_actions = Vec::new();
    if require_all_actions {
        for a in &cov.missing_actions {
            if !missing_actions.contains(a) {
                missing_actions.push(a.clone());
            }
        }
    }
    for wanted in require_actions {
        if !action_matches(&cov.actions, wanted) && !missing_actions.contains(wanted) {
            missing_actions.push(wanted.clone());
        }
    }
    if !missing_actions.is_empty() {
        let covered = cov.leaf_actions.len().saturating_sub(cov.missing_actions.len());
        errors.push(format!(
            "actions covered {covered}/{}: missing {}",
            cov.leaf_actions.len(),
            missing_actions.join(", ")
        ));
    }

    let mut missing_fields = Vec::new();
    if require_all_fields {
        for f in &cov.missing_fields {
            if !missing_fields.contains(f) {
                missing_fields.push(f.clone());
            }
        }
    }
    for wanted in require_fields {
        if !field_is_observed(cov, wanted) && !missing_fields.contains(wanted) {
            missing_fields.push(wanted.clone());
        }
    }
    if !missing_fields.is_empty() {
        let covered = cov.spec_fields.len().saturating_sub(cov.missing_fields.len());
        errors.push(format!(
            "state fields observed {covered}/{}: never observed {}",
            cov.spec_fields.len(),
            missing_fields.join(", ")
        ));
    }

    if let Some(max) = max_stutters
        && cov.stutters > max
    {
        errors.push(format!("stutters {} exceeded --max-stutters {max}", cov.stutters));
    }
    errors
}

struct RecordingFiles {
    deps: Mutex<BTreeSet<PathBuf>>,
}

impl RecordingFiles {
    fn new(entry: &Path) -> Self {
        let mut set = BTreeSet::new();
        set.insert(fs::canonicalize(entry).unwrap_or_else(|_| entry.to_path_buf()));
        Self { deps: Mutex::new(set) }
    }

    fn record(&self, path: &str) {
        let canon = fs::canonicalize(path).unwrap_or_else(|_| PathBuf::from(path));
        if canon.is_file()
            && let Ok(mut guard) = self.deps.lock()
        {
            guard.insert(canon);
        }
    }

    fn into_deps(self) -> Vec<PathBuf> {
        self.deps.into_inner().map(|s| s.into_iter().collect()).unwrap_or_default()
    }
}

impl spock_syntax::Files for RecordingFiles {
    fn read_optional(&self, path: &str) -> Result<Option<String>, String> {
        self.read(path).map(Some)
    }

    fn read(&self, path: &str) -> Result<String, String> {
        let text = spock_report::Disk.read(path)?;
        self.record(path);
        Ok(text)
    }

    fn identity(
        &self,
        path: &str,
    ) -> Result<spock_syntax::FileIdentity, spock_syntax::FileIdentityError> {
        let id = spock_report::Disk.identity(path)?;
        self.record(path);
        Ok(id)
    }
}

fn dependencies_unchanged(entry: &CachedModel) -> bool {
    !entry.dependencies.is_empty()
        && entry
            .dependencies
            .iter()
            .all(|(path, expected)| file_fingerprint(path).ok().as_ref() == Some(expected))
}

fn load_program_with_deps(
    spec_path: &Path,
    model: Option<&str>,
    root: Option<&Path>,
) -> Result<(String, spock_types::Loaded, Vec<PathBuf>), String> {
    let spec_str = spec_path.to_string_lossy().to_string();
    let source =
        fs::read_to_string(spec_path).map_err(|e| format!("failed to read `{spec_str}`: {e}"))?;
    let source_root = match root {
        Some(dir) => spock_types::SourceRoot::new(dir),
        None => spock_types::SourceRoot::infer_on_disk(&spec_str)
            .map_err(|e| format!("source root for `{spec_str}`: {e}"))?,
    };
    let recorder = RecordingFiles::new(spec_path);
    let loaded = spock_types::load_entry(
        spock_types::Entry {
            path: &spec_str,
            source: &source,
            root: &source_root,
            files: &recorder,
        },
        model,
        spock_types::Constants::Bound,
    )
    .map_err(|diags| spock_report::diagnostics(&diags, &spec_str, &source, false))?;
    Ok((source, loaded, recorder.into_deps()))
}

fn file_fingerprint(path: &Path) -> Result<[u8; 32], String> {
    let bytes = fs::read(path).map_err(|e| format!("read {}: {e}", path.display()))?;
    Ok(*blake3::hash(&bytes).as_bytes())
}

fn collect_spock_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let Ok(ft) = entry.file_type() else {
            continue;
        };
        let p = entry.path();
        if ft.is_dir() {
            let name = p.file_name().and_then(|n| n.to_str()).unwrap_or("");
            if !name.starts_with('.') && name != "target" && name != "node_modules" {
                collect_spock_files(&p, out);
            }
        } else if (ft.is_file() || (ft.is_symlink() && p.is_file()))
            && p.extension().and_then(|e| e.to_str()) == Some("spock")
        {
            out.push(p);
        }
    }
}

/// Returns true only for filesystem mutations (create/modify/remove).
///
/// On Linux `inotify`, `notify` also delivers `EventKind::Access` (`Open` / `Read` /
/// `Close(NoWrite)`) whenever `spockd` itself or a client reads a watched `.spock` file.
/// Forwarding access events would trigger an unbounded self-recompilation loop.
fn is_mutation_event(kind: &EventKind) -> bool {
    matches!(kind, EventKind::Create(_) | EventKind::Modify(_) | EventKind::Remove(_))
}

fn from_val<T: serde::de::DeserializeOwned>(v: Value) -> Result<T, String> {
    serde_json::from_value(v).map_err(|e| format!("invalid RPC params: {e}"))
}

fn to_val<T: serde::Serialize>(v: T) -> Result<Value, String> {
    serde_json::to_value(v).map_err(|e| format!("encode RPC result: {e}"))
}

fn format_trace_outcome(outcome: &TraceOutcome) -> String {
    match outcome {
        TraceOutcome::InvariantViolated { name, .. } => format!("invariant_violated:{name}"),
        TraceOutcome::PropertyViolated { name, .. } => format!("property_violated:{name}"),
        TraceOutcome::Diverges { at, .. } => format!("diverges_at_event_{at}"),
        TraceOutcome::Error { message, .. } => format!("error:{message}"),
        TraceOutcome::Matches { .. } => "matches".to_owned(),
    }
}

fn eval_expr_on_state(
    spec_path: &Path,
    root: Option<&Path>,
    source: &str,
    model_name: &str,
    program: &Program,
    state: &spock_engine::State,
    expr: &str,
) -> Result<(String, Value, String), String> {
    let state_def = program.def(program.state);
    let state_name = &state_def.name;
    let state_expr = spock_expr_for_state(program, state)?;
    let bindings = extract_model_bindings(source, model_name);
    let spec_str = spec_path.to_string_lossy().to_string();
    let source_root = match root {
        Some(dir) => spock_types::SourceRoot::new(dir),
        None => spock_types::SourceRoot::infer_on_disk(&spec_str)
            .map_err(|e| format!("source root for `{spec_str}`: {e}"))?,
    };

    let build_source = |ret_ty: &str| -> String {
        format!(
            "{source}\n\n\
             impl {state_name} {{\n\
                 fn __spock_repl_eval(self) -> {ret_ty} {{\n\
                     ({expr})\n\
                 }}\n\
             }}\n\
             struct __SpockReplResult {{\n\
                 value: {ret_ty},\n\
             }}\n\
             impl __SpockReplResult {{\n\
                 action __repl_init() -> __SpockReplResult {{\n\
                     let __s: {state_name} = {state_expr};\n\
                     __SpockReplResult {{ value: __s.__spock_repl_eval() }}\n\
                 }}\n\
                 action __repl_next(self) -> __SpockReplResult {{ self }}\n\
             }}\n\
             model __spock_repl_eval_model {{\n\
                 {bindings}\n\
                 init = __SpockReplResult::__repl_init;\n\
                 next = __SpockReplResult::__repl_next;\n\
                 deadlock = false;\n\
             }}\n"
        )
    };

    let try_lower = |ret_ty: &str| -> Result<(Program, String), Vec<spock_syntax::Diagnostic>> {
        let synth = build_source(ret_ty);
        let loaded = spock_types::load_entry(
            spock_types::Entry {
                path: &spec_str,
                source: &synth,
                root: &source_root,
                files: &spock_report::Disk,
            },
            Some("__spock_repl_eval_model"),
            spock_types::Constants::Bound,
        )?;
        Ok((loaded.program, ret_ty.to_owned()))
    };

    let (eval_program, ty_str) = match try_lower("Bool") {
        Ok(ok) => ok,
        Err(diags) => {
            if let Some(inferred) = extract_found_type_from_diags(&diags) {
                match try_lower(&inferred) {
                    Ok(ok) => ok,
                    Err(diags2) => {
                        let synth = build_source(&inferred);
                        return Err(spock_report::diagnostics(&diags2, &spec_str, &synth, false));
                    }
                }
            } else {
                let synth = build_source("Bool");
                return Err(spock_report::diagnostics(&diags, &spec_str, &synth, false));
            }
        }
    };

    let mut eval_sess =
        Session::open(&eval_program, &TraceOptions::default()).map_err(|o| match o {
            TraceOutcome::Error { message, .. } => message,
            other => format!("failed to compile eval expression: {other:?}"),
        })?;
    let states = eval_sess.initial_states(1).map_err(|o| match o {
        TraceOutcome::Error { message, .. } => message,
        other => format!("failed to evaluate expression: {other:?}"),
    })?;
    let val =
        states.into_iter().next().and_then(|st| st.fields.into_iter().next()).ok_or_else(|| {
            "expression produced no value (a `require` guard may have failed)".to_owned()
        })?;
    let val_ty = match &eval_program.def(eval_program.state).kind {
        TypeDefKind::Struct(fields) => fields.first().map(|f| f.ty),
        _ => None,
    };
    let val_json = report_json::value_json(&eval_program, &val);
    let rendered = match val_ty {
        Some(ty) => {
            spock_expr_for_value(&eval_program, ty, &val).unwrap_or_else(|_| val_json.to_string())
        }
        None => val_json.to_string(),
    };
    Ok((ty_str, val_json, rendered))
}

fn extract_found_type_from_diags(diags: &[spock_syntax::Diagnostic]) -> Option<String> {
    for d in diags {
        let msg = d.message.as_str();
        for prefix in ["expected `Bool`, found ", "expected Bool, found "] {
            if let Some(rest) = msg.strip_prefix(prefix) {
                let candidate = rest
                    .split('\n')
                    .next()
                    .unwrap_or(rest)
                    .split(": ")
                    .next()
                    .unwrap_or(rest)
                    .trim()
                    .trim_matches('`');
                if !candidate.is_empty()
                    && !candidate.starts_with("an empty")
                    && !candidate.starts_with("a ")
                {
                    return Some(candidate.to_owned());
                }
            }
        }
    }
    None
}

fn extract_model_bindings(source: &str, model_name: &str) -> String {
    let Ok(file) = spock_syntax::parse(source) else {
        return String::new();
    };
    let mut models: HashMap<&str, &spock_syntax::ast::ModelItem> = HashMap::new();
    for item in &file.items {
        if let spock_syntax::ast::Item::Model(m) = item {
            models.insert(m.name.text.as_str(), m);
        }
    }
    let mut chain = Vec::new();
    let mut cur = Some(model_name);
    let mut seen = BTreeSet::new();
    while let Some(name) = cur {
        if !seen.insert(name) {
            break;
        }
        if let Some(m) = models.get(name) {
            chain.push(*m);
            cur = m.base.as_ref().map(|b| b.text.as_str());
        } else {
            break;
        }
    }
    chain.reverse();
    let mut out = String::new();
    for m in chain {
        for entry in &m.entries {
            let span = match entry {
                spock_syntax::ast::ModelEntry::Atoms { span, .. }
                | spock_syntax::ast::ModelEntry::Type { span, .. }
                | spock_syntax::ast::ModelEntry::Const { span, .. } => Some(*span),
                _ => None,
            };
            if let Some(sp) = span {
                let lo = sp.lo as usize;
                let hi = sp.hi as usize;
                if hi <= source.len() && lo <= hi {
                    let snippet = source[lo..hi].trim();
                    out.push_str(snippet);
                    if !snippet.ends_with(';') {
                        out.push(';');
                    }
                    out.push('\n');
                }
            }
        }
    }
    out
}

fn spock_expr_for_state(program: &Program, state: &spock_engine::State) -> Result<String, String> {
    let def = program.def(program.state);
    let TypeDefKind::Struct(fields) = &def.kind else {
        return Err("state type is not a struct".into());
    };
    let mut parts = Vec::with_capacity(fields.len());
    for (field, val) in fields.iter().zip(&state.fields) {
        let rendered = spock_expr_for_value(program, field.ty, val)?;
        parts.push(format!("{}: {}", field.name, rendered));
    }
    Ok(format!("{} {{ {} }}", def.name, parts.join(", ")))
}

fn spock_expr_for_value(program: &Program, ty: Ty, val: &IrValue) -> Result<String, String> {
    match val {
        IrValue::Bool(b) => Ok(if *b { "true".into() } else { "false".into() }),
        IrValue::Int(n) => Ok(n.to_string()),
        IrValue::Atom(tid, idx) => match &program.def(*tid).kind {
            TypeDefKind::Atoms(names) => names
                .get(*idx as usize)
                .cloned()
                .ok_or_else(|| format!("atom index {idx} out of bounds")),
            _ => Err(format!("type {:?} is not an atom type", tid)),
        },
        IrValue::Struct(tid, field_vals) => {
            let def = program.def(*tid);
            let TypeDefKind::Struct(fields) = &def.kind else {
                return Err(format!("type {} is not a struct", def.name));
            };
            let mut parts = Vec::with_capacity(fields.len());
            for (f, v) in fields.iter().zip(field_vals) {
                parts.push(format!("{}: {}", f.name, spock_expr_for_value(program, f.ty, v)?));
            }
            Ok(format!("{} {{ {} }}", def.name, parts.join(", ")))
        }
        IrValue::Ctor(tid, ctor_idx, field_vals) => {
            let def = program.def(*tid);
            let TypeDefKind::Variant(ctors) = &def.kind else {
                return Err(format!("type {} is not a variant", def.name));
            };
            let ctor = ctors
                .get(*ctor_idx as usize)
                .ok_or_else(|| format!("ctor index {ctor_idx} out of bounds"))?;
            if ctor.fields.is_empty() {
                Ok(ctor.name.clone())
            } else if ctor.fields.iter().all(|f| f.name.chars().all(|c| c.is_ascii_digit())) {
                let mut parts = Vec::with_capacity(ctor.fields.len());
                for (f, v) in ctor.fields.iter().zip(field_vals) {
                    parts.push(spock_expr_for_value(program, f.ty, v)?);
                }
                Ok(format!("{}({})", ctor.name, parts.join(", ")))
            } else {
                let mut parts = Vec::with_capacity(ctor.fields.len());
                for (f, v) in ctor.fields.iter().zip(field_vals) {
                    parts.push(format!("{}: {}", f.name, spock_expr_for_value(program, f.ty, v)?));
                }
                Ok(format!("{} {{ {} }}", ctor.name, parts.join(", ")))
            }
        }
        IrValue::Tuple(items) => {
            let Type::Tuple(tys) = program.ty(ty) else {
                return Err("tuple value with non-tuple type".into());
            };
            let mut parts = Vec::with_capacity(items.len());
            for (t, v) in tys.iter().zip(items) {
                parts.push(spock_expr_for_value(program, *t, v)?);
            }
            Ok(format!("({})", parts.join(", ")))
        }
        IrValue::Set(items) => {
            let Type::Set(elem_ty) = program.ty(ty) else {
                return Err("set value with non-set type".into());
            };
            if items.is_empty() {
                Ok("{}".into())
            } else {
                let mut parts = Vec::with_capacity(items.len());
                for v in items {
                    parts.push(spock_expr_for_value(program, *elem_ty, v)?);
                }
                Ok(format!("{{ {} }}", parts.join(", ")))
            }
        }
        IrValue::Seq(items) => {
            let Type::Seq(elem_ty) = program.ty(ty) else {
                return Err("seq value with non-seq type".into());
            };
            let mut parts = Vec::with_capacity(items.len());
            for v in items {
                parts.push(spock_expr_for_value(program, *elem_ty, v)?);
            }
            Ok(format!("[{}]", parts.join(", ")))
        }
        IrValue::Map(entries) => {
            let Type::Map(k_ty, v_ty) = program.ty(ty) else {
                return Err("map value with non-map type".into());
            };
            if entries.is_empty() {
                Ok("{}".into())
            } else {
                let mut parts = Vec::with_capacity(entries.len());
                for (k, v) in entries {
                    parts.push(format!(
                        "{} -> {}",
                        spock_expr_for_value(program, *k_ty, k)?,
                        spock_expr_for_value(program, *v_ty, v)?
                    ));
                }
                Ok(format!("{{ {} }}", parts.join(", ")))
            }
        }
        IrValue::BitVec(bv) => Ok(format!("{bv}")),
        IrValue::Float(fv) => Ok(format!("{fv}")),
        IrValue::Rational(r) => {
            let s = format!("{r}");
            if let Some((num, den)) = s.split_once('/') {
                Ok(format!("Rational::from({num}, {den})"))
            } else {
                Ok(format!("Rational::from({s}, 1)"))
            }
        }
        IrValue::Char(c) => Ok(format!("{c:?}")),
        IrValue::String(s) => Ok(format!("{s:?}")),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use notify::event::{AccessKind, AccessMode, CreateKind, ModifyKind, RemoveKind};

    #[cfg(unix)]
    #[test]
    fn socket_lock_outlives_the_socket_while_a_daemon_shuts_down() {
        let tmp = tempfile::tempdir().unwrap();
        let socket = tmp.path().join("spockd.sock");
        let lock = socket_lock_path(&socket);
        assert!(socket_lock_is_free(&lock), "a missing lockfile is free");

        // A serving daemon holds the lock for its whole lifetime, including the
        // window after it unlinks the socket but before its threads join.
        let guard = acquire_socket_lock(&socket).unwrap();
        assert!(!socket_lock_is_free(&lock));
        let _ = fs::remove_file(&socket);
        assert!(!socket_lock_is_free(&lock), "the lock outlives the socket file");

        drop(guard);
        assert!(socket_lock_is_free(&lock));
    }

    #[test]
    fn watcher_ignores_read_access_events() {
        assert!(!is_mutation_event(&EventKind::Access(AccessKind::Open(AccessMode::Any))));
        assert!(!is_mutation_event(&EventKind::Access(AccessKind::Close(AccessMode::Read))));
        assert!(!is_mutation_event(&EventKind::Access(AccessKind::Read)));
        assert!(!is_mutation_event(&EventKind::Other));
        assert!(is_mutation_event(&EventKind::Create(CreateKind::File)));
        assert!(is_mutation_event(&EventKind::Modify(ModifyKind::Any)));
        assert!(is_mutation_event(&EventKind::Remove(RemoveKind::File)));
    }

    #[cfg(unix)]
    #[test]
    fn r4_c_07_collect_spock_files_ignores_directory_symlink_cycles() {
        let tmp = tempfile::tempdir().unwrap();
        let sub = tmp.path().join("sub");
        fs::create_dir_all(&sub).unwrap();
        let real = sub.join("a.spock");
        fs::write(&real, "struct S { x: Int }\n").unwrap();
        // Self-referencing directory symlink cycle!
        std::os::unix::fs::symlink(tmp.path(), sub.join("cycle_parent")).unwrap();
        std::os::unix::fs::symlink(&sub, sub.join("cycle_self")).unwrap();

        let mut out = Vec::new();
        collect_spock_files(tmp.path(), &mut out);
        assert_eq!(out, vec![real]);
    }

    #[test]
    fn r4_c_05_session_finish_fails_closed_on_zero_matched_and_reconstruction_error() {
        let tmp = tempfile::tempdir().unwrap();
        let spec = tmp.path().join("counter.spock");
        fs::write(
            &spec,
            r#"
struct S { x: Int }
impl S {
    action init() -> S { S { x: 0 } }
    action inc(self) -> S { require self.x < 2; S { x: self.x + 1 } }
    action next(self) -> S { self.inc() }
}
model m { init = S::init; next = S::next; deadlock = false; }
"#,
        )
        .unwrap();

        let now = Instant::now();
        let mut server = EngineState {
            socket: tmp.path().join("unit.sock"),
            max_memory_bytes: None,
            started_at: now,
            last_activity: now,
            requests_served: 0,
            prewarmed_count: 0,
            next_session_id: 1,
            next_violation_id: 1,
            cache: HashMap::new(),
            sessions: BTreeMap::new(),
            violations: VecDeque::new(),
            watched_dirs: BTreeMap::new(),
            watcher: None,
        };
        let open_res = server
            .handle_session_open(SessionOpenParams {
                spec: spec.to_string_lossy().into_owned(),
                model: Some("m".to_owned()),
                root: None,
                name: None,
            })
            .expect("session open");

        // 1. Finishing with 0 matched events and coverage gates enabled MUST fail closed.
        let fin = server
            .handle_session_finish(SessionFinishParams {
                session_id: open_res.session_id,
                require_all_actions: true,
                require_actions: vec!["inc".to_owned()],
                require_all_fields: true,
                require_fields: vec!["x".to_owned()],
                max_stutters: None,
            })
            .expect("session finish");
        assert!(!fin.passed, "enabled coverage gates with matched=0 must fail closed");
        assert_eq!(fin.status, "coverage_failed");
        assert!(!fin.coverage_errors.is_empty());
        let cov = fin.coverage.expect("empty coverage summary populated");
        assert!(cov.missing_actions.iter().any(|a| a.ends_with("inc")));
        assert!(cov.missing_fields.iter().any(|f| f == "x"));

        // 2. If matched > 0 and trace reconstruction fails, MUST record error and return passed: false.
        let open2 = server
            .handle_session_open(SessionOpenParams {
                spec: spec.to_string_lossy().into_owned(),
                model: Some("m".to_owned()),
                root: None,
                name: None,
            })
            .expect("session open 2");
        let push = server
            .handle_session_push(SessionPushParams {
                session_id: open2.session_id.clone(),
                event_json: r#"{"state":{"x":0}}"#.to_owned(),
            })
            .expect("session push");
        assert!(push.accepted);
        // Corrupt stored events_ndjson to force spock_types::trace() reconstruction failure.
        server.sessions.get_mut(&open2.session_id).unwrap().events_ndjson =
            "{not-valid-ndjson".to_owned();
        let fin2 = server
            .handle_session_finish(SessionFinishParams {
                session_id: open2.session_id,
                require_all_actions: false,
                require_actions: Vec::new(),
                require_all_fields: false,
                require_fields: Vec::new(),
                max_stutters: None,
            })
            .expect("session finish 2");
        assert!(!fin2.passed, "reconstruction failure with matched>0 must fail closed");
        assert_eq!(fin2.status, "error");
        assert!(
            fin2.coverage_errors.iter().any(|e| e.contains("failed to reconstruct")),
            "expected reconstruction error, got {:?}",
            fin2.coverage_errors
        );
    }
}
