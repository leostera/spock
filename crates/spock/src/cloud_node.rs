//! Outbound WebSocket compute-node connector for `spock cloud join`.
//!
//! Connects outbound over WSS to `<endpoint>/ws/node` (authenticated with the user's scoped
//! `spock_...` Bearer token), sends `hello` + periodic heartbeats, and executes remote-triggered
//! `ping`, `spock_check`, `spock_prove`, and `explore` RPCs locally (inside an ephemeral workspace;
//! `explore/run_cmd` is strictly confined to a hardened `--docker` container) with zero open
//! inbound ports.

use std::{
    collections::HashMap,
    fs,
    io::{self, Read as _},
    path::{Component, Path, PathBuf},
    pin::Pin,
    process::Stdio,
    sync::{
        Arc, OnceLock,
        atomic::{AtomicU32, AtomicU64, Ordering},
    },
    time::{Duration, Instant, SystemTime, UNIX_EPOCH},
};

use futures_util::{SinkExt as _, StreamExt as _};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use sha2::{Digest as _, Sha256};
use tokio::{
    io::{AsyncRead, ReadBuf},
    process::Command as TokioCommand,
    sync::{Mutex, OwnedMutexGuard, Semaphore, watch},
    task::AbortHandle,
};
use tokio_tungstenite::{
    connect_async,
    tungstenite::{self, Message, client::IntoClientRequest as _, http::header::AUTHORIZATION},
};

const DEFAULT_RPC_TIMEOUT_MS: u64 = 120_000;
const MIN_RPC_TIMEOUT_MS: u64 = 1_000;
const MAX_RPC_TIMEOUT_MS: u64 = 600_000;
const MAX_RPC_STDOUT_CHARS: usize = 256_000;
const MAX_RPC_STDERR_CHARS: usize = 64_000;
const MAX_READ_FILE_BYTES: u64 = 2 * 1024 * 1024; // 2 MiB
const MAX_READ_FILE_LINES: usize = 500;
const MAX_GREP_STDOUT_BYTES: usize = 2 * 1024 * 1024; // 2 MiB
const MAX_DOCKER_STDOUT_BYTES: usize = 256 * 1024; // 256 KiB
const MAX_DOCKER_STDERR_BYTES: usize = 64 * 1024; // 64 KiB

#[derive(Debug, Clone)]
pub(crate) struct JoinNodeOptions {
    pub(crate) endpoint: String,
    pub(crate) token: String,
    pub(crate) node_id: String,
    pub(crate) name: String,
    pub(crate) slots: u32,
    pub(crate) docker_sandbox: bool,
    pub(crate) tags: Vec<String>,
}

/// Handle used by `spock daemon` to signal graceful shutdown to the background cloud-node loop.
pub(crate) struct NodeShutdownTx {
    tx: watch::Sender<bool>,
}

impl NodeShutdownTx {
    pub(crate) fn signal(&self) {
        let _ = self.tx.send(true);
    }
}

pub(crate) fn node_shutdown_channel() -> (NodeShutdownTx, watch::Receiver<bool>) {
    let (tx, rx) = watch::channel(false);
    (NodeShutdownTx { tx }, rx)
}

#[derive(Debug, Deserialize)]
struct IncomingFrame {
    #[serde(rename = "type")]
    kind: String,
    #[serde(default, alias = "rpc_id")]
    call_id: Option<String>,
    #[serde(default)]
    method: Option<String>,
    #[serde(default)]
    params: Value,
    #[serde(default)]
    timeout_ms: Option<u64>,
}

#[derive(Debug, Serialize)]
struct HelloFrame<'a> {
    #[serde(rename = "type")]
    kind: &'static str,
    node_id: &'a str,
    name: &'a str,
    os: &'static str,
    arch: &'static str,
    slots: u32,
    sandbox: &'static str,
    version: &'static str,
    lan_peers: u32,
    tags: &'a [String],
}

pub(crate) fn run_node_connector(opts: JoinNodeOptions) -> Result<(), String> {
    let (_tx, rx) = node_shutdown_channel();
    run_node_connector_with_shutdown(opts, rx)
}

pub(crate) fn run_node_connector_with_shutdown(
    opts: JoinNodeOptions,
    shutdown_rx: watch::Receiver<bool>,
) -> Result<(), String> {
    let rt = tokio::runtime::Builder::new_multi_thread()
        .enable_all()
        .build()
        .map_err(|e| format!("failed to initialize tokio runtime: {e}"))?;
    rt.block_on(node_reconnect_loop(opts, shutdown_rx))
}

fn percent_encode(input: &str) -> String {
    let mut out = String::with_capacity(input.len());
    for b in input.bytes() {
        if b.is_ascii_alphanumeric() || matches!(b, b'-' | b'.' | b'_' | b'~') {
            out.push(b as char);
        } else {
            use std::fmt::Write as _;
            let _ = write!(&mut out, "%{b:02X}");
        }
    }
    out
}

fn ws_node_url(opts: &JoinNodeOptions) -> Result<String, String> {
    let trimmed = opts.endpoint.trim().trim_end_matches('/');
    let base = if let Some(rest) = trimmed.strip_prefix("https://") {
        format!("wss://{rest}/ws/node")
    } else if let Some(rest) = trimmed.strip_prefix("http://") {
        format!("ws://{rest}/ws/node")
    } else if trimmed.starts_with("wss://") || trimmed.starts_with("ws://") {
        format!("{trimmed}/ws/node")
    } else {
        return Err(format!("unsupported endpoint scheme: {}", opts.endpoint));
    };

    let sandbox = if opts.docker_sandbox { "docker" } else { "local" };
    let query = format!(
        "node_id={}&name={}&os={}&arch={}&slots={}&sandbox={}&version={}",
        percent_encode(&opts.node_id),
        percent_encode(&opts.name),
        percent_encode(std::env::consts::OS),
        percent_encode(std::env::consts::ARCH),
        opts.slots.max(1),
        sandbox,
        percent_encode(env!("CARGO_PKG_VERSION")),
    );
    Ok(format!("{base}?{query}"))
}

async fn wait_for_shutdown(rx: &mut watch::Receiver<bool>) {
    if *rx.borrow() {
        return;
    }
    while rx.changed().await.is_ok() {
        if *rx.borrow() {
            return;
        }
    }
    // Sender dropped — treat as shutdown so background connector never leaks.
}

struct BusyGuard {
    counter: Arc<AtomicU32>,
}

impl BusyGuard {
    fn enter(counter: Arc<AtomicU32>) -> Self {
        counter.fetch_add(1, Ordering::SeqCst);
        Self { counter }
    }
}

impl Drop for BusyGuard {
    fn drop(&mut self) {
        self.counter.fetch_sub(1, Ordering::SeqCst);
    }
}

type ActiveTasks = Arc<std::sync::Mutex<HashMap<u64, AbortHandle>>>;

struct TaskRegistryGuard {
    id: u64,
    tasks: ActiveTasks,
}

impl Drop for TaskRegistryGuard {
    fn drop(&mut self) {
        let mut map = self.tasks.lock().unwrap_or_else(|e| e.into_inner());
        map.remove(&self.id);
    }
}

fn abort_all_tasks(tasks: &ActiveTasks) {
    let handles: Vec<AbortHandle> = {
        let mut map = tasks.lock().unwrap_or_else(|e| e.into_inner());
        map.drain().map(|(_, h)| h).collect()
    };
    for h in handles {
        h.abort();
    }
}

#[derive(Debug, PartialEq, Eq)]
enum CloseDisposition {
    Reconnect,
    ReplacedExit,
    AuthError(String),
}

fn classify_close_code(code: u16, reason: &str) -> CloseDisposition {
    match code {
        4001 => {
            let suffix = if reason.is_empty() { String::new() } else { format!(": {reason}") };
            CloseDisposition::AuthError(format!(
                "spock cloud join: token revoked or unauthorized (close 4001{suffix})"
            ))
        }
        4000 => CloseDisposition::ReplacedExit,
        _ => CloseDisposition::Reconnect,
    }
}

fn fatal_http_connect_error(err: &tungstenite::Error) -> Option<String> {
    if let tungstenite::Error::Http(resp) = err {
        let code = resp.status().as_u16();
        if code == 401 || code == 403 {
            return Some(format!(
                "spock cloud join: authentication rejected by server (HTTP {code}); check your token"
            ));
        }
    }
    None
}

async fn node_reconnect_loop(
    opts: JoinNodeOptions,
    mut shutdown_rx: watch::Receiver<bool>,
) -> Result<(), String> {
    let ws_url = ws_node_url(&opts)?;
    let term = crate::ui::Term::stdout();
    let mut backoff_sec = 1u64;
    let semaphore = Arc::new(Semaphore::new(opts.slots.max(1) as usize));
    let busy_count = Arc::new(AtomicU32::new(0));
    let next_task_id = Arc::new(AtomicU64::new(1));

    loop {
        if *shutdown_rx.borrow() {
            return Ok(());
        }

        let mut req = ws_url
            .clone()
            .into_client_request()
            .map_err(|e| format!("invalid websocket URL {ws_url}: {e}"))?;
        let auth_val = format!("Bearer {}", opts.token)
            .parse()
            .map_err(|e| format!("invalid auth header: {e}"))?;
        req.headers_mut().insert(AUTHORIZATION, auth_val);

        let connect_outcome = tokio::select! {
            res = connect_async(req) => Some(res),
            _ = tokio::signal::ctrl_c() => None,
            _ = wait_for_shutdown(&mut shutdown_rx) => None,
        };
        let Some(connect_res) = connect_outcome else {
            eprintln!("\nspock cloud join: disconnected cleanly.");
            return Ok(());
        };

        match connect_res {
            Ok((ws_stream, _)) => {
                backoff_sec = 1;
                term.check_line(&format!(
                    "Joined {} as {} ({} slots, {})",
                    term.bold(&opts.endpoint),
                    term.cyan(&opts.name),
                    opts.slots.max(1),
                    if opts.docker_sandbox {
                        "docker hardened sandbox"
                    } else {
                        "local sandbox (run_cmd disabled)"
                    }
                ));

                let (sink, mut stream) = ws_stream.split();
                let sink = Arc::new(Mutex::new(sink));
                let active_tasks: ActiveTasks = Arc::new(std::sync::Mutex::new(HashMap::new()));

                let hello = HelloFrame {
                    kind: "hello",
                    node_id: &opts.node_id,
                    name: &opts.name,
                    os: std::env::consts::OS,
                    arch: std::env::consts::ARCH,
                    slots: opts.slots.max(1),
                    sandbox: if opts.docker_sandbox { "docker" } else { "local" },
                    version: env!("CARGO_PKG_VERSION"),
                    lan_peers: 0,
                    tags: &opts.tags,
                };
                let hello_text =
                    serde_json::to_string(&hello).map_err(|e| format!("serialize hello: {e}"))?;
                if sink.lock().await.send(Message::Text(hello_text.into())).await.is_err() {
                    continue;
                }

                // Periodic 25s heartbeat task to keep DO hibernation + presence fresh.
                let hb_sink = Arc::clone(&sink);
                let hb_busy = Arc::clone(&busy_count);
                let hb_task = tokio::spawn(async move {
                    let mut interval = tokio::time::interval(Duration::from_secs(25));
                    loop {
                        interval.tick().await;
                        let payload = json!({
                            "type": "heartbeat",
                            "busy_count": hb_busy.load(Ordering::Relaxed),
                            "lan_peers": 0,
                        });
                        if hb_sink
                            .lock()
                            .await
                            .send(Message::Text(payload.to_string().into()))
                            .await
                            .is_err()
                        {
                            break;
                        }
                    }
                });

                let mut shutting_down = false;
                let mut replaced_exit = false;
                let mut fatal_err: Option<String> = None;
                loop {
                    let next_msg = tokio::select! {
                        msg = stream.next() => msg,
                        _ = tokio::signal::ctrl_c() => {
                            shutting_down = true;
                            None
                        }
                        _ = wait_for_shutdown(&mut shutdown_rx) => {
                            shutting_down = true;
                            None
                        }
                    };

                    let Some(msg) = next_msg else {
                        break;
                    };

                    match msg {
                        Ok(Message::Text(text)) => {
                            if let Ok(frame) = serde_json::from_str::<IncomingFrame>(&text)
                                && frame.kind == "rpc"
                                && let (Some(call_id), Some(method)) = (frame.call_id, frame.method)
                            {
                                let sink_clone = Arc::clone(&sink);
                                let opts_clone = opts.clone();
                                let sem_clone = Arc::clone(&semaphore);
                                let busy_clone = Arc::clone(&busy_count);
                                let tasks_clone = Arc::clone(&active_tasks);
                                let task_id = next_task_id.fetch_add(1, Ordering::Relaxed);
                                let timeout_ms = frame
                                    .timeout_ms
                                    .or_else(|| {
                                        frame.params.get("timeout_ms").and_then(Value::as_u64)
                                    })
                                    .unwrap_or(DEFAULT_RPC_TIMEOUT_MS)
                                    .clamp(MIN_RPC_TIMEOUT_MS, MAX_RPC_TIMEOUT_MS);

                                // Hold the std::sync::Mutex across spawn + insert so a fast RPC
                                // can never drop TaskRegistryGuard before its AbortHandle is inserted.
                                let mut map =
                                    active_tasks.lock().unwrap_or_else(|e| e.into_inner());
                                let jh = tokio::spawn(async move {
                                    let _reg_guard =
                                        TaskRegistryGuard { id: task_id, tasks: tasks_clone };
                                    let started = Instant::now();
                                    let outcome = tokio::time::timeout(
                                        Duration::from_millis(timeout_ms),
                                        async {
                                            let _permit =
                                                sem_clone.acquire_owned().await.map_err(|_| {
                                                    "node slot semaphore closed".to_owned()
                                                })?;
                                            let _busy_guard = BusyGuard::enter(busy_clone);
                                            dispatch_rpc(&opts_clone, &method, &frame.params).await
                                        },
                                    )
                                    .await;
                                    let wall_ms = started.elapsed().as_millis() as u64;
                                    let reply = match outcome {
                                        Ok(Ok(data)) => json!({
                                            "type": "rpc_result",
                                            "call_id": call_id,
                                            "ok": true,
                                            "wall_ms": wall_ms,
                                            "data": data,
                                        }),
                                        Ok(Err(err)) => json!({
                                            "type": "rpc_result",
                                            "call_id": call_id,
                                            "ok": false,
                                            "wall_ms": wall_ms,
                                            "error": err,
                                        }),
                                        Err(_) => json!({
                                            "type": "rpc_result",
                                            "call_id": call_id,
                                            "ok": false,
                                            "wall_ms": wall_ms,
                                            "error": format!("RPC `{method}` timed out after {timeout_ms}ms"),
                                        }),
                                    };
                                    let _ = sink_clone
                                        .lock()
                                        .await
                                        .send(Message::Text(reply.to_string().into()))
                                        .await;
                                });
                                map.insert(task_id, jh.abort_handle());
                            }
                        }
                        Ok(Message::Ping(p)) => {
                            let _ = sink.lock().await.send(Message::Pong(p)).await;
                        }
                        Ok(Message::Close(frame)) => {
                            if let Some(cf) = frame {
                                let code: u16 = cf.code.into();
                                match classify_close_code(code, cf.reason.as_str()) {
                                    CloseDisposition::AuthError(msg) => {
                                        fatal_err = Some(msg);
                                    }
                                    CloseDisposition::ReplacedExit => {
                                        eprintln!(
                                            "spock cloud join: replaced by newer connection for node `{}` (close 4000); exiting.",
                                            opts.node_id
                                        );
                                        replaced_exit = true;
                                    }
                                    CloseDisposition::Reconnect => {}
                                }
                            }
                            break;
                        }
                        Err(e) => {
                            eprintln!("spock cloud join: connection closed ({e})");
                            break;
                        }
                        _ => {}
                    }
                }

                hb_task.abort();
                abort_all_tasks(&active_tasks);
                if let Some(err) = fatal_err {
                    return Err(err);
                }
                if replaced_exit {
                    return Ok(());
                }
                if shutting_down {
                    let _ = sink.lock().await.send(Message::Close(None)).await;
                    eprintln!("\nspock cloud join: disconnected cleanly.");
                    return Ok(());
                }
            }
            Err(e) => {
                if let Some(fatal) = fatal_http_connect_error(&e) {
                    return Err(fatal);
                }
                eprintln!("spock cloud join: connect failed ({e}); retrying in {backoff_sec}s…");
            }
        }

        tokio::select! {
            _ = tokio::time::sleep(Duration::from_secs(backoff_sec)) => {}
            _ = tokio::signal::ctrl_c() => {
                eprintln!("\nspock cloud join: disconnected cleanly.");
                return Ok(());
            }
            _ = wait_for_shutdown(&mut shutdown_rx) => {
                return Ok(());
            }
        }
        backoff_sec = (backoff_sec * 2).min(30);
    }
}

async fn dispatch_rpc(
    opts: &JoinNodeOptions,
    method: &str,
    params: &Value,
) -> Result<Value, String> {
    match method {
        "ping" => Ok(json!({
            "pong": true,
            "node_id": opts.node_id,
            "name": opts.name,
            "version": env!("CARGO_PKG_VERSION"),
        })),
        "spock_check" => exec_spock_check(params).await,
        "spock_prove" => exec_spock_prove(params).await,
        "explore" => exec_explore(opts, params).await,
        other => Err(format!("unsupported node RPC method: {other}")),
    }
}

fn validate_model_name(raw: &str) -> Result<&str, String> {
    let trimmed = raw.trim();
    if trimmed.is_empty() || trimmed.starts_with('-') || trimmed.contains('\0') {
        return Err(format!("invalid model name `{raw}`"));
    }
    Ok(trimmed)
}

async fn exec_spock_check(params: &Value) -> Result<Value, String> {
    let source = params
        .get("source")
        .and_then(Value::as_str)
        .ok_or_else(|| "missing `source`".to_owned())?;
    let model = params.get("model").and_then(Value::as_str);
    let as_json = params.get("json").and_then(Value::as_bool).unwrap_or(false);
    let tmp = tempfile::tempdir().map_err(|e| format!("tempdir: {e}"))?;
    let spec_path = tmp.path().join("campaign.spock");
    fs::write(&spec_path, source).map_err(|e| format!("write spec: {e}"))?;

    let exe = std::env::current_exe().map_err(|e| format!("current_exe: {e}"))?;
    let mut cmd = TokioCommand::new(exe);
    cmd.kill_on_drop(true)
        .arg("check")
        .arg("--local")
        .arg("--root")
        .arg(tmp.path())
        .arg(&spec_path);
    if as_json {
        cmd.arg("--json");
    }
    if let Some(m) = model
        && !m.trim().is_empty()
    {
        let valid = validate_model_name(m)?;
        cmd.arg(format!("--model={valid}"));
    }
    let out = cmd.output().await.map_err(|e| format!("run spock check: {e}"))?;
    Ok(json!({
        "ok": out.status.success(),
        "exit_code": out.status.code().unwrap_or(-1),
        "stdout": truncate_lossy(&out.stdout, MAX_RPC_STDOUT_CHARS),
        "stderr": truncate_lossy(&out.stderr, MAX_RPC_STDERR_CHARS),
    }))
}

async fn exec_spock_prove(params: &Value) -> Result<Value, String> {
    let source = params
        .get("source")
        .and_then(Value::as_str)
        .ok_or_else(|| "missing `source`".to_owned())?;
    let model = params.get("model").and_then(Value::as_str);
    let solver = params.get("solver").and_then(Value::as_str);
    let timeout = params.get("timeout").and_then(Value::as_u64).unwrap_or(10).clamp(1, 120);
    let as_json = params.get("json").and_then(Value::as_bool).unwrap_or(false);
    let tmp = tempfile::tempdir().map_err(|e| format!("tempdir: {e}"))?;
    let spec_path = tmp.path().join("campaign.spock");
    fs::write(&spec_path, source).map_err(|e| format!("write spec: {e}"))?;

    let exe = std::env::current_exe().map_err(|e| format!("current_exe: {e}"))?;
    let mut cmd = TokioCommand::new(exe);
    cmd.kill_on_drop(true)
        .arg("prove")
        .arg("--local")
        .arg("--root")
        .arg(tmp.path())
        .arg("--timeout")
        .arg(timeout.to_string())
        .arg(&spec_path);
    if let Some(s) = solver
        && !s.trim().is_empty()
    {
        let trimmed = s.trim();
        if !matches!(trimmed, "native" | "z3" | "cvc5") {
            return Err(format!("invalid solver `{trimmed}` (expected native, z3, or cvc5)"));
        }
        cmd.arg("--solver").arg(trimmed);
    }
    if as_json {
        cmd.arg("--json");
    }
    if let Some(m) = model
        && !m.trim().is_empty()
    {
        let valid = validate_model_name(m)?;
        cmd.arg(format!("--model={valid}"));
    }
    let out = cmd.output().await.map_err(|e| format!("run spock prove: {e}"))?;
    Ok(json!({
        "ok": out.status.success(),
        "exit_code": out.status.code().unwrap_or(-1),
        "stdout": truncate_lossy(&out.stdout, MAX_RPC_STDOUT_CHARS),
        "stderr": truncate_lossy(&out.stderr, MAX_RPC_STDERR_CHARS),
    }))
}

fn truncate_lossy(bytes: &[u8], max_chars: usize) -> String {
    String::from_utf8_lossy(bytes).chars().take(max_chars).collect()
}

/// Validates that `repo` strictly matches `<owner>/<repo>` with safe ASCII characters.
/// Rejects arbitrary URLs, `git@` SSH strings, path traversal (`..`), and leading `-` or `.`.
fn validate_repo_slug(repo: &str) -> Result<(&str, &str), String> {
    let trimmed = repo.trim();
    if trimmed.is_empty() || trimmed.len() > 201 {
        return Err(format!("invalid repo `{repo}`: expected `owner/repo`"));
    }
    if trimmed.contains("://") || trimmed.starts_with("git@") || trimmed.contains(':') {
        return Err(format!("invalid repo `{repo}`: arbitrary URLs are not allowed"));
    }
    let mut parts = trimmed.split('/');
    let Some(owner) = parts.next() else {
        return Err(format!("invalid repo `{repo}`: expected `owner/repo`"));
    };
    let Some(name) = parts.next() else {
        return Err(format!("invalid repo `{repo}`: expected `owner/repo`"));
    };
    if parts.next().is_some() {
        return Err(format!("invalid repo `{repo}`: expected exactly `owner/repo`"));
    }
    for seg in [owner, name] {
        if seg.is_empty()
            || seg.len() > 100
            || seg.starts_with('-')
            || seg.starts_with('.')
            || seg.contains("..")
            || !seg.chars().all(|c| c.is_ascii_alphanumeric() || matches!(c, '-' | '_' | '.'))
        {
            return Err(format!("invalid repo `{repo}`: unsafe segment `{seg}`"));
        }
    }
    Ok((owner, name))
}

fn safe_rel_path(base: &Path, raw: &str) -> Result<PathBuf, String> {
    let p = Path::new(raw);
    if p.is_absolute() {
        return Err("absolute paths are not allowed".into());
    }
    for comp in p.components() {
        match comp {
            Component::ParentDir | Component::RootDir | Component::Prefix(_) => {
                return Err(format!("path escapes workspace: {raw}"));
            }
            Component::Normal(seg) if seg == ".git" => {
                return Err(format!("access to `.git` is not allowed: {raw}"));
            }
            _ => {}
        }
    }
    Ok(base.join(p))
}

/// Resolves `raw` under `base` and verifies after canonicalization that the target stays
/// strictly inside the canonical `base` directory (preventing symlink escapes and `.git` access).
fn safe_canonical_path(base: &Path, raw: &str) -> Result<PathBuf, String> {
    let joined = safe_rel_path(base, raw)?;
    let canon_root = fs::canonicalize(base).map_err(|e| format!("canonicalize root: {e}"))?;
    let canon_target = fs::canonicalize(&joined).map_err(|e| format!("resolve {raw}: {e}"))?;
    let rel = canon_target
        .strip_prefix(&canon_root)
        .map_err(|_| format!("path escapes workspace via symlink: {raw}"))?;
    if rel.components().any(|c| matches!(c, Component::Normal(seg) if seg == ".git")) {
        return Err(format!("access to `.git` is not allowed: {raw}"));
    }
    Ok(canon_target)
}

fn host_git_command() -> TokioCommand {
    let mut cmd = TokioCommand::new("git");
    cmd.kill_on_drop(true).args([
        "-c",
        "core.fsmonitor=false",
        "-c",
        "core.hooksPath=/dev/null",
        "-c",
        "protocol.file.allow=never",
        "-c",
        "core.sshCommand=false",
    ]);
    cmd
}

fn ensure_private_dir_0700(dir: &Path) -> Result<(), String> {
    if !dir.exists() && fs::symlink_metadata(dir).is_err() {
        if let Some(parent) = dir.parent() {
            fs::create_dir_all(parent).map_err(|e| format!("mkdir {}: {e}", parent.display()))?;
        }
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt as _;
            let mut builder = fs::DirBuilder::new();
            builder.mode(0o700);
            if let Err(e) = builder.create(dir)
                && e.kind() != io::ErrorKind::AlreadyExists
            {
                return Err(format!("mkdir {}: {e}", dir.display()));
            }
        }
        #[cfg(not(unix))]
        {
            fs::create_dir_all(dir).map_err(|e| format!("mkdir {}: {e}", dir.display()))?;
        }
    }

    let meta = fs::symlink_metadata(dir)
        .map_err(|e| format!("lstat workspace root {}: {e}", dir.display()))?;
    if meta.file_type().is_symlink() {
        return Err(format!("refusing symlink workspace root: {}", dir.display()));
    }
    if !meta.is_dir() {
        return Err(format!("workspace root is not a directory: {}", dir.display()));
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::{MetadataExt as _, PermissionsExt as _};
        let euid = unsafe { libc::geteuid() };
        if meta.uid() != euid {
            return Err(format!(
                "workspace root {} is owned by uid {} (expected {})",
                dir.display(),
                meta.uid(),
                euid
            ));
        }
        if (meta.mode() & 0o077) != 0 {
            fs::set_permissions(dir, fs::Permissions::from_mode(0o700))
                .map_err(|e| format!("chmod 0700 {}: {e}", dir.display()))?;
            let refreshed = fs::symlink_metadata(dir)
                .map_err(|e| format!("re-lstat {}: {e}", dir.display()))?;
            if refreshed.file_type().is_symlink()
                || refreshed.uid() != euid
                || (refreshed.mode() & 0o077) != 0
            {
                return Err(format!(
                    "workspace root {} failed 0700 ownership verification",
                    dir.display()
                ));
            }
        }
    }
    Ok(())
}

fn verified_workspaces_root() -> Result<PathBuf, String> {
    let dir = if let Ok(xdg) = std::env::var("XDG_CACHE_HOME")
        && !xdg.trim().is_empty()
    {
        PathBuf::from(xdg.trim()).join("spock").join("node-workspaces")
    } else if let Ok(home) = std::env::var("HOME")
        && !home.trim().is_empty()
    {
        PathBuf::from(home.trim()).join(".cache").join("spock").join("node-workspaces")
    } else {
        #[cfg(unix)]
        let suffix = format!("spock-node-ws-{}", unsafe { libc::geteuid() });
        #[cfg(not(unix))]
        let suffix = format!("spock-node-ws-{}", std::process::id());
        std::env::temp_dir().join(suffix)
    };
    ensure_private_dir_0700(&dir)?;
    Ok(dir)
}

fn repo_checkout_mutex(slug: &str) -> Arc<Mutex<()>> {
    static REPO_LOCKS: OnceLock<std::sync::Mutex<HashMap<String, Arc<Mutex<()>>>>> =
        OnceLock::new();
    let map = REPO_LOCKS.get_or_init(|| std::sync::Mutex::new(HashMap::new()));
    let mut guard = map.lock().unwrap_or_else(|e| e.into_inner());
    Arc::clone(guard.entry(slug.to_owned()).or_insert_with(|| Arc::new(Mutex::new(()))))
}

async fn checkout_base_sha(repo_dir: &Path, raw_sha: &str) -> Result<(), String> {
    let sha = raw_sha.trim();
    if sha.is_empty() {
        return Ok(());
    }
    if !(7..=40).contains(&sha.len()) || !sha.chars().all(|c| c.is_ascii_hexdigit()) {
        return Err(format!("invalid base_sha `{sha}`: expected 7..=40 hex characters"));
    }

    let has_commit = host_git_command()
        .current_dir(repo_dir)
        .args(["rev-parse", "--verify", "--quiet", &format!("{sha}^{{commit}}")])
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .await
        .map(|s| s.success())
        .unwrap_or(false);

    if !has_commit {
        let fetch_out = host_git_command()
            .current_dir(repo_dir)
            .args(["fetch", "--depth", "1", "origin", sha])
            .output()
            .await
            .map_err(|e| format!("git fetch {sha}: {e}"))?;
        if !fetch_out.status.success() {
            return Err(format!(
                "git fetch {sha} failed (exit {:?}): {}",
                fetch_out.status.code(),
                truncate_lossy(&fetch_out.stderr, 2_048).trim()
            ));
        }
    }

    let co_out = host_git_command()
        .current_dir(repo_dir)
        .args(["checkout", "--quiet", "--force", "--detach", sha])
        .output()
        .await
        .map_err(|e| format!("git checkout {sha}: {e}"))?;
    if !co_out.status.success() {
        return Err(format!(
            "git checkout {sha} failed (exit {:?}): {}",
            co_out.status.code(),
            truncate_lossy(&co_out.stderr, 2_048).trim()
        ));
    }
    Ok(())
}

/// Cleans up a temporary staging clone directory on error or task cancellation.
struct StagingDirGuard {
    path: PathBuf,
    active: bool,
}

impl StagingDirGuard {
    fn new(path: PathBuf) -> Self {
        Self { path, active: true }
    }

    fn disarm(&mut self) {
        self.active = false;
    }
}

impl Drop for StagingDirGuard {
    fn drop(&mut self) {
        if self.active {
            let _ = fs::remove_dir_all(&self.path);
        }
    }
}

async fn is_valid_git_checkout(dir: &Path) -> bool {
    if !dir.join(".git").exists() {
        return false;
    }
    host_git_command()
        .current_dir(dir)
        .args(["rev-parse", "--verify", "--quiet", "HEAD"])
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .await
        .map(|s| s.success())
        .unwrap_or(false)
}

async fn ensure_repo_checkout_from_url(
    ws_root: &Path,
    slug: &str,
    clone_url: &str,
    repo_label: &str,
    base_sha: Option<&str>,
) -> Result<PathBuf, String> {
    let cache_root = ws_root.join(slug);
    if let Ok(meta) = fs::symlink_metadata(&cache_root) {
        if meta.file_type().is_symlink() {
            return Err(format!("refusing symlink repo workspace: {}", cache_root.display()));
        }
        if !meta.is_dir() {
            return Err(format!("repo workspace is not a directory: {}", cache_root.display()));
        }
        if !is_valid_git_checkout(&cache_root).await {
            // Recover from any previously aborted/failed clone that left a partial workspace.
            fs::remove_dir_all(&cache_root).map_err(|e| {
                format!("clean partial repo workspace {}: {e}", cache_root.display())
            })?;
        }
    }

    if !cache_root.exists() {
        let stage_dir = ws_root.join(format!(".{slug}.tmp-{}", generate_uuid_v4()));
        ensure_private_dir_0700(&stage_dir)?;
        let mut stage_guard = StagingDirGuard::new(stage_dir.clone());

        let out = host_git_command()
            .args(["clone", "--depth", "1", "--", clone_url])
            .arg(&stage_dir)
            .output()
            .await
            .map_err(|e| format!("git clone failed: {e}"))?;
        if !out.status.success() {
            return Err(format!(
                "git clone {repo_label} failed (exit {:?}): {}",
                out.status.code(),
                truncate_lossy(&out.stderr, 2_048).trim()
            ));
        }
        if !is_valid_git_checkout(&stage_dir).await {
            return Err(format!(
                "git clone {repo_label} produced incomplete checkout (missing valid HEAD)"
            ));
        }
        ensure_private_dir_0700(&stage_dir)?;
        fs::rename(&stage_dir, &cache_root).map_err(|e| {
            format!("publish cloned repo {} -> {}: {e}", stage_dir.display(), cache_root.display())
        })?;
        stage_guard.disarm();
    }

    ensure_private_dir_0700(&cache_root)?;
    if let Some(sha) = base_sha {
        checkout_base_sha(&cache_root, sha).await?;
    }
    Ok(cache_root)
}

async fn ensure_repo_checkout(
    repo: &str,
    base_sha: Option<&str>,
) -> Result<(PathBuf, OwnedMutexGuard<()>), String> {
    let (owner, name) = validate_repo_slug(repo)?;
    let slug = format!("{owner}__{name}");
    let repo_guard = repo_checkout_mutex(&slug).lock_owned().await;

    let ws_root = verified_workspaces_root()?;
    let clone_url = format!("https://github.com/{owner}/{name}.git");
    let cache_root =
        ensure_repo_checkout_from_url(&ws_root, &slug, &clone_url, repo, base_sha).await?;
    Ok((cache_root, repo_guard))
}

/// Copies a clean snapshot of `src_root` into a fresh ephemeral directory excluding `.git` and
/// symlinks, so hardened container execution can never read or poison host `.git/hooks` or
/// `.git/config`.
fn export_clean_snapshot(src_root: &Path) -> Result<(tempfile::TempDir, PathBuf), String> {
    let parent = tempfile::tempdir().map_err(|e| format!("ephemeral tempdir: {e}"))?;
    let work_dir = parent.path().join("work");
    fs::create_dir(&work_dir).map_err(|e| format!("create snapshot workdir: {e}"))?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt as _;
        // `parent` is 0o700 (private to current host user); `work_dir` is 0o755 so the
        // non-root UID 65534 container user can read `/work`.
        let _ = fs::set_permissions(&work_dir, fs::Permissions::from_mode(0o755));
    }

    let mut stack = vec![(src_root.to_path_buf(), work_dir.clone())];
    while let Some((src, dst)) = stack.pop() {
        let entries = fs::read_dir(&src).map_err(|e| format!("read_dir {}: {e}", src.display()))?;
        for entry in entries.flatten() {
            let name = entry.file_name();
            if name == ".git" {
                continue;
            }
            let Ok(ft) = entry.file_type() else {
                continue;
            };
            if ft.is_symlink() {
                continue;
            }
            let src_path = entry.path();
            let dst_path = dst.join(&name);
            if ft.is_dir() {
                fs::create_dir_all(&dst_path)
                    .map_err(|e| format!("mkdir {}: {e}", dst_path.display()))?;
                #[cfg(unix)]
                {
                    use std::os::unix::fs::PermissionsExt as _;
                    let _ = fs::set_permissions(&dst_path, fs::Permissions::from_mode(0o755));
                }
                stack.push((src_path, dst_path));
            } else if ft.is_file() {
                fs::copy(&src_path, &dst_path)
                    .map_err(|e| format!("copy {}: {e}", src_path.display()))?;
                #[cfg(unix)]
                {
                    use std::os::unix::fs::PermissionsExt as _;
                    let exec = fs::metadata(&src_path)
                        .map(|m| (m.permissions().mode() & 0o111) != 0)
                        .unwrap_or(false);
                    let mode = if exec { 0o755 } else { 0o644 };
                    let _ = fs::set_permissions(&dst_path, fs::Permissions::from_mode(mode));
                }
            }
        }
    }

    Ok((parent, work_dir))
}

fn generate_uuid_v4() -> String {
    let mut b = [0u8; 16];
    let mut ok = false;
    #[cfg(unix)]
    {
        if let Ok(mut f) = fs::File::open("/dev/urandom")
            && f.read_exact(&mut b).is_ok()
        {
            ok = true;
        }
    }
    if !ok {
        static SEQ: AtomicU64 = AtomicU64::new(1);
        let mut h = Sha256::new();
        h.update(std::process::id().to_le_bytes());
        h.update(SEQ.fetch_add(1, Ordering::Relaxed).to_le_bytes());
        if let Ok(d) = SystemTime::now().duration_since(UNIX_EPOCH) {
            h.update(d.as_nanos().to_le_bytes());
        }
        b.copy_from_slice(&h.finalize()[..16]);
    }
    b[6] = (b[6] & 0x0f) | 0x40;
    b[8] = (b[8] & 0x3f) | 0x80;
    format!(
        "{:02x}{:02x}{:02x}{:02x}-{:02x}{:02x}-{:02x}{:02x}-{:02x}{:02x}-{:02x}{:02x}{:02x}{:02x}{:02x}{:02x}",
        b[0],
        b[1],
        b[2],
        b[3],
        b[4],
        b[5],
        b[6],
        b[7],
        b[8],
        b[9],
        b[10],
        b[11],
        b[12],
        b[13],
        b[14],
        b[15]
    )
}

/// Ensures an actively running Docker container is force-removed on cancellation/timeout
/// BEFORE the bind-mounted ephemeral snapshot directory is dropped.
struct DockerContainerGuard {
    name: String,
    active: bool,
}

impl DockerContainerGuard {
    fn new(name: String) -> Self {
        Self { name, active: true }
    }

    fn disarm(&mut self) {
        self.active = false;
    }
}

impl Drop for DockerContainerGuard {
    fn drop(&mut self) {
        if self.active {
            let _ = std::process::Command::new("docker")
                .args(["rm", "-f", &self.name])
                .stdout(Stdio::null())
                .stderr(Stdio::null())
                .status();
        }
    }
}

fn build_hardened_docker_args(container_name: &str, work_dir: &Path, cmd_str: &str) -> Vec<String> {
    vec![
        "run".to_owned(),
        "--rm".to_owned(),
        "--name".to_owned(),
        container_name.to_owned(),
        "--read-only".to_owned(),
        "--tmpfs".to_owned(),
        "/tmp:rw,noexec,nosuid,size=64m".to_owned(),
        "--cap-drop=ALL".to_owned(),
        "--security-opt=no-new-privileges".to_owned(),
        "--memory=1g".to_owned(),
        "--pids-limit=128".to_owned(),
        "--cpus=2".to_owned(),
        "--network=none".to_owned(),
        "--user=65534:65534".to_owned(),
        "-v".to_owned(),
        format!("{}:/work", work_dir.display()),
        "-w".to_owned(),
        "/work".to_owned(),
        "debian:bookworm-slim".to_owned(),
        "sh".to_owned(),
        "-lc".to_owned(),
        cmd_str.to_owned(),
    ]
}

async fn read_capped_async<R: AsyncRead + Unpin>(
    reader: &mut R,
    max_bytes: usize,
) -> io::Result<(Vec<u8>, bool)> {
    let mut out = Vec::new();
    let mut chunk = [0u8; 8192];
    let mut truncated = false;
    loop {
        let n = std::future::poll_fn(|cx| {
            let mut rb = ReadBuf::new(&mut chunk);
            match Pin::new(&mut *reader).poll_read(cx, &mut rb) {
                std::task::Poll::Ready(Ok(())) => std::task::Poll::Ready(Ok(rb.filled().len())),
                std::task::Poll::Ready(Err(e)) => std::task::Poll::Ready(Err(e)),
                std::task::Poll::Pending => std::task::Poll::Pending,
            }
        })
        .await?;
        if n == 0 {
            break;
        }
        if out.len() < max_bytes {
            let take = n.min(max_bytes - out.len());
            out.extend_from_slice(&chunk[..take]);
            if take < n {
                truncated = true;
                break;
            }
        } else {
            truncated = true;
            break;
        }
    }
    Ok((out, truncated))
}

struct CappedCommandOutput {
    success: bool,
    exit_code: i32,
    stdout: Vec<u8>,
    stderr: Vec<u8>,
    truncated: bool,
}

async fn run_capped_command(
    mut cmd: TokioCommand,
    max_stdout: usize,
    max_stderr: usize,
) -> io::Result<CappedCommandOutput> {
    cmd.stdout(Stdio::piped()).stderr(Stdio::piped());
    let mut child = cmd.spawn()?;
    let stdout_pipe = child.stdout.take();
    let stderr_pipe = child.stderr.take();
    let trunc_notify = Arc::new(tokio::sync::Notify::new());

    let out_notify = Arc::clone(&trunc_notify);
    let out_task = tokio::spawn(async move {
        let Some(mut r) = stdout_pipe else {
            return Ok((Vec::new(), false));
        };
        let res = read_capped_async(&mut r, max_stdout).await;
        drop(r);
        if matches!(res, Ok((_, true))) {
            out_notify.notify_one();
        }
        res
    });
    let err_notify = Arc::clone(&trunc_notify);
    let err_task = tokio::spawn(async move {
        let Some(mut r) = stderr_pipe else {
            return Ok((Vec::new(), false));
        };
        let res = read_capped_async(&mut r, max_stderr).await;
        drop(r);
        if matches!(res, Ok((_, true))) {
            err_notify.notify_one();
        }
        res
    });

    let status = tokio::select! {
        st = child.wait() => st?,
        () = trunc_notify.notified() => {
            let _ = child.kill().await;
            child.wait().await?
        }
    };

    let (stdout, out_trunc) = out_task.await.map_err(|e| io::Error::other(e.to_string()))??;
    let (stderr, err_trunc) = err_task.await.map_err(|e| io::Error::other(e.to_string()))??;
    let truncated = out_trunc || err_trunc;
    Ok(CappedCommandOutput {
        success: !truncated && status.success(),
        exit_code: status.code().unwrap_or(-1),
        stdout,
        stderr,
        truncated,
    })
}

async fn exec_explore(opts: &JoinNodeOptions, params: &Value) -> Result<Value, String> {
    let action = params
        .get("action")
        .and_then(Value::as_str)
        .ok_or_else(|| "missing `action`".to_owned())?;
    let repo = params
        .get("repo")
        .and_then(Value::as_str)
        .ok_or_else(|| "missing `repo` for local node explore".to_owned())?;
    let base_sha = params.get("base_sha").and_then(Value::as_str);

    if action == "run_cmd" && !opts.docker_sandbox {
        return Err(
            "explore/run_cmd is refused without `--docker` hardened container isolation; host shell execution is disabled".to_owned(),
        );
    }

    let (root, repo_guard) = ensure_repo_checkout(repo, base_sha).await?;
    exec_explore_in_root_with_guard(opts, action, &root, params, Some(repo_guard)).await
}

#[cfg(test)]
async fn exec_explore_in_root(
    opts: &JoinNodeOptions,
    action: &str,
    root: &Path,
    params: &Value,
) -> Result<Value, String> {
    exec_explore_in_root_with_guard(opts, action, root, params, None).await
}

async fn exec_explore_in_root_with_guard(
    opts: &JoinNodeOptions,
    action: &str,
    root: &Path,
    params: &Value,
    repo_guard: Option<OwnedMutexGuard<()>>,
) -> Result<Value, String> {
    let canon_root = fs::canonicalize(root).map_err(|e| format!("canonicalize root: {e}"))?;

    match action {
        "rev_parse_head" => {
            let out = host_git_command()
                .current_dir(&canon_root)
                .args(["rev-parse", "HEAD"])
                .output()
                .await
                .map_err(|e| format!("git rev-parse HEAD: {e}"))?;
            if !out.status.success() {
                return Err(format!(
                    "git rev-parse HEAD failed (exit {:?}): {}",
                    out.status.code(),
                    truncate_lossy(&out.stderr, 2_048).trim()
                ));
            }
            let sha = String::from_utf8_lossy(&out.stdout).trim().to_owned();
            Ok(json!({ "ok": true, "sha": sha, "stdout": sha }))
        }
        "list_files" => {
            let subdir = params.get("subdir").and_then(Value::as_str).unwrap_or("");
            let max_entries =
                params.get("max_entries").and_then(Value::as_u64).unwrap_or(200).min(2_000)
                    as usize;
            let start = if subdir.is_empty() {
                canon_root.clone()
            } else {
                safe_canonical_path(&canon_root, subdir)?
            };
            let mut files = Vec::new();
            let mut stack = vec![start];
            while let Some(dir) = stack.pop() {
                if files.len() >= max_entries {
                    break;
                }
                let Ok(entries) = fs::read_dir(&dir) else { continue };
                for entry in entries.flatten() {
                    let name = entry.file_name();
                    if name == ".git" || name == "target" || name == "node_modules" {
                        continue;
                    }
                    let Ok(ft) = entry.file_type() else { continue };
                    if ft.is_symlink() {
                        continue;
                    }
                    let path = entry.path();
                    if ft.is_dir() {
                        stack.push(path);
                    } else if ft.is_file()
                        && let Ok(rel) = path.strip_prefix(&canon_root)
                    {
                        files.push(rel.to_string_lossy().into_owned());
                        if files.len() >= max_entries {
                            break;
                        }
                    }
                }
            }
            files.sort();
            Ok(json!({ "ok": true, "files": files }))
        }
        "read_file" => {
            let rel = params.get("path").and_then(Value::as_str).unwrap_or("");
            let target = safe_canonical_path(&canon_root, rel)?;
            let meta = fs::metadata(&target).map_err(|e| format!("stat {rel}: {e}"))?;
            if meta.len() > MAX_READ_FILE_BYTES {
                return Err(format!(
                    "file {rel} exceeds maximum read size ({} > {} bytes)",
                    meta.len(),
                    MAX_READ_FILE_BYTES
                ));
            }
            let f = fs::File::open(&target).map_err(|e| format!("open {rel}: {e}"))?;
            let mut buf = Vec::with_capacity((meta.len() as usize).min(64 * 1024));
            f.take(MAX_READ_FILE_BYTES + 1)
                .read_to_end(&mut buf)
                .map_err(|e| format!("read {rel}: {e}"))?;
            if buf.len() as u64 > MAX_READ_FILE_BYTES {
                return Err(format!(
                    "file {rel} exceeds maximum read size ({MAX_READ_FILE_BYTES} bytes)"
                ));
            }
            let raw = String::from_utf8(buf).map_err(|e| format!("read {rel} as UTF-8: {e}"))?;
            let start_line =
                params.get("start_line").and_then(Value::as_u64).unwrap_or(1).max(1) as usize;
            let requested_end =
                params.get("end_line").and_then(Value::as_u64).unwrap_or((start_line + 250) as u64)
                    as usize;
            let end_line =
                requested_end.clamp(start_line, start_line.saturating_add(MAX_READ_FILE_LINES));
            let lines: Vec<&str> = raw.lines().collect();
            let slice = lines
                .iter()
                .enumerate()
                .skip(start_line.saturating_sub(1))
                .take(end_line.saturating_sub(start_line) + 1)
                .map(|(i, l)| format!("{}: {}", i + 1, l))
                .collect::<Vec<_>>()
                .join("\n");
            Ok(json!({
                "ok": true,
                "path": rel,
                "total_lines": lines.len(),
                "content": slice,
            }))
        }
        "grep" => {
            let query = params.get("query").and_then(Value::as_str).unwrap_or("");
            let max_matches =
                params.get("max_matches").and_then(Value::as_u64).unwrap_or(60).clamp(1, 500);
            let max_str = max_matches.to_string();
            let mut cmd = host_git_command();
            cmd.current_dir(&canon_root)
                .args(["grep", "-n", "-I", "--max-count", &max_str, "-e", query, "--"])
                .stdout(Stdio::piped())
                .stderr(Stdio::null());
            if let Some(prefix) = params
                .get("path_prefix")
                .and_then(Value::as_str)
                .map(str::trim)
                .filter(|s| !s.is_empty())
            {
                let target = safe_canonical_path(&canon_root, prefix)?;
                let rel = target
                    .strip_prefix(&canon_root)
                    .map_err(|_| format!("path_prefix escapes workspace: {prefix}"))?;
                if !rel.as_os_str().is_empty() {
                    cmd.arg(rel);
                }
            }
            let mut child = cmd.spawn().map_err(|e| format!("git grep: {e}"))?;
            let (stdout_buf, truncated) = if let Some(mut stdout) = child.stdout.take() {
                read_capped_async(&mut stdout, MAX_GREP_STDOUT_BYTES)
                    .await
                    .map_err(|e| format!("git grep read: {e}"))?
            } else {
                (Vec::new(), false)
            };
            if truncated {
                let _ = child.kill().await;
            }
            let _ = child.wait().await;
            let text = String::from_utf8_lossy(&stdout_buf);
            let matches: Vec<&str> = text.lines().take(max_matches as usize).collect();
            Ok(json!({ "ok": true, "matches": matches }))
        }
        "run_cmd" => {
            if !opts.docker_sandbox {
                return Err(
                    "explore/run_cmd is refused without `--docker` hardened container isolation; host shell execution is disabled".to_owned(),
                );
            }
            let cmd_str = params.get("cmd").and_then(Value::as_str).unwrap_or("");
            // Declare `_ephemeral_guard` before `container_guard` so on cancellation/drop
            // `container_guard` runs `docker rm -f <name>` BEFORE `_ephemeral_guard` cleans `/work`.
            let (_ephemeral_guard, snapshot_work) = export_clean_snapshot(&canon_root)?;
            // Release the per-repo checkout lock once the clean snapshot is copied.
            drop(repo_guard);
            let container_name = format!("spock-node-{}", generate_uuid_v4());
            let docker_args = build_hardened_docker_args(&container_name, &snapshot_work, cmd_str);
            let mut container_guard = DockerContainerGuard::new(container_name);
            let mut docker_cmd = TokioCommand::new("docker");
            docker_cmd.kill_on_drop(true).args(&docker_args);
            let out =
                run_capped_command(docker_cmd, MAX_DOCKER_STDOUT_BYTES, MAX_DOCKER_STDERR_BYTES)
                    .await
                    .map_err(|e| format!("docker run: {e}"))?;
            // Only disarm if the container finished cleanly without output-cap termination;
            // on truncation, drop(container_guard) runs `docker rm -f <name>` before `_ephemeral_guard`.
            if !out.truncated {
                container_guard.disarm();
            }
            drop(container_guard);
            Ok(json!({
                "ok": out.success,
                "exit_code": out.exit_code,
                "stdout": truncate_lossy(&out.stdout, 16_000),
                "stderr": truncate_lossy(&out.stderr, 8_000),
                "truncated": out.truncated,
            }))
        }
        other => Err(format!("unknown explore action: {other}")),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_opts(docker_sandbox: bool) -> JoinNodeOptions {
        JoinNodeOptions {
            endpoint: "https://cloud.spocklang.dev".into(),
            token: "spock_test".into(),
            node_id: "mac-studio".into(),
            name: "Mac Studio #1".into(),
            slots: 8,
            docker_sandbox,
            tags: vec!["arm64".into()],
        }
    }

    #[test]
    fn incoming_frame_accepts_call_id_and_legacy_rpc_id() {
        let f1: IncomingFrame = serde_json::from_value(json!({
            "type": "rpc",
            "call_id": "call-123",
            "method": "ping",
            "params": {}
        }))
        .unwrap();
        assert_eq!(f1.call_id.as_deref(), Some("call-123"));

        let f2: IncomingFrame = serde_json::from_value(json!({
            "type": "rpc",
            "rpc_id": "legacy-456",
            "method": "ping",
            "params": {}
        }))
        .unwrap();
        assert_eq!(f2.call_id.as_deref(), Some("legacy-456"));
    }

    #[test]
    fn ws_node_url_includes_encoded_query_params() {
        let opts = sample_opts(true);
        let url = ws_node_url(&opts).unwrap();
        assert!(url.starts_with("wss://cloud.spocklang.dev/ws/node?"));
        assert!(url.contains("node_id=mac-studio"));
        assert!(url.contains("name=Mac%20Studio%20%231"));
        assert!(url.contains(&format!("os={}", std::env::consts::OS)));
        assert!(url.contains(&format!("arch={}", std::env::consts::ARCH)));
        assert!(url.contains("slots=8"));
        assert!(url.contains("sandbox=docker"));
        assert!(url.contains(&format!("version={}", env!("CARGO_PKG_VERSION"))));
    }

    #[test]
    fn validate_repo_slug_rejects_urls_and_traversal() {
        assert_eq!(validate_repo_slug("leostera/spock").unwrap(), ("leostera", "spock"));
        assert_eq!(validate_repo_slug("org_1/repo.rs-2").unwrap(), ("org_1", "repo.rs-2"));
        for bad in [
            "",
            "justone",
            "a/b/c",
            "https://github.com/a/b",
            "http://evil.com/a/b",
            "git@github.com:a/b.git",
            "file:///etc/passwd",
            "../evil",
            "owner/..",
            "owner/a..b",
            "-owner/repo",
            "owner/-repo",
            ".owner/repo",
            "owner/.repo",
            "owner/repo;rm -rf /",
        ] {
            assert!(validate_repo_slug(bad).is_err(), "should reject repo `{bad}`");
        }
    }

    #[test]
    fn hardened_docker_args_include_all_isolation_flags() {
        let name = format!("spock-node-{}", generate_uuid_v4());
        let args = build_hardened_docker_args(&name, Path::new("/tmp/snap"), "echo hi");
        for required in [
            "--rm",
            "--name",
            name.as_str(),
            "--read-only",
            "--tmpfs",
            "/tmp:rw,noexec,nosuid,size=64m",
            "--cap-drop=ALL",
            "--security-opt=no-new-privileges",
            "--memory=1g",
            "--pids-limit=128",
            "--cpus=2",
            "--network=none",
            "--user=65534:65534",
        ] {
            assert!(args.iter().any(|a| a == required), "missing docker flag {required}: {args:?}");
        }
    }

    #[test]
    fn clean_snapshot_excludes_git_and_symlinks() {
        let tmp = tempfile::tempdir().unwrap();
        let src = tmp.path().join("repo");
        fs::create_dir_all(src.join(".git/hooks")).unwrap();
        fs::create_dir_all(src.join("src")).unwrap();
        fs::write(src.join(".git/config"), "host-git-config").unwrap();
        fs::write(src.join(".git/hooks/post-checkout"), "evil").unwrap();
        fs::write(src.join("src/main.rs"), "fn main() {}").unwrap();
        #[cfg(unix)]
        {
            let secret = tmp.path().join("secret.txt");
            fs::write(&secret, "top-secret").unwrap();
            std::os::unix::fs::symlink(&secret, src.join("leak.txt")).unwrap();
        }

        let (_guard, work) = export_clean_snapshot(&src).unwrap();
        assert!(!work.join(".git").exists(), ".git must never be copied into container snapshot");
        assert!(work.join("src/main.rs").is_file());
        #[cfg(unix)]
        assert!(!work.join("leak.txt").exists(), "symlinks must not be copied into snapshot");
    }

    #[tokio::test]
    async fn explore_refuses_run_cmd_without_docker_and_blocks_symlink_escape() {
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path().join("repo");
        fs::create_dir_all(&root).unwrap();
        fs::write(root.join("ok.txt"), "hello\n").unwrap();

        let opts = sample_opts(false);
        let err = exec_explore_in_root(&opts, "run_cmd", &root, &json!({ "cmd": "id" }))
            .await
            .expect_err("run_cmd without --docker must be refused");
        assert!(err.contains("--docker"), "unexpected err: {err}");

        #[cfg(unix)]
        {
            let outside = tmp.path().join("outside.txt");
            fs::write(&outside, "secret\n").unwrap();
            std::os::unix::fs::symlink(&outside, root.join("escape.txt")).unwrap();

            let read_err =
                exec_explore_in_root(&opts, "read_file", &root, &json!({ "path": "escape.txt" }))
                    .await
                    .expect_err("symlink escape in read_file must be refused");
            assert!(read_err.contains("escapes workspace"), "unexpected err: {read_err}");

            let listed =
                exec_explore_in_root(&opts, "list_files", &root, &json!({})).await.unwrap();
            let files: Vec<&str> =
                listed["files"].as_array().unwrap().iter().filter_map(Value::as_str).collect();
            assert_eq!(files, vec!["ok.txt"], "list_files must skip symlinks");
        }
    }

    #[test]
    fn close_codes_and_http_auth_errors_stop_reconnecting() {
        assert_eq!(classify_close_code(4000, "replaced"), CloseDisposition::ReplacedExit);
        assert!(matches!(classify_close_code(4001, "revoked"), CloseDisposition::AuthError(_)));
        assert_eq!(classify_close_code(1006, "abnormal"), CloseDisposition::Reconnect);

        for code in [401u16, 403] {
            let resp = tungstenite::http::Response::builder().status(code).body(None).unwrap();
            let err = tungstenite::Error::Http(resp);
            assert!(fatal_http_connect_error(&err).is_some(), "HTTP {code} must stop reconnection");
        }
        let resp503 = tungstenite::http::Response::builder().status(503).body(None).unwrap();
        assert!(fatal_http_connect_error(&tungstenite::Error::Http(resp503)).is_none());
    }

    #[tokio::test]
    async fn explore_rev_parse_head_grep_path_prefix_git_rejection_and_read_caps() {
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path().join("repo");
        fs::create_dir_all(root.join("src")).unwrap();
        fs::create_dir_all(root.join("docs")).unwrap();
        fs::write(root.join("src/a.txt"), "needle in src\n").unwrap();
        fs::write(root.join("docs/b.txt"), "needle in docs\n").unwrap();

        // Initialize a real git repo with two commits to test rev_parse_head, checkout_base_sha, and grep.
        let run_git = |args: &[&str]| {
            let st = std::process::Command::new("git")
                .current_dir(&root)
                .args(["-c", "user.name=Test", "-c", "user.email=test@example.com"])
                .args(args)
                .status()
                .expect("run git");
            assert!(st.success(), "git {args:?} failed");
        };
        run_git(&["init"]);
        run_git(&["add", "."]);
        run_git(&["commit", "-m", "first"]);
        let sha1_out = std::process::Command::new("git")
            .current_dir(&root)
            .args(["rev-parse", "HEAD"])
            .output()
            .unwrap();
        let sha1 = String::from_utf8(sha1_out.stdout).unwrap().trim().to_owned();

        fs::write(root.join("src/a.txt"), "needle in src v2\n").unwrap();
        run_git(&["add", "."]);
        run_git(&["commit", "-m", "second"]);
        let sha2_out = std::process::Command::new("git")
            .current_dir(&root)
            .args(["rev-parse", "HEAD"])
            .output()
            .unwrap();
        let sha2 = String::from_utf8(sha2_out.stdout).unwrap().trim().to_owned();
        assert_ne!(sha1, sha2);

        let opts = sample_opts(false);

        // R2-CLI-07: rev_parse_head
        let rev = exec_explore_in_root(&opts, "rev_parse_head", &root, &json!({})).await.unwrap();
        assert_eq!(rev["ok"], json!(true));
        assert_eq!(rev["sha"], json!(sha2));
        assert_eq!(rev["stdout"], json!(sha2));

        // R2-CLI-07: grep with path_prefix
        let grep_src = exec_explore_in_root(
            &opts,
            "grep",
            &root,
            &json!({ "query": "needle", "path_prefix": "src" }),
        )
        .await
        .unwrap();
        let matches: Vec<&str> =
            grep_src["matches"].as_array().unwrap().iter().filter_map(Value::as_str).collect();
        assert_eq!(matches.len(), 1);
        assert!(matches[0].starts_with("src/a.txt:"), "unexpected match: {matches:?}");

        // R2-CLI-09: checkout non-HEAD base_sha moves HEAD and rejects invalid/missing SHAs
        checkout_base_sha(&root, &sha1).await.unwrap();
        let rev_after =
            exec_explore_in_root(&opts, "rev_parse_head", &root, &json!({})).await.unwrap();
        assert_eq!(rev_after["sha"], json!(sha1));
        assert!(
            checkout_base_sha(&root, "0000000000000000000000000000000000000000").await.is_err()
        );

        // R2-CLI-11: reject .git paths (direct and via symlink)
        assert!(
            exec_explore_in_root(&opts, "read_file", &root, &json!({ "path": ".git/config" }))
                .await
                .is_err()
        );
        assert!(
            exec_explore_in_root(&opts, "list_files", &root, &json!({ "subdir": ".git" }))
                .await
                .is_err()
        );
        #[cfg(unix)]
        {
            std::os::unix::fs::symlink(root.join(".git/config"), root.join("sneaky")).unwrap();
            let err = exec_explore_in_root(&opts, "read_file", &root, &json!({ "path": "sneaky" }))
                .await
                .expect_err("symlink into .git must be rejected");
            assert!(err.contains(".git"), "unexpected err: {err}");
        }

        // R2-CLI-11: read_file clamps end_line <= start_line + 500
        let many_lines: String = (1..=800).map(|i| format!("line-{i}\n")).collect();
        fs::write(root.join("many.txt"), many_lines).unwrap();
        let read_res = exec_explore_in_root(
            &opts,
            "read_file",
            &root,
            &json!({ "path": "many.txt", "start_line": 10, "end_line": 9999 }),
        )
        .await
        .unwrap();
        let returned_lines: Vec<&str> = read_res["content"].as_str().unwrap().lines().collect();
        assert_eq!(returned_lines.len(), 501);
        assert_eq!(returned_lines.first().copied(), Some("10: line-10"));
        assert_eq!(returned_lines.last().copied(), Some("510: line-510"));

        // R2-CLI-11: read_file rejects files > MAX_READ_FILE_BYTES (2 MiB)
        fs::write(root.join("huge.txt"), vec![b'a'; (MAX_READ_FILE_BYTES as usize) + 16]).unwrap();
        let huge_err =
            exec_explore_in_root(&opts, "read_file", &root, &json!({ "path": "huge.txt" }))
                .await
                .expect_err("files > 2 MiB must be rejected");
        assert!(huge_err.contains("exceeds maximum read size"), "unexpected err: {huge_err}");
    }

    #[cfg(unix)]
    #[test]
    fn private_workspace_dir_enforces_0700_and_rejects_symlinks() {
        use std::os::unix::fs::PermissionsExt as _;

        let tmp = tempfile::tempdir().unwrap();
        let ws = tmp.path().join("ws");
        ensure_private_dir_0700(&ws).unwrap();
        let mode = fs::symlink_metadata(&ws).unwrap().permissions().mode() & 0o777;
        assert_eq!(mode, 0o700);

        let link = tmp.path().join("ws-link");
        std::os::unix::fs::symlink(&ws, &link).unwrap();
        assert!(ensure_private_dir_0700(&link).is_err());
    }

    #[tokio::test]
    async fn active_tasks_std_mutex_never_leaks_fast_rpcs() {
        let tasks: ActiveTasks = Arc::new(std::sync::Mutex::new(HashMap::new()));
        let mut joins = Vec::new();
        for id in 0..64u64 {
            let tasks_clone = Arc::clone(&tasks);
            let mut map = tasks.lock().unwrap();
            let jh = tokio::spawn(async move {
                let _guard = TaskRegistryGuard { id, tasks: tasks_clone };
            });
            map.insert(id, jh.abort_handle());
            joins.push(jh);
        }
        for jh in joins {
            jh.await.unwrap();
        }
        assert!(tasks.lock().unwrap().is_empty(), "fast RPCs must never leak AbortHandles");
    }

    #[tokio::test]
    async fn ensure_repo_checkout_recovers_from_partial_or_corrupt_workspace() {
        let tmp = tempfile::tempdir().unwrap();
        let ws_root = tmp.path().join("ws");
        ensure_private_dir_0700(&ws_root).unwrap();

        // Create a real local git repository to clone from (using a raw git command without protocol.file.allow=never
        // to set up the origin, and testing corrupt/partial cache recovery + atomic staging cleanup).
        let slug = "owner__demo";
        let cache_root = ws_root.join(slug);

        // Case 1: partial non-empty directory without .git (previously wedged git clone permanently).
        fs::create_dir_all(&cache_root).unwrap();
        fs::write(cache_root.join("stray.txt"), "leftover").unwrap();
        assert!(!is_valid_git_checkout(&cache_root).await);

        // Failed clone into a bad URL cleans up both the partial cache_root and the staging dir!
        let err = ensure_repo_checkout_from_url(
            &ws_root,
            slug,
            "https://127.0.0.1:1/nonexistent.git",
            "owner/demo",
            None,
        )
        .await
        .expect_err("unreachable clone must fail");
        assert!(err.contains("git clone"), "unexpected err: {err}");
        assert!(
            !cache_root.exists(),
            "corrupt partial cache_root must be removed instead of remaining wedged"
        );
        let leftovers: Vec<_> = fs::read_dir(&ws_root).unwrap().flatten().collect();
        assert!(
            leftovers.is_empty(),
            "failed staging clone dir must be cleaned up automatically: {leftovers:?}"
        );

        // Case 2: partial .git directory without valid HEAD.
        fs::create_dir_all(cache_root.join(".git")).unwrap();
        assert!(!is_valid_git_checkout(&cache_root).await);
        let _ = ensure_repo_checkout_from_url(
            &ws_root,
            slug,
            "https://127.0.0.1:1/nonexistent.git",
            "owner/demo",
            None,
        )
        .await;
        assert!(!cache_root.exists(), "partial .git without HEAD must be purged");

        // Case 3: valid git repo in cache_root is preserved and reused without recloning.
        fs::create_dir_all(&cache_root).unwrap();
        for args in [
            vec!["init", "-b", "main"],
            vec!["config", "user.name", "Spock"],
            vec!["config", "user.email", "spock@spocklang.dev"],
        ] {
            let st =
                host_git_command().current_dir(&cache_root).args(&args).status().await.unwrap();
            assert!(st.success());
        }
        fs::write(cache_root.join("hello.txt"), "ok\n").unwrap();
        assert!(
            host_git_command()
                .current_dir(&cache_root)
                .args(["add", "-A"])
                .status()
                .await
                .unwrap()
                .success()
        );
        assert!(
            host_git_command()
                .current_dir(&cache_root)
                .args(["commit", "-m", "init"])
                .status()
                .await
                .unwrap()
                .success()
        );
        assert!(is_valid_git_checkout(&cache_root).await);
        let reused = ensure_repo_checkout_from_url(
            &ws_root,
            slug,
            "https://127.0.0.1:1/should-not-be-called.git",
            "owner/demo",
            None,
        )
        .await
        .expect("valid cached repo must be reused");
        assert_eq!(reused, cache_root);
    }

    #[cfg(unix)]
    #[tokio::test]
    async fn run_capped_command_bounds_unbounded_output_and_terminates_child() {
        let mut cmd = TokioCommand::new("sh");
        cmd.kill_on_drop(true)
            .args(["-c", "while true; do printf 'AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA\\n'; done"]);
        let started = Instant::now();
        let out = run_capped_command(cmd, 4096, 1024).await.unwrap();
        assert!(out.truncated, "infinite stdout must trigger truncation");
        assert!(!out.success, "truncated command must not report success");
        assert_eq!(out.stdout.len(), 4096, "stdout must be strictly capped at max_stdout");
        assert!(
            started.elapsed() < Duration::from_secs(5),
            "capped command must kill runaway producer promptly"
        );
    }
}
