//! JSON-RPC 2.0 client for talking to `spock daemon` over a Unix domain socket.

use std::{
    path::{Path, PathBuf},
    process::{Command, Stdio},
    time::{Duration, Instant},
};

use serde::{Serialize, de::DeserializeOwned};
use serde_json::Value;

use crate::daemon::default_socket_path;

#[cfg(unix)]
use std::{
    io::{BufRead as _, BufReader, Read as _, Write as _},
    os::unix::net::UnixStream,
};

const CONNECT_TIMEOUT: Duration = Duration::from_secs(6);
const IO_TIMEOUT: Duration = Duration::from_secs(120);
#[cfg(unix)]
const MAX_RPC_LINE_BYTES: u64 = 16 * 1024 * 1024; // 16 MiB

pub struct Client {
    #[cfg(unix)]
    reader: BufReader<UnixStream>,
    #[cfg(not(unix))]
    _unsupported: (),
    next_id: u64,
}

impl Client {
    /// Connects to an already-running `spock daemon` without spawning one.
    pub fn connect(socket: Option<&Path>) -> Result<Self, String> {
        #[cfg(unix)]
        {
            let path = socket.map(Path::to_path_buf).unwrap_or_else(default_socket_path);
            let stream = UnixStream::connect(&path).map_err(|e| {
                format!("failed to connect to spock daemon at {}: {e}", path.display())
            })?;
            crate::daemon::verify_peer_uid(&stream)?;
            let _ = stream.set_read_timeout(Some(IO_TIMEOUT));
            let _ = stream.set_write_timeout(Some(IO_TIMEOUT));
            Ok(Self { reader: BufReader::new(stream), next_id: 1 })
        }
        #[cfg(not(unix))]
        {
            let _ = socket;
            Err("spock daemon Unix domain sockets are only supported on Unix platforms (use `spock daemon serve --stdio`)".into())
        }
    }

    /// Connects to `spock daemon`, auto-spawning a detached daemon via the current `spock` executable
    /// (`spock daemon serve --socket ...`) if none is running yet.
    pub fn connect_or_start(socket: Option<&Path>) -> Result<Self, String> {
        let path = socket.map(Path::to_path_buf).unwrap_or_else(default_socket_path);
        if let Ok(client) = Self::connect(Some(&path)) {
            return Ok(client);
        }
        spawn_detached(&path)?;
        Self::wait_for(path)
    }

    // Automatic GPU checks must use this same binary (even when renamed).
    // Avoid activating unrelated cloud services on an implicit start.
    #[cfg(all(target_os = "linux", not(target_env = "musl")))]
    pub(super) fn connect_for_cuda() -> Result<Self, String> {
        let path = default_socket_path();
        if let Ok(client) = Self::connect(Some(&path)) {
            return Ok(client);
        }
        Self::start_for_cuda(path)
    }

    /// Start a daemon from this executable after one left over from another
    /// build was asked to stop, waiting for it to release the socket.
    #[cfg(all(target_os = "linux", not(target_env = "musl")))]
    pub(super) fn start_for_cuda(path: PathBuf) -> Result<Self, String> {
        if !Path::new("/dev/nvidiactl").exists() && !Path::new("/dev/dxg").exists() {
            return Err("no local NVIDIA device".into());
        }
        super::ensure_secure_socket_dir(&path)?;
        use std::os::unix::process::CommandExt as _;
        Command::new("/proc/self/exe")
            .process_group(0)
            .args(["daemon", "serve", "--no-mesh", "--no-cloud", "--idle-secs", "600", "--socket"])
            .arg(&path)
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .spawn()
            .map_err(|e| format!("failed to start GPU daemon: {e}"))?;
        Self::wait_for(path)
    }

    /// Wait until the daemon on `path` has released its socket lock, after
    /// asking it to stop. The lock outlives the socket file while the old
    /// daemon joins its worker threads, so a replacement started as soon as
    /// the file is gone would exit as "already running".
    #[cfg(all(target_os = "linux", not(target_env = "musl")))]
    pub(super) fn wait_gone(path: &Path) -> Result<(), String> {
        let lock = crate::daemon::server::socket_lock_path(path);
        let deadline = Instant::now() + CONNECT_TIMEOUT;
        while Instant::now() < deadline {
            if !path.exists() && crate::daemon::server::socket_lock_is_free(&lock) {
                return Ok(());
            }
            std::thread::sleep(Duration::from_millis(10));
        }
        Err("timed out waiting for the previous spock daemon to stop".into())
    }

    fn wait_for(path: PathBuf) -> Result<Self, String> {
        let deadline = Instant::now() + CONNECT_TIMEOUT;
        let mut backoff = Duration::from_millis(15);
        while Instant::now() < deadline {
            if let Ok(client) = Self::connect(Some(&path)) {
                return Ok(client);
            }
            std::thread::sleep(backoff);
            backoff = (backoff * 2).min(Duration::from_millis(150));
        }
        Self::connect(Some(&path))
            .map_err(|e| format!("timed out waiting for spock daemon to start: {e}"))
    }

    /// Sends one JSON-RPC 2.0 request and parses the typed result.
    pub fn call<P: Serialize, R: DeserializeOwned>(
        &mut self,
        method: &str,
        params: &P,
    ) -> Result<R, String> {
        #[cfg(unix)]
        {
            let id = self.next_id;
            self.next_id += 1;
            // Keep the opaque CUDA frame borrowed until the one wire encoding.
            // Building an intermediate JSON tree copies the entire program.
            #[derive(Serialize)]
            struct Request<'a, P> {
                id: u64,
                jsonrpc: &'static str,
                method: &'a str,
                params: &'a P,
            }
            let req = Request { id, jsonrpc: "2.0", method, params };
            let mut line =
                serde_json::to_string(&req).map_err(|e| format!("serialize req: {e}"))?;
            line.push('\n');
            if line.len() as u64 > MAX_RPC_LINE_BYTES {
                return Err("request exceeds the daemon frame limit".into());
            }
            {
                let stream = self.reader.get_mut();
                // A healthy local GPU check may take more than 120 seconds.
                // Never time it out and start a competing copy in the CLI.
                let timeout = match method {
                    "cuda.identity" => Some(Duration::from_secs(2)),
                    "cuda.check" => None,
                    _ => Some(IO_TIMEOUT),
                };
                stream.set_read_timeout(timeout).map_err(|e| e.to_string())?;
                stream
                    .write_all(line.as_bytes())
                    .map_err(|e| format!("write to spock daemon: {e}"))?;
                stream.flush().map_err(|e| format!("flush to spock daemon: {e}"))?;
            }

            // A long check no longer needs its serialized request while it waits.
            drop(line);
            let mut buf = Vec::new();
            let n = (&mut self.reader)
                .take(MAX_RPC_LINE_BYTES + 1)
                .read_until(b'\n', &mut buf)
                .map_err(|e| format!("read from spock daemon: {e}"))?;
            if n == 0 {
                return Err("spock daemon closed the connection unexpectedly".into());
            }
            if (n as u64) > MAX_RPC_LINE_BYTES {
                return Err(format!(
                    "spock daemon response exceeded max line size ({MAX_RPC_LINE_BYTES} bytes)"
                ));
            }
            let resp_line = String::from_utf8(buf)
                .map_err(|e| format!("invalid UTF-8 in spock daemon response: {e}"))?;
            let mut resp: Value = serde_json::from_str(&resp_line)
                .map_err(|e| format!("invalid JSON-RPC response from spock daemon: {e}"))?;
            if resp.get("id").and_then(Value::as_u64) != Some(id) {
                return Err(format!(
                    "JSON-RPC response id mismatch: expected {id}, got {}",
                    resp.get("id").unwrap_or(&Value::Null)
                ));
            }
            if let Some(err) = resp.get("error") {
                let msg =
                    err.get("message").and_then(Value::as_str).unwrap_or("unknown daemon error");
                return Err(msg.to_owned());
            }
            let result = resp.get_mut("result").map(Value::take).unwrap_or(Value::Null);
            serde_json::from_value(result)
                .map_err(|e| format!("decode spock daemon result for `{method}`: {e}"))
        }
        #[cfg(not(unix))]
        {
            let _ = (method, params);
            Err("spock daemon client is only supported on Unix platforms".into())
        }
    }
}

/// Spawns a detached `spock daemon serve` process bound to `socket`.
///
/// Prefers invoking the current `spock` executable (or sibling `spock` in `target/debug/`
/// when running inside an integration test) so auto-start always works across `cargo test`,
/// `cargo install`, standalone binaries, and `npm/spock-cli`.
pub fn spawn_detached(socket: &Path) -> Result<(), String> {
    let mut cmd = build_daemon_command(socket)?;
    cmd.stdin(Stdio::null()).stdout(Stdio::null()).stderr(Stdio::null());
    cmd.spawn().map_err(|e| format!("failed to spawn spock daemon: {e}"))?;
    Ok(())
}

fn build_daemon_command(socket: &Path) -> Result<Command, String> {
    if let Ok(exe) = std::env::current_exe() {
        let stem = exe.file_stem().and_then(|s| s.to_str()).unwrap_or("");
        if stem == "spock" {
            let mut cmd = Command::new(&exe);
            cmd.arg("daemon").arg("serve").arg("--socket").arg(socket);
            return Ok(cmd);
        }
        // Running inside an integration test binary (`target/debug/deps/...`): look for sibling
        // `spock` in parent (`target/debug/`).
        if let Some(dir) = exe.parent() {
            for d in [Some(dir), dir.parent()].into_iter().flatten() {
                let spock = d.join(if cfg!(windows) { "spock.exe" } else { "spock" });
                if spock.is_file() {
                    let mut cmd = Command::new(spock);
                    cmd.arg("daemon").arg("serve").arg("--socket").arg(socket);
                    return Ok(cmd);
                }
            }
        }
    }
    let mut cmd = Command::new(PathBuf::from("spock"));
    cmd.arg("daemon").arg("serve").arg("--socket").arg(socket);
    Ok(cmd)
}
