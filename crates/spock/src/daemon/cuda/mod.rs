//! One private context per Linux daemon, on a dedicated subprocess's main
//! thread. The daemon never loads CUDA or deserializes a client's IR.
mod supervisor;

use std::{
    env, fs,
    io::{self, BufRead as _, Read as _, Write as _},
    os::unix::fs::MetadataExt as _,
    path::PathBuf,
    sync::{
        Arc,
        atomic::{AtomicU64, Ordering},
    },
};

use jsonrpc_core::{Error as RpcError, IoHandler, Value};
use serde::{Deserialize, Serialize};
use spock_engine::{Options, Report};
use spock_gpu::{CudaSession, GpuCheckResult, GpuStats, layout::Ineligible};
use spock_ir::Program;

use super::client::Client;
use super::default_socket_path;

const MAX_FRAME: usize = 16 * 1024 * 1024;

// One socket can outlive an upgrade or be shared between shells selecting
// different devices. Never run a program against a different checker or GPU.
fn executable_id() -> Result<String, String> {
    let exe = fs::metadata("/proc/self/exe").map_err(|e| e.to_string())?;
    Ok(format!("{}:{}", exe.dev(), exe.ino()))
}

fn identity() -> Result<String, String> {
    let mut hash = blake3::Hasher::new();
    for key in [
        "CUDA_VISIBLE_DEVICES",
        "CUDA_DEVICE_ORDER",
        "CUDA_CACHE_DISABLE",
        "CUDA_CACHE_PATH",
        "PATH",
        "SPOCK_GPU_FORCE_MIXED_RADIX",
        "SPOCK_LIVE_KEPT_EDGES",
        "SPOCK_CUDA_OPT",
        "SPOCK_CUDA_NO_CACHE",
        "SPOCK_VM",
        "LD_LIBRARY_PATH",
    ] {
        if let Some(v) = env::var_os(key) {
            hash.update(key.as_bytes());
            hash.update(b"\0");
            hash.update(v.as_encoded_bytes());
        }
        hash.update(b"\0");
    }
    Ok(format!("{}:{}", executable_id()?, hash.finalize().to_hex()))
}

// Send the exact lowered program being reported, including imports, bindings
// and spans. Reopening the entry file could check a different revision.
#[derive(Clone, Serialize, Deserialize)]
struct Check<P> {
    program: P,
    workers: usize,
    max_distinct: Option<u64>,
    coi: bool,
    por: bool,
    cache: Option<PathBuf>,
}

#[derive(Serialize, Deserialize)]
enum Answer {
    Ready,
    Ineligible(String),
    Checked {
        report: Box<Report>,
        state_words: usize,
        int_bits: u32,
        compile_ms: f64,
        bfs_ms: f64,
        replayed_on_cpu: bool,
    },
}

#[derive(Serialize, Deserialize)]
struct Response {
    pid: u32,
    answer: Result<Answer, String>,
}

// Keep the inner JSON opaque through JSON-RPC. Deep syntax trees and large
// integer literals must never get coerced through a JSON Value.
#[derive(Serialize, Deserialize)]
struct Frame {
    request: String,
}

pub(super) fn register(io: &mut IoHandler, activity: Arc<AtomicU64>) {
    io.add_sync_method("cuda.identity", |_| {
        identity().map(Value::String).map_err(RpcError::invalid_params)
    });
    let supervisor = supervisor::Supervisor::default();
    io.add_sync_method("cuda.check", move |params: jsonrpc_core::Params| {
        let Frame { request } = params.parse()?;
        activity.store(super::server::epoch_ms(), Ordering::Relaxed);
        let reply = supervisor.exchange(request);
        activity.store(super::server::epoch_ms(), Ordering::Relaxed);
        reply
            .map(Value::String)
            .map_err(|message| RpcError { message, ..RpcError::internal_error() })
    });
}

fn exchange(
    client: &mut Client,
    request: Option<Check<&Program>>,
) -> Result<(u32, Answer), String> {
    if client.call::<_, String>("cuda.identity", &serde_json::json!({}))? != identity()? {
        return Err("different daemon executable or CUDA environment".into());
    }
    let frame = Frame { request: serde_json::to_string(&request).map_err(|e| e.to_string())? };
    let reply: String = client.call("cuda.check", &frame)?;
    let Response { pid, answer } = serde_json::from_str(&reply).map_err(|e| e.to_string())?;
    Ok((pid, answer?))
}

/// Create the worker and wait for a current CUDA context.
pub fn prewarm(client: &mut Client) -> Result<u32, String> {
    match exchange(client, None)? {
        (pid, Answer::Ready) => Ok(pid),
        _ => Err("unexpected reply from CUDA worker".into()),
    }
}

/// A transport error returns control to the ordinary local GPU path.
/// The caller retains ownership of all UI, caching and CPU fallback decisions.
pub fn check(
    program: &Program,
    opts: &Options,
    cache: Option<PathBuf>,
) -> Result<(u32, GpuCheckResult), String> {
    let Options {
        workers,
        progress,
        max_distinct,
        max_generated,
        max_duration,
        max_memory_bytes,
        coi,
        por,
        auto_symmetry,
    } = *opts;
    if progress
        || max_generated.is_some()
        || max_duration.is_some()
        || max_memory_bytes.or_else(spock_engine::memory::env_max_memory).is_some()
        || auto_symmetry
    {
        return Err("check requires local options".into());
    }
    let cache = cache.map(std::path::absolute).transpose().map_err(|e| e.to_string())?;
    let job = Check { program, workers, max_distinct, coi, por, cache };
    let mut client = Client::connect_for_cuda()?;
    let (pid, result) = match exchange(&mut client, Some(job.clone())) {
        Err(reason) => {
            // A daemon left over from another spock build refuses the check
            // and would make this one run without the resident worker. Stop
            // it and start a daemon from this executable; a different CUDA
            // environment on the same executable still falls back.
            let peer: String = client.call("cuda.identity", &serde_json::json!({}))?;
            let ours = executable_id()?;
            if !reason.contains("different daemon") || peer.starts_with(&format!("{ours}:")) {
                return Err(reason);
            }
            let _: Result<Value, _> = client.call("shutdown", &serde_json::json!({}));
            drop(client);
            let path = default_socket_path();
            Client::wait_gone(&path)?;
            let mut fresh = Client::start_for_cuda(path)?;
            exchange(&mut fresh, Some(job))?
        }
        Ok(ok) => ok,
    };
    let result = match result {
        Answer::Ineligible(reason) => GpuCheckResult::Ineligible(Ineligible::new(reason)),
        Answer::Checked { report, state_words, int_bits, compile_ms, bfs_ms, replayed_on_cpu } => {
            GpuCheckResult::Checked {
                report: *report,
                int_bits,
                replayed_on_cpu,
                stats: GpuStats { state_words, compile_ms, bfs_ms, ..GpuStats::default() },
            }
        }
        Answer::Ready => return Err("missing CUDA check result".into()),
    };
    Ok((pid, result))
}

fn run(session: &mut CudaSession, line: &str) -> Result<Answer, String> {
    let Some(job) =
        serde_json::from_str::<Option<Check<Program>>>(line).map_err(|e| e.to_string())?
    else {
        // `daemon start --gpu` asks for a worker with its context already current.
        session.ensure_context()?;
        return Ok(Answer::Ready);
    };
    job.program.validate().map_err(|e| format!("invalid GPU program: {e:?}"))?;
    let options = Options {
        workers: job.workers,
        progress: false,
        max_distinct: job.max_distinct,
        max_generated: None,
        max_duration: None,
        max_memory_bytes: None,
        coi: job.coi,
        por: job.por,
        auto_symmetry: false,
    };
    spock_engine::memory::reset_oom();
    match session.check(&job.program, &options, job.cache.as_deref())? {
        GpuCheckResult::Ineligible(why) => Ok(Answer::Ineligible(why.reason)),
        GpuCheckResult::Checked { report, stats, int_bits, replayed_on_cpu } => {
            Ok(Answer::Checked {
                report: Box::new(report),
                state_words: stats.state_words,
                int_bits,
                compile_ms: stats.compile_ms,
                bfs_ms: stats.bfs_ms,
                replayed_on_cpu,
            })
        }
    }
}

/// Private pipe protocol. EOF also terminates the child if the daemon exits.
pub fn worker() -> io::Result<()> {
    let mut input = io::stdin().lock();
    let mut output = io::stdout().lock();
    let mut session = CudaSession::new();
    loop {
        let mut line = String::new();
        input.by_ref().take(MAX_FRAME as u64).read_line(&mut line)?;
        if !line.ends_with('\n') {
            return Ok(());
        }
        if line == "\n" {
            output.write_all(b"\n")?;
            output.flush()?;
            continue;
        }
        let answer = match &mut session {
            Ok(session) => run(session, &line),
            Err(reason) => Err(reason.clone()),
        };
        let bytes = serde_json::to_vec(&Response { pid: std::process::id(), answer })?;
        if bytes.len() >= MAX_FRAME {
            return Ok(());
        }
        output.write_all(&bytes)?;
        output.write_all(b"\n")?;
        output.flush()?;
        if !session.as_ref().is_ok_and(|s| s.healthy()) {
            return Ok(());
        }
    }
}
