//! `spock cloud`: connect to and dispatch `test`, `check`, and `prove` workloads to a
//! remote Cloudflare Workers + Containers deployment (`./cloud/`).

use std::{
    collections::{BTreeMap, HashMap, HashSet},
    fs,
    path::{Component, Path, PathBuf},
    process::{Command, ExitCode},
    time::Duration,
};

use serde::{Deserialize, Serialize};
use sha2::{Digest as _, Sha256};

use crate::{SPEC_ERROR, specs};

/// Shared `--cloud` / `--local` flags embedded in `spock test`, `spock check`, and `spock prove`.
#[derive(clap::Args, Clone, Copy, Debug, Default)]
pub(crate) struct CloudTargetArgs {
    /// Run remotely on the connected `spock cloud` endpoint.
    #[arg(long, hide = true, conflicts_with = "local")]
    pub(crate) cloud: bool,
    /// Force local execution even when `spock cloud` is enabled by default.
    #[arg(long, hide = true, conflicts_with = "cloud")]
    pub(crate) local: bool,
}

#[derive(clap::Args)]
pub struct CloudArgs {
    #[command(subcommand)]
    command: CloudCommand,
}

#[derive(clap::Subcommand)]
enum CloudCommand {
    /// Sign in to Spock Cloud in your browser (device-code flow) and save a scoped CLI token.
    Login {
        /// Spock Cloud base URL (defaults to `https://cloud.spocklang.dev` or saved endpoint).
        #[arg(default_value = "https://cloud.spocklang.dev")]
        url: String,
        /// Custom device label shown in Settings -> Personal Tokens.
        #[arg(long, value_name = "NAME")]
        name: Option<String>,
        /// Print the verification URL instead of auto-opening your browser.
        #[arg(long)]
        no_browser: bool,
        /// Make Spock Cloud the default execution target for `spock test` / `check` / `prove`.
        #[arg(long)]
        default: bool,
        /// Emit machine-readable JSON.
        #[arg(long)]
        json: bool,
    },
    /// Sign out and remove saved Spock Cloud credentials.
    Logout {
        /// Emit machine-readable JSON.
        #[arg(long)]
        json: bool,
    },
    /// Join this machine as a private Spock Cloud compute node via background `spock daemon`.
    Join {
        /// Spock Cloud base URL (defaults to saved `spock cloud login` endpoint).
        url: Option<String>,
        /// Override Bearer token (defaults to saved `spock cloud login` token or `$SPOCK_CLOUD_TOKEN`).
        #[arg(long, value_name = "TOKEN")]
        token: Option<String>,
        /// Display name shown in Spock Cloud -> Nodes (defaults to machine hostname).
        #[arg(long, value_name = "NAME")]
        name: Option<String>,
        /// Concurrent campaign/verification slots advertised by this machine.
        #[arg(long, value_name = "N")]
        slots: Option<u32>,
        /// Run target repo commands inside a hardened Docker container (`--network=none`,
        /// `--cap-drop=ALL`, non-root); required to enable remote `explore/run_cmd`.
        #[arg(long)]
        docker: bool,
        /// Extra capability tags (repeatable).
        #[arg(long = "tag", value_name = "TAG")]
        tags: Vec<String>,
        /// Stay attached in the foreground instead of running inside background `spock daemon`.
        #[arg(long)]
        foreground: bool,
    },
    /// Disconnect this machine from Spock Cloud compute nodes (keeps CLI login).
    Leave,
    /// Connect to a `spock cloud` Worker or join a P2P `spock daemon` mesh peer.
    Connect {
        /// Base URL of a `spock cloud` Worker (e.g. `https://spock.example.com`) or a P2P `spock daemon` peer (e.g. `http://192.168.0.98:7420`).
        url: String,
        /// Optional static Bearer auth token (falls back to `$SPOCK_CLOUD_TOKEN` / `$SPOCK_MESH_TOKEN`; omit to use Cloudflare Access).
        #[arg(long, value_name = "TOKEN")]
        token: Option<String>,
        /// Force Cloudflare Access authentication via `cloudflared access token/login`.
        #[arg(long, conflicts_with = "token")]
        access: bool,
        /// Automatically route `spock test`, `spock check`, and `spock prove` to the cloud/cluster by default.
        #[arg(long)]
        default: bool,
        /// Reachable URL to advertise when joining a P2P `spock daemon` mesh (defaults to auto-detected LAN IP).
        #[arg(long, value_name = "URL")]
        advertise: Option<String>,
        /// Custom node ID when joining a P2P `spock daemon` mesh (defaults to sanitized hostname).
        #[arg(long, value_name = "ID")]
        node_id: Option<String>,
        /// Max concurrent shard slots advertised when joining a P2P `spock daemon` mesh.
        #[arg(long, value_name = "N")]
        slots: Option<u32>,
        /// Extra capability tags when joining a P2P `spock daemon` mesh (repeatable).
        #[arg(long = "tag", value_name = "TAG")]
        tags: Vec<String>,
        /// Emit machine-readable JSON.
        #[arg(long)]
        json: bool,
    },
    /// Disconnect and clear saved `spock cloud` configuration.
    Disconnect {
        /// Emit machine-readable JSON.
        #[arg(long)]
        json: bool,
    },
    /// Show cluster/cloud health, connected endpoint, and live P2P mesh nodes.
    Status {
        /// Stop scheduling new shards onto a cluster node.
        #[arg(long, value_name = "NODE", conflicts_with = "undrain")]
        drain: Option<String>,
        /// Resume scheduling shards onto a drained cluster node.
        #[arg(long, value_name = "NODE", conflicts_with = "drain")]
        undrain: Option<String>,
        /// Emit machine-readable JSON.
        #[arg(long)]
        json: bool,
    },
    /// List cloud jobs, view job logs, or cancel a running job.
    Jobs {
        /// Show only currently running jobs (when listing).
        #[arg(long)]
        running: bool,
        /// Emit machine-readable JSON.
        #[arg(long, global = true)]
        json: bool,
        #[command(subcommand)]
        command: Option<JobsCommand>,
    },
    /// Submit, inspect, verify, and triage 2-commit DST bug findings.
    Findings {
        #[command(subcommand)]
        command: FindingsCommand,
    },
}

#[derive(clap::Subcommand, Debug)]
enum JobsCommand {
    /// Show logs for a cloud job by ID.
    Logs {
        /// Job ID from `spock cloud jobs`.
        job_id: String,
    },
    /// Cancel a running cloud job by ID.
    Cancel {
        /// Job ID from `spock cloud jobs`.
        job_id: String,
        /// Optional cancellation reason recorded in job logs.
        #[arg(long)]
        reason: Option<String>,
    },
}

#[derive(clap::Subcommand, Debug)]
pub enum FindingsCommand {
    /// List findings stored in spock cloud KeystoneDB.
    List {
        /// Optional status filter (pending_verify, verified, rejected, review, pr_opened, merged, dismissed).
        #[arg(long)]
        status: Option<String>,
        /// Optional substring filter on repository name.
        #[arg(long)]
        repo: Option<String>,
        /// Emit machine-readable JSON.
        #[arg(long)]
        json: bool,
    },
    /// Show full details (report, 2-commit patches, verifier log) for a finding ID.
    Show {
        /// Finding ID.
        finding_id: String,
        /// Emit machine-readable JSON.
        #[arg(long)]
        json: bool,
    },
    /// Submit a 2-commit finding (01-repro.patch + 02-fix.patch) and optionally run mechanical verification.
    Submit(Box<SubmitFindingArgs>),
    /// Trigger mechanical 2-commit verification in VerifierSandbox for an existing finding.
    Verify {
        /// Finding ID.
        finding_id: String,
        /// Optional Cloudflare Container instance type override (e.g. standard-2, standard-3, standard-4).
        #[arg(long)]
        instance_type: Option<String>,
        /// Emit machine-readable JSON.
        #[arg(long)]
        json: bool,
    },
    /// Update triage status (review, dismissed, pr_opened, merged).
    Triage {
        /// Finding ID.
        finding_id: String,
        /// New triage status.
        #[arg(long)]
        status: String,
        /// Optional PR URL when marking pr_opened / merged.
        #[arg(long)]
        pr_url: Option<String>,
        /// Emit machine-readable JSON.
        #[arg(long)]
        json: bool,
    },
}

#[derive(clap::Args, Debug)]
pub struct SubmitFindingArgs {
    /// Target repository (e.g. `owner/repo`).
    #[arg(long)]
    repo: String,
    /// Pinned base commit SHA.
    #[arg(long)]
    base_sha: String,
    /// Branch slug for the 2-commit branch (lowercase alphanumeric/._-).
    #[arg(long)]
    bug_slug: String,
    /// Short bug title (used for Commit 2 message `fix: <title>`).
    #[arg(long)]
    title: String,
    /// Path to Commit 1 standalone reproduction test patch (`01-repro.patch`).
    #[arg(long)]
    repro_patch: PathBuf,
    /// Path to Commit 2 minimal surgical fix patch (`02-fix.patch`).
    #[arg(long)]
    fix_patch: PathBuf,
    /// Command executed to verify Commit 1 FAILS on base_sha and PASSES after Commit 2.
    #[arg(long)]
    repro_cmd: String,
    /// Optional upstream test suite command that must PASS after Commit 2.
    #[arg(long)]
    suite_cmd: Option<String>,
    /// Optional path to markdown report (`report.md`).
    #[arg(long)]
    report: Option<PathBuf>,
    /// Optional local repository directory to pack (sans .git/secrets) and upload for verification.
    #[arg(long)]
    repo_dir: Option<PathBuf>,
    /// Optional pre-packed repo tarball (.tar / .tar.gz) to upload for verification.
    #[arg(long)]
    repo_tar: Option<PathBuf>,
    /// Optional offline dependency vendor tarball (.tar / .tar.gz) to upload for verification.
    #[arg(long)]
    vendor_tar: Option<PathBuf>,
    /// Severity: critical, high, medium, or low.
    #[arg(long, default_value = "high")]
    severity: String,
    /// Ecosystem (rust, go, python, ruby, js, beam).
    #[arg(long, default_value = "rust")]
    ecosystem: String,
    /// Visibility: public or private.
    #[arg(long, default_value = "public")]
    visibility: String,
    /// Optional Spock DST failing seed number.
    #[arg(long)]
    seed: Option<u64>,
    /// Optional Spock DST seed replay command.
    #[arg(long)]
    replay_cmd: Option<String>,
    /// Bypass deduplication and create a fresh finding record.
    #[arg(long)]
    force: bool,
    /// Immediately execute mechanical 2-commit verification in VerifierSandbox.
    #[arg(long)]
    verify: bool,
    /// Emit machine-readable JSON.
    #[arg(long)]
    json: bool,
}

#[derive(Debug, Clone, Copy, Default, Serialize, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "kebab-case")]
pub(crate) enum AuthMode {
    #[default]
    Bearer,
    Access,
    None,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize, PartialEq, Eq)]
pub(crate) struct CloudConfig {
    pub(crate) endpoint: String,
    #[serde(default)]
    pub(crate) auth_mode: AuthMode,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) token: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) user: Option<String>,
    #[serde(default)]
    pub(crate) default: bool,
    #[serde(default)]
    pub(crate) node_joined: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) node_name: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) node_slots: Option<u32>,
    #[serde(default)]
    pub(crate) node_docker: bool,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub(crate) node_tags: Vec<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub(crate) struct ContainerPoolInfo {
    #[serde(default)]
    pub(crate) max_instances: Option<u64>,
    #[serde(default)]
    pub(crate) default_instance_type: String,
    #[serde(default)]
    pub(crate) default_shards: Option<u64>,
    #[serde(default)]
    pub(crate) scheduling_policy: String,
    #[serde(default)]
    pub(crate) inactivity_timeout_ms: Option<u64>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub(crate) struct HealthResponse {
    pub(crate) ok: bool,
    #[serde(default)]
    pub(crate) service: String,
    #[serde(default)]
    pub(crate) version: String,
    #[serde(default)]
    pub(crate) protocol_version: u32,
    #[serde(default)]
    pub(crate) runtimes: Vec<String>,
    #[serde(default)]
    pub(crate) auth_required: bool,
    #[serde(default)]
    pub(crate) authenticated: bool,
    #[serde(default)]
    pub(crate) container_pool: Option<ContainerPoolInfo>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub(crate) struct ArtifactRef {
    pub(crate) path: String,
    pub(crate) hash: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) kind: Option<String>,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub(crate) extract: bool,
}

#[derive(Debug, Clone)]
pub(crate) struct LocalArtifact {
    pub(crate) rel_path: String,
    pub(crate) disk_path: PathBuf,
    pub(crate) kind: &'static str,
    pub(crate) extract: bool,
    pub(crate) bytes: Option<Vec<u8>>,
}

#[derive(Debug, Deserialize)]
struct ArtifactCheckResponse {
    #[allow(dead_code)]
    present: Vec<String>,
    missing: Vec<String>,
}

#[derive(Debug, Serialize)]
pub(crate) struct CloudTestRequest {
    pub(crate) files: Vec<ArtifactRef>,
    pub(crate) spec: String,
    pub(crate) test_name: String,
    pub(crate) runtime: String,
    pub(crate) mode: String,
    pub(crate) seed_start: u64,
    pub(crate) seed_end: u64,
    pub(crate) steps: u64,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) root: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) shards: Option<u64>,
    pub(crate) stop_on_fail: bool,
    pub(crate) expect: String,
    pub(crate) coverage: String,
    pub(crate) single_seed: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) snapshot_id: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) instance_type: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) pool: Option<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub(crate) entry_bins: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub(crate) runtime_cmds: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) node: Option<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub(crate) tags: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) min_spock_version: Option<String>,
    #[serde(rename = "async", skip_serializing_if = "std::ops::Not::not")]
    pub(crate) r#async: bool,
}

#[derive(Debug, Deserialize)]
pub(crate) struct CloudTestMeta {
    #[allow(dead_code)]
    pub(crate) shards_requested: u64,
    #[allow(dead_code)]
    pub(crate) shards_completed: u64,
    #[allow(dead_code)]
    pub(crate) stopped_early: bool,
    #[allow(dead_code)]
    pub(crate) wall_ms: u64,
    #[allow(dead_code)]
    pub(crate) runner_ids: Vec<String>,
}

#[derive(Debug, Deserialize)]
pub(crate) struct CloudTestResponse {
    pub(crate) result: serde_json::Value,
    #[allow(dead_code)]
    pub(crate) cloud: CloudTestMeta,
}

#[derive(Debug, Serialize)]
pub(crate) struct CloudCheckRequest {
    pub(crate) files: Vec<ArtifactRef>,
    pub(crate) paths: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) model: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) filter: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) root: Option<String>,
    pub(crate) json: bool,
    pub(crate) quiet: bool,
    pub(crate) ignore_expect: bool,
    pub(crate) no_cache: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) workers: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) max_distinct: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) max_seconds: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) max_memory: Option<String>,
    pub(crate) symbolic: bool,
    pub(crate) depth: usize,
    pub(crate) solver: String,
    pub(crate) timeout: u64,
    pub(crate) dump_smt: bool,
    pub(crate) no_coi: bool,
    pub(crate) no_por: bool,
    pub(crate) exact: bool,
    pub(crate) auto_symmetry: bool,
}

#[derive(Debug, Serialize)]
pub(crate) struct CloudProveRequest {
    pub(crate) files: Vec<ArtifactRef>,
    pub(crate) paths: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) model: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) filter: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) root: Option<String>,
    pub(crate) json: bool,
    pub(crate) quiet: bool,
    pub(crate) ignore_expect: bool,
    pub(crate) no_cache: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) workers: Option<u64>,
    pub(crate) solver: String,
    pub(crate) timeout: u64,
    pub(crate) no_vacuity: bool,
    pub(crate) dump_smt: bool,
    pub(crate) triage_depth: usize,
}

#[derive(Debug, Deserialize)]
pub(crate) struct CommandRunResponse {
    pub(crate) exit_code: i32,
    pub(crate) stdout: String,
    pub(crate) stderr: String,
    #[allow(dead_code)]
    pub(crate) elapsed_ms: u64,
    #[allow(dead_code)]
    pub(crate) runner_id: String,
}

/// Where a command (`test`, `check`, `prove`) should run.
pub(crate) enum Target {
    Local,
    Cloud(CloudConfig),
}

pub(crate) fn resolve_target(args: CloudTargetArgs) -> Result<Target, String> {
    if args.local {
        return Ok(Target::Local);
    }
    let saved = load_config()?;
    if args.cloud {
        let Some(cfg) = saved else {
            return Err(
                "not connected to spock cloud (run `spock cloud connect <URL> --token <TOKEN>`)"
                    .into(),
            );
        };
        return Ok(Target::Cloud(cfg));
    }
    if let Some(cfg) = saved
        && cfg.default
    {
        return Ok(Target::Cloud(cfg));
    }
    Ok(Target::Local)
}

pub fn run(args: CloudArgs) -> ExitCode {
    match args.command {
        CloudCommand::Login { url, name, no_browser, default, json } => {
            run_login(url, name, no_browser, default, json)
        }
        CloudCommand::Logout { json } => run_disconnect(json),
        CloudCommand::Join { url, token, name, slots, docker, tags, foreground } => {
            run_join(url, token, name, slots, docker, tags, foreground)
        }
        CloudCommand::Leave => run_leave(),
        CloudCommand::Connect {
            url,
            token,
            access,
            default,
            advertise,
            node_id,
            slots,
            tags,
            json,
        } => run_connect(url, token, access, default, advertise, node_id, slots, tags, json),
        CloudCommand::Disconnect { json } => run_disconnect(json),
        CloudCommand::Status { drain, undrain, json } => {
            if let Some(node) = drain {
                run_mesh_drain(&node, true, json)
            } else if let Some(node) = undrain {
                run_mesh_drain(&node, false, json)
            } else {
                run_status(json)
            }
        }
        CloudCommand::Jobs { running, json, command } => match command {
            None => run_jobs(running, json),
            Some(JobsCommand::Logs { job_id }) => run_logs(&job_id, json),
            Some(JobsCommand::Cancel { job_id, reason }) => run_cancel(&job_id, reason, json),
        },
        CloudCommand::Findings { command } => run_findings(command),
    }
}

fn is_loopback_url(endpoint: &str) -> bool {
    let rest = endpoint
        .strip_prefix("http://")
        .or_else(|| endpoint.strip_prefix("https://"))
        .unwrap_or(endpoint);
    let host = rest.split('/').next().unwrap_or("");
    let host_only = host.split(':').next().unwrap_or("").to_ascii_lowercase();
    matches!(host_only.as_str(), "localhost" | "127.0.0.1" | "::1" | "[::1]")
}

fn cloudflared_bin() -> String {
    std::env::var("SPOCK_CLOUDFLARED_BIN")
        .ok()
        .filter(|s| !s.trim().is_empty())
        .unwrap_or_else(|| "cloudflared".to_owned())
}

fn has_cloudflared() -> bool {
    let bin = cloudflared_bin();
    if bin.contains('/') {
        return Path::new(&bin).is_file();
    }
    std::env::var_os("PATH")
        .is_some_and(|p| std::env::split_paths(&p).any(|d| d.join(&bin).is_file()))
}

fn fetch_cloudflared_access_token(origin: &str) -> Result<String, String> {
    let bin = cloudflared_bin();
    let out = Command::new(&bin)
        .args(["access", "token", &format!("-app={origin}")])
        .output()
        .map_err(|e| format!("failed to run `{bin} access token`: {e}"))?;
    if !out.status.success() {
        let stderr = String::from_utf8_lossy(&out.stderr).trim().to_owned();
        return Err(format!("cloudflared access token failed: {stderr}"));
    }
    let tok = String::from_utf8_lossy(&out.stdout).trim().to_owned();
    if tok.is_empty() {
        return Err("cloudflared returned an empty Access token".into());
    }
    Ok(tok)
}

fn run_cloudflared_login(origin: &str) -> Result<(), String> {
    let bin = cloudflared_bin();
    let status = Command::new(&bin)
        .args(["access", "login", origin])
        .stdout(std::process::Stdio::null())
        .status()
        .map_err(|e| format!("failed to run `{bin} access login`: {e}"))?;
    if !status.success() {
        return Err(format!("cloudflared access login exited with {status}"));
    }
    Ok(())
}

fn normalize_endpoint(raw: &str) -> Result<String, String> {
    let trimmed = raw.trim().trim_end_matches('/');
    if !trimmed.starts_with("http://") && !trimmed.starts_with("https://") {
        return Err(format!("invalid cloud URL `{raw}`: expected http:// or https:// scheme"));
    }
    if trimmed.len() <= "https://".len() {
        return Err(format!("invalid cloud URL `{raw}`: missing host"));
    }
    Ok(trimmed.to_owned())
}

#[allow(clippy::too_many_arguments)]
fn run_connect(
    url: String,
    token: Option<String>,
    force_access: bool,
    default: bool,
    advertise: Option<String>,
    node_id: Option<String>,
    slots: Option<u32>,
    tags: Vec<String>,
    as_json: bool,
) -> ExitCode {
    let endpoint = match normalize_endpoint(&url) {
        Ok(u) => u,
        Err(e) => {
            emit_error(as_json, &e);
            return ExitCode::from(2);
        }
    };
    let explicit_token = token
        .or_else(|| std::env::var("SPOCK_CLOUD_TOKEN").ok().filter(|v| !v.trim().is_empty()))
        .or_else(|| std::env::var("SPOCK_MESH_TOKEN").ok().filter(|v| !v.trim().is_empty()));
    let has_service_token =
        std::env::var("CF_ACCESS_CLIENT_ID").ok().is_some_and(|v| !v.trim().is_empty())
            && std::env::var("CF_ACCESS_CLIENT_SECRET").ok().is_some_and(|v| !v.trim().is_empty());

    let use_access = force_access
        || (explicit_token.is_none()
            && !has_service_token
            && !is_loopback_url(&endpoint)
            && !endpoint.starts_with("http://")
            && has_cloudflared());

    let use_service_token = has_service_token
        && explicit_token.is_none()
        && endpoint.starts_with("https://")
        && !is_loopback_url(&endpoint);

    if use_access && fetch_cloudflared_access_token(&endpoint).is_err() {
        if !as_json {
            eprintln!("Opening Cloudflare Access sign-in for {endpoint}...");
        }
        if let Err(e) = run_cloudflared_login(&endpoint) {
            emit_error(as_json, &e);
            return ExitCode::from(1);
        }
    }

    let auth_mode = if use_access || use_service_token {
        AuthMode::Access
    } else if explicit_token.is_some() {
        AuthMode::Bearer
    } else {
        AuthMode::None
    };

    let mut cfg = CloudConfig {
        endpoint,
        auth_mode,
        token: explicit_token,
        user: None,
        default,
        ..Default::default()
    };
    let mut client = CloudClient::new(&cfg);

    let health = if use_access {
        match client.exchange_access_login() {
            Ok((minted_token, user, health)) => {
                if let Some(tok) = minted_token {
                    cfg.token = Some(tok);
                }
                cfg.user = user;
                health
            }
            Err(_) => match client.health() {
                Ok(h) => h,
                Err(e) => {
                    emit_error(as_json, &format!("failed to connect to {}: {e}", cfg.endpoint));
                    return ExitCode::from(1);
                }
            },
        }
    } else {
        match client.health() {
            Ok(h) => h,
            Err(e) => {
                emit_error(as_json, &format!("failed to connect to {}: {e}", cfg.endpoint));
                return ExitCode::from(1);
            }
        }
    };

    if !health.ok {
        emit_error(as_json, &format!("endpoint {} reported ok=false", cfg.endpoint));
        return ExitCode::from(1);
    }

    // If connecting to a non-loopback P2P `spockd` mesh peer, automatically join local `spockd` into its cluster!
    if health.service == "spockd-mesh" && !is_loopback_url(&cfg.endpoint) && !force_access {
        return run_mesh_join(
            cfg.endpoint,
            cfg.token,
            advertise,
            node_id,
            slots,
            tags,
            default,
            as_json,
        );
    }

    if health.auth_required && !health.authenticated {
        emit_error(
            as_json,
            "endpoint requires authentication; run with Cloudflare Access (`cloudflared`) or pass `--token <TOKEN>`",
        );
        return ExitCode::from(1);
    }

    let path = match save_config(&cfg) {
        Ok(p) => p,
        Err(e) => {
            emit_error(as_json, &format!("failed to save cloud config: {e}"));
            return ExitCode::from(1);
        }
    };

    if as_json {
        println!(
            "{}",
            serde_json::to_string_pretty(&serde_json::json!({
                "connected": true,
                "endpoint": cfg.endpoint,
                "default": cfg.default,
                "config_path": path.display().to_string(),
                "health": health,
            }))
            .expect("serialize connect json")
        );
    } else {
        let term = crate::ui::Term::stdout();
        term.check_line(&format!(
            "Connected to {} {}",
            term.bold(&cfg.endpoint),
            term.cyan(&format!("v{}", health.version)),
        ));
        if let Some(user) = &cfg.user {
            term.kv("user", user);
        }
        if !health.runtimes.is_empty() {
            term.kv("runtimes", &health.runtimes.join(", "));
        }
        if let Some(pool) = &health.container_pool {
            let cap =
                pool.max_instances.map_or_else(|| "unlimited".to_owned(), |n| format!("up to {n}"));
            term.kv(
                "pool",
                &format!(
                    "{cap} containers ({}, {})",
                    pool.default_instance_type, pool.scheduling_policy
                ),
            );
        }
        term.kv("default", if cfg.default { "enabled (auto-cloud)" } else { "off (use --cloud)" });
        term.kv("config", &format!("{} (0600)", path.display()));
    }
    ExitCode::SUCCESS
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

fn validate_path_id(label: &str, raw: &str) -> Result<String, String> {
    if raw.is_empty()
        || raw == "."
        || raw == ".."
        || raw.contains("..")
        || raw.contains('/')
        || raw.contains('\\')
        || raw.contains('?')
        || raw.contains('#')
        || raw.chars().any(|c| c.is_control() || c.is_whitespace())
    {
        return Err(format!("invalid {label} `{raw}`"));
    }
    Ok(percent_encode(raw))
}

fn parse_url_origin(raw: &str) -> Result<(String, String, u16, &str), String> {
    let (scheme, rest) = if let Some(r) = raw.strip_prefix("https://") {
        ("https", r)
    } else if let Some(r) = raw.strip_prefix("http://") {
        ("http", r)
    } else {
        return Err(format!("unsupported URL scheme in `{raw}`"));
    };

    let authority_end = rest.find(['/', '?', '#']).unwrap_or(rest.len());
    let authority = &rest[..authority_end];
    let tail = &rest[authority_end..];
    if authority.is_empty() || authority.contains('@') {
        return Err(format!("invalid URL authority in `{raw}`"));
    }

    let (host, port_opt) = if let Some(after_open) = authority.strip_prefix('[') {
        let Some((ipv6, after_close)) = after_open.split_once(']') else {
            return Err(format!("invalid IPv6 host in `{raw}`"));
        };
        let port = if after_close.is_empty() {
            None
        } else if let Some(p) = after_close.strip_prefix(':') {
            Some(p)
        } else {
            return Err(format!("invalid port syntax in `{raw}`"));
        };
        (format!("[{}]", ipv6.to_ascii_lowercase()), port)
    } else if let Some((h, p)) = authority.rsplit_once(':') {
        (h.to_ascii_lowercase(), Some(p))
    } else {
        (authority.to_ascii_lowercase(), None)
    };

    if host.is_empty() {
        return Err(format!("missing host in `{raw}`"));
    }
    let default_port: u16 = if scheme == "https" { 443 } else { 80 };
    let port = match port_opt {
        Some(p) => {
            let parsed: u16 = p.parse().map_err(|_| format!("invalid port `{p}` in `{raw}`"))?;
            if parsed == 0 {
                return Err(format!("invalid port 0 in `{raw}`"));
            }
            parsed
        }
        None => default_port,
    };

    Ok((scheme.to_owned(), host, port, tail))
}

fn is_loopback_host(host: &str) -> bool {
    matches!(host, "localhost" | "127.0.0.1" | "::1" | "[::1]")
}

fn validate_verification_url(verification_url: &str, endpoint: &str) -> Result<(), String> {
    if verification_url.is_empty() || verification_url.starts_with('-') {
        return Err("invalid verification_url returned by server".into());
    }
    for ch in verification_url.chars() {
        if ch.is_whitespace()
            || ch.is_control()
            || matches!(
                ch,
                '"' | '\''
                    | '`'
                    | '$'
                    | ';'
                    | '|'
                    | '&'
                    | '<'
                    | '>'
                    | '('
                    | ')'
                    | '{'
                    | '}'
                    | '\\'
                    | '^'
                    | '!'
                    | '*'
            )
        {
            return Err(format!("refusing verification_url containing unsafe character `{ch}`"));
        }
    }

    let (e_scheme, e_host, e_port, _) = parse_url_origin(endpoint)?;
    let (v_scheme, v_host, v_port, v_tail) = parse_url_origin(verification_url)?;

    if v_scheme != "https" && !is_loopback_host(&v_host) {
        return Err(format!(
            "refusing non-HTTPS verification_url `{verification_url}` for non-loopback host"
        ));
    }
    if (v_scheme, v_host, v_port) != (e_scheme, e_host, e_port) {
        return Err(format!(
            "verification_url `{verification_url}` origin does not match endpoint `{endpoint}`"
        ));
    }
    if !v_tail.is_empty() && !v_tail.starts_with('/') {
        return Err(format!("invalid verification_url path in `{verification_url}`"));
    }
    Ok(())
}

fn open_in_browser(url: &str) {
    #[cfg(target_os = "macos")]
    let _ = Command::new("open").args(["--", url]).spawn();
    #[cfg(target_os = "linux")]
    let _ = Command::new("xdg-open").args(["--", url]).spawn();
    #[cfg(target_os = "windows")]
    let _ = Command::new("rundll32").args(["url.dll,FileProtocolHandler", url]).spawn();
}

fn default_hostname() -> String {
    std::env::var("HOSTNAME")
        .ok()
        .filter(|s| !s.trim().is_empty())
        .or_else(|| {
            Command::new("hostname")
                .output()
                .ok()
                .and_then(|o| String::from_utf8(o.stdout).ok())
                .map(|s| s.trim().to_owned())
                .filter(|s| !s.is_empty())
        })
        .unwrap_or_else(|| "spock-node".to_owned())
}

fn run_login(
    url: String,
    name: Option<String>,
    no_browser: bool,
    make_default: bool,
    as_json: bool,
) -> ExitCode {
    let endpoint = match normalize_endpoint(&url) {
        Ok(e) => e,
        Err(e) => {
            emit_error(as_json, &e);
            return ExitCode::from(1);
        }
    };
    let device_name = name.unwrap_or_else(default_hostname);
    let agent = ureq::Agent::new_with_config(
        ureq::config::Config::builder()
            .http_status_as_error(false)
            .timeout_global(Some(Duration::from_secs(30)))
            .tls_config(
                ureq::tls::TlsConfig::builder()
                    .root_certs(ureq::tls::RootCerts::PlatformVerifier)
                    .build(),
            )
            .build(),
    );

    let start_url = format!("{endpoint}/api/cli/device/start");
    let start_res =
        match agent.post(&start_url).send_json(serde_json::json!({ "device_name": device_name })) {
            Ok(r) => r,
            Err(e) => {
                emit_error(as_json, &format!("failed to start device login at {start_url}: {e}"));
                return ExitCode::from(1);
            }
        };
    let status = start_res.status().as_u16();
    let body_str = start_res.into_body().read_to_string().unwrap_or_default();
    if status >= 400 {
        emit_error(as_json, &format!("device login start failed (HTTP {status}): {body_str}"));
        return ExitCode::from(1);
    }
    let start: serde_json::Value = match serde_json::from_str(&body_str) {
        Ok(v) => v,
        Err(e) => {
            emit_error(as_json, &format!("invalid response from {start_url}: {e}"));
            return ExitCode::from(1);
        }
    };
    let device_code = start.get("device_code").and_then(|v| v.as_str()).unwrap_or("").to_owned();
    let user_code = start.get("user_code").and_then(|v| v.as_str()).unwrap_or("").to_owned();
    let verification_url =
        start.get("verification_url").and_then(|v| v.as_str()).unwrap_or("").to_owned();
    let interval = start.get("interval").and_then(|v| v.as_u64()).unwrap_or(2).max(1);
    if device_code.is_empty() || user_code.is_empty() || verification_url.is_empty() {
        emit_error(as_json, &format!("incomplete device login payload: {body_str}"));
        return ExitCode::from(1);
    }
    if let Err(e) = validate_verification_url(&verification_url, &endpoint) {
        emit_error(as_json, &e);
        return ExitCode::from(1);
    }

    if !as_json {
        let term = crate::ui::Term::stdout();
        term.kv("code", &term.bold(&user_code));
        term.kv("approve", &term.cyan(&verification_url));
        if !no_browser {
            open_in_browser(&verification_url);
            eprintln!("Opened browser. Waiting for approval…");
        } else {
            eprintln!("Open the URL above to approve this CLI. Waiting…");
        }
    }

    let poll_url = format!("{endpoint}/api/cli/device/poll");
    let deadline = std::time::Instant::now() + Duration::from_secs(600);
    let mut consecutive_errors: u32 = 0;
    loop {
        if std::time::Instant::now() >= deadline {
            emit_error(as_json, "device login timed out waiting for browser approval");
            return ExitCode::from(1);
        }
        std::thread::sleep(Duration::from_secs(interval));
        let resp = match agent
            .post(&poll_url)
            .send_json(serde_json::json!({ "device_code": device_code }))
        {
            Ok(r) => r,
            Err(e) => {
                consecutive_errors += 1;
                if consecutive_errors >= 5 {
                    emit_error(as_json, &format!("device login poll failed: {e}"));
                    return ExitCode::from(1);
                }
                continue;
            }
        };
        let code = resp.status().as_u16();
        let text = resp.into_body().read_to_string().unwrap_or_default();
        let parsed: serde_json::Value = serde_json::from_str(&text).unwrap_or_default();
        let state = parsed.get("status").and_then(|v| v.as_str()).unwrap_or("");
        if code == 202 || (code == 200 && state == "pending") {
            consecutive_errors = 0;
            continue;
        }
        if state == "denied" || code == 403 {
            emit_error(as_json, "CLI login was denied in browser");
            return ExitCode::from(1);
        }
        if state == "expired" || code == 410 {
            emit_error(as_json, "device login code expired; run `spock cloud login` again");
            return ExitCode::from(1);
        }
        if (400..500).contains(&code) && code != 429 {
            emit_error(
                as_json,
                &format!(
                    "device login poll failed (HTTP {code}): {}",
                    extract_error_message(&text)
                ),
            );
            return ExitCode::from(1);
        }
        if code == 429 || code >= 500 {
            consecutive_errors += 1;
            if consecutive_errors >= 5 {
                emit_error(
                    as_json,
                    &format!(
                        "device login poll failed persistently (HTTP {code}): {}",
                        extract_error_message(&text)
                    ),
                );
                return ExitCode::from(1);
            }
            continue;
        }
        if state == "approved" {
            let token = parsed.get("token").and_then(|v| v.as_str()).unwrap_or("").to_owned();
            let user = parsed.get("user").and_then(|v| v.as_str()).map(str::to_owned);
            if token.is_empty() {
                emit_error(as_json, "approved response did not include a token");
                return ExitCode::from(1);
            }
            let prev = load_config().ok().flatten().unwrap_or_default();
            let cfg = CloudConfig {
                endpoint: endpoint.clone(),
                auth_mode: AuthMode::Bearer,
                token: Some(token),
                user: user.clone(),
                default: make_default || prev.default,
                node_joined: prev.node_joined,
                node_name: prev.node_name,
                node_slots: prev.node_slots,
                node_docker: prev.node_docker,
                node_tags: prev.node_tags,
            };
            let path = match save_config(&cfg) {
                Ok(p) => p,
                Err(e) => {
                    emit_error(as_json, &e);
                    return ExitCode::from(1);
                }
            };
            if as_json {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&serde_json::json!({
                        "authenticated": true,
                        "endpoint": endpoint,
                        "user": user,
                        "config_path": path.display().to_string(),
                    }))
                    .expect("serialize login json")
                );
            } else {
                let term = crate::ui::Term::stdout();
                term.check_line(&format!(
                    "Signed in to {} as {}",
                    term.bold(&endpoint),
                    term.cyan(user.as_deref().unwrap_or("spock"))
                ));
                term.kv("config", &format!("{} (0600)", path.display()));
                term.kv("next", "spock cloud join");
            }
            return ExitCode::SUCCESS;
        }
        emit_error(
            as_json,
            &format!("unexpected device login poll response (HTTP {code}): {text}"),
        );
        return ExitCode::from(1);
    }
}

pub(crate) fn load_saved_node_options() -> Option<crate::cloud_node::JoinNodeOptions> {
    let cfg = load_config().ok().flatten()?;
    if !cfg.node_joined {
        return None;
    }
    let token = cfg.token.filter(|t| !t.trim().is_empty())?;
    let host = cfg.node_name.filter(|s| !s.trim().is_empty()).unwrap_or_else(default_hostname);
    let node_id: String = host
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '-' || c == '_' {
                c.to_ascii_lowercase()
            } else {
                '-'
            }
        })
        .collect();
    let default_slots = std::thread::available_parallelism().map(|n| n.get() as u32).unwrap_or(4);
    Some(crate::cloud_node::JoinNodeOptions {
        endpoint: cfg.endpoint,
        token,
        node_id,
        name: host,
        slots: cfg.node_slots.unwrap_or(default_slots).max(1),
        docker_sandbox: cfg.node_docker,
        tags: cfg.node_tags,
    })
}

fn restart_background_daemon() -> Result<(u32, PathBuf), String> {
    use spock_cli::daemon::{client::Client, default_socket_path, protocol::PingInfo};
    let socket = default_socket_path();
    if let Ok(mut existing) = Client::connect(Some(&socket)) {
        let _: Result<serde_json::Value, _> = existing.call("shutdown", &serde_json::json!({}));
        let deadline = std::time::Instant::now() + Duration::from_secs(3);
        while std::time::Instant::now() < deadline && Client::connect(Some(&socket)).is_ok() {
            std::thread::sleep(Duration::from_millis(40));
        }
    }
    let mut client = Client::connect_or_start(Some(&socket))?;
    let ping: PingInfo = client.call("ping", &serde_json::json!({}))?;
    Ok((ping.pid, socket))
}

fn run_join(
    url: Option<String>,
    token: Option<String>,
    name: Option<String>,
    slots: Option<u32>,
    docker: bool,
    tags: Vec<String>,
    foreground: bool,
) -> ExitCode {
    let saved = load_config().ok().flatten();
    let endpoint = match url {
        Some(u) => match normalize_endpoint(&u) {
            Ok(e) => e,
            Err(e) => {
                emit_error(false, &e);
                return ExitCode::from(1);
            }
        },
        None => saved
            .as_ref()
            .map(|c| c.endpoint.clone())
            .unwrap_or_else(|| "https://cloud.spocklang.dev".to_owned()),
    };
    let bearer = token
        .or_else(|| std::env::var("SPOCK_CLOUD_TOKEN").ok().filter(|s| !s.trim().is_empty()))
        .or_else(|| saved.as_ref().and_then(|c| c.token.clone()));
    let Some(bearer) = bearer else {
        emit_error(
            false,
            "not signed in — run `spock cloud login` first or pass `--token <spock_...>`",
        );
        return ExitCode::from(1);
    };
    let host = name
        .or_else(|| saved.as_ref().and_then(|c| c.node_name.clone()))
        .unwrap_or_else(default_hostname);
    let node_id: String = host
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '-' || c == '_' {
                c.to_ascii_lowercase()
            } else {
                '-'
            }
        })
        .collect();
    let default_slots = std::thread::available_parallelism().map(|n| n.get() as u32).unwrap_or(4);
    let effective_slots =
        slots.or_else(|| saved.as_ref().and_then(|c| c.node_slots)).unwrap_or(default_slots).max(1);

    if foreground {
        let opts = crate::cloud_node::JoinNodeOptions {
            endpoint,
            token: bearer,
            node_id,
            name: host,
            slots: effective_slots,
            docker_sandbox: docker,
            tags,
        };
        return match crate::cloud_node::run_node_connector(opts) {
            Ok(()) => ExitCode::SUCCESS,
            Err(e) => {
                emit_error(false, &e);
                ExitCode::from(1)
            }
        };
    }

    // Default: persist node join config and run inside background `spock daemon`.
    let next_cfg = CloudConfig {
        endpoint: endpoint.clone(),
        auth_mode: AuthMode::Bearer,
        token: Some(bearer),
        user: saved.as_ref().and_then(|c| c.user.clone()),
        default: saved.as_ref().is_some_and(|c| c.default),
        node_joined: true,
        node_name: Some(host.clone()),
        node_slots: Some(effective_slots),
        node_docker: docker,
        node_tags: tags,
    };
    if let Err(e) = save_config(&next_cfg) {
        emit_error(false, &e);
        return ExitCode::from(1);
    }

    match restart_background_daemon() {
        Ok((pid, socket)) => {
            let term = crate::ui::Term::stdout();
            term.check_line(&format!(
                "Joined {} as {} via {} {}",
                term.bold(&endpoint),
                term.cyan(&host),
                term.bold("spock daemon"),
                term.dim(&format!("(pid {pid})")),
            ));
            term.kv(
                "compute",
                &format!(
                    "{effective_slots} slots ({})",
                    if docker {
                        "docker hardened sandbox"
                    } else {
                        "local sandbox (run_cmd disabled)"
                    }
                ),
            );
            term.kv("socket", &socket.display().to_string());
            term.kv("manage", "spock daemon status  |  spock cloud leave");
            ExitCode::SUCCESS
        }
        Err(e) => {
            emit_error(false, &format!("failed to start spock daemon: {e}"));
            ExitCode::from(1)
        }
    }
}

fn run_leave() -> ExitCode {
    let saved = match load_config() {
        Ok(Some(c)) => c,
        Ok(None) => {
            println!("spock cloud: not joined");
            return ExitCode::SUCCESS;
        }
        Err(e) => {
            emit_error(false, &e);
            return ExitCode::from(1);
        }
    };
    let next_cfg = CloudConfig { node_joined: false, ..saved };
    if let Err(e) = save_config(&next_cfg) {
        emit_error(false, &e);
        return ExitCode::from(1);
    }
    let _ = restart_background_daemon();
    let term = crate::ui::Term::stdout();
    term.check_line("Disconnected compute node from Spock Cloud (spock daemon reloaded)");
    ExitCode::SUCCESS
}

fn parse_nodes_response(val: &serde_json::Value) -> Vec<spock_cli::daemon::mesh::PeerRecord> {
    let Some(arr) = val["nodes"].as_array() else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for item in arr {
        if let Ok(peer) =
            serde_json::from_value::<spock_cli::daemon::mesh::PeerRecord>(item.clone())
        {
            out.push(peer);
            continue;
        }
        // Fallback: Spock Cloud `/api/nodes` returns NodeHub `ConnectedNodeInfo` objects.
        let Some(node_id) = item["nodeId"].as_str().or_else(|| item["node_id"].as_str()) else {
            continue;
        };
        let name = item["name"].as_str().unwrap_or(node_id);
        let sandbox = item["sandbox"].as_str().unwrap_or("local");
        let slots = item["slots"].as_u64().unwrap_or(1).min(u32::MAX as u64) as u32;
        let busy = item["busyCount"]
            .as_u64()
            .or_else(|| item["busy_count"].as_u64())
            .unwrap_or(0)
            .min(u32::MAX as u64) as u32;
        let last_seen =
            item["lastSeenAt"].as_u64().or_else(|| item["last_seen_at"].as_u64()).unwrap_or(0);
        let tags: Vec<String> = item["tags"]
            .as_array()
            .map(|a| a.iter().filter_map(|v| v.as_str().map(str::to_owned)).collect())
            .unwrap_or_default();
        out.push(spock_cli::daemon::mesh::PeerRecord {
            node_id: node_id.to_owned(),
            url: format!("ws://{name} ({sandbox})"),
            incarnation: 1,
            status: spock_cli::daemon::mesh::PeerStatus::Alive,
            drained: false,
            capabilities: spock_cli::daemon::mesh::NodeCapabilities {
                os: item["os"].as_str().unwrap_or("unknown").to_owned(),
                arch: item["arch"].as_str().unwrap_or("unknown").to_owned(),
                cores: slots as usize,
                spock_version: item["version"].as_str().unwrap_or("").to_owned(),
                spock_dst_wasm_version: None,
                protocol_version: 1,
                gpu: false,
                has_z3: false,
                has_docker: sandbox == "docker",
                tags,
            },
            telemetry: spock_cli::daemon::mesh::NodeTelemetry {
                slots,
                active_jobs: busy,
                updated_at_ms: last_seen,
            },
            last_seen_ms: last_seen,
        });
    }
    out
}

fn run_status(as_json: bool) -> ExitCode {
    let path = match config_path() {
        Ok(p) => p,
        Err(e) => {
            emit_error(as_json, &e);
            return ExitCode::from(1);
        }
    };
    let cfg = match load_cluster_or_mesh_config() {
        Ok(Some(c)) => c,
        Ok(None) => {
            if as_json {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&serde_json::json!({
                        "connected": false,
                        "config_path": path.display().to_string(),
                    }))
                    .expect("serialize status json")
                );
            } else {
                let term = crate::ui::Term::stdout();
                println!("{}", term.off_badge("spock cloud: not connected"));
                term.kv("connect", "spock cloud connect <URL> [--token <TOKEN>] [--default]");
            }
            return ExitCode::SUCCESS;
        }
        Err(e) => {
            emit_error(as_json, &e);
            return ExitCode::from(1);
        }
    };

    let mut client = CloudClient::new(&cfg);
    match client.health() {
        Ok(health) => {
            let mut peers = client
                .get_json("/v1/nodes")
                .ok()
                .map(|v| parse_nodes_response(&v))
                .unwrap_or_default();
            if peers.is_empty()
                && let Ok(v) = client.get_json("/api/nodes")
            {
                peers = parse_nodes_response(&v);
            }

            if as_json {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&serde_json::json!({
                        "connected": true,
                        "healthy": health.ok,
                        "endpoint": cfg.endpoint,
                        "default": cfg.default,
                        "has_token": cfg.token.is_some(),
                        "config_path": path.display().to_string(),
                        "health": health,
                        "nodes": peers,
                    }))
                    .expect("serialize status json")
                );
            } else {
                let term = crate::ui::Term::stdout();
                let title =
                    if health.service == "spockd-mesh" { "spock mesh" } else { "spock cloud" };
                let badge = if health.ok {
                    term.ok_badge(&term.bold(title))
                } else {
                    term.err_badge(&term.bold(title))
                };
                println!(
                    "{badge}  {}  {}",
                    term.cyan(&format!("v{}", health.version)),
                    term.dim(&cfg.endpoint),
                );
                if !health.runtimes.is_empty() {
                    term.kv("runtimes", &health.runtimes.join(", "));
                }
                if let Some(pool) = &health.container_pool {
                    let cap = pool
                        .max_instances
                        .map_or_else(|| "unlimited".to_owned(), |n| n.to_string());
                    term.kv(
                        "pool",
                        &format!(
                            "max={cap} · {} · {}",
                            pool.default_instance_type, pool.scheduling_policy
                        ),
                    );
                }
                let def_label =
                    if cfg.default { term.green("enabled") } else { term.dim("off (--cloud)") };
                term.kv("default", &def_label);
                if !peers.is_empty() {
                    println!();
                    print_peer_table(&peers);
                }
            }
            if health.ok { ExitCode::SUCCESS } else { ExitCode::from(1) }
        }
        Err(e) => {
            if as_json {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&serde_json::json!({
                        "connected": true,
                        "healthy": false,
                        "endpoint": cfg.endpoint,
                        "default": cfg.default,
                        "error": e,
                    }))
                    .expect("serialize status json")
                );
            } else {
                let term = crate::ui::Term::stdout();
                println!(
                    "{}  {}",
                    term.err_badge(&term.bold("spock cloud: unreachable")),
                    term.dim(&cfg.endpoint)
                );
                term.kv("error", &term.red(&e));
            }
            ExitCode::from(1)
        }
    }
}

fn run_disconnect(as_json: bool) -> ExitCode {
    let path = match config_path() {
        Ok(p) => p,
        Err(e) => {
            emit_error(as_json, &e);
            return ExitCode::from(1);
        }
    };
    let was_node_joined = load_config().ok().flatten().is_some_and(|c| c.node_joined);
    let existed = path.exists();
    if existed && let Err(e) = fs::remove_file(&path) {
        emit_error(as_json, &format!("failed to remove {}: {e}", path.display()));
        return ExitCode::from(1);
    }
    if was_node_joined {
        // Reload/stop the background daemon so the in-memory compute-node WS connector
        // disconnects immediately instead of continuing with revoked/removed credentials.
        let _ = restart_background_daemon();
    }
    if as_json {
        println!(
            "{}",
            serde_json::to_string_pretty(&serde_json::json!({
                "disconnected": true,
                "was_connected": existed,
                "node_reloaded": was_node_joined,
                "config_path": path.display().to_string(),
            }))
            .expect("serialize disconnect json")
        );
    } else {
        let term = crate::ui::Term::stdout();
        if existed {
            term.check_line(&format!(
                "Disconnected from spock cloud {}",
                term.dim(&format!("({})", path.display()))
            ));
        } else {
            println!("{}", term.off_badge("spock cloud: already disconnected"));
        }
    }
    ExitCode::SUCCESS
}

fn run_jobs(running_only: bool, as_json: bool) -> ExitCode {
    let cfg = match load_cluster_or_mesh_config() {
        Ok(Some(c)) => c,
        Ok(None) => {
            emit_error(as_json, "not connected to spock cloud");
            return ExitCode::from(1);
        }
        Err(e) => {
            emit_error(as_json, &e);
            return ExitCode::from(1);
        }
    };
    let mut client = CloudClient::new(&cfg);
    let path = if running_only { "/v1/jobs?status=running" } else { "/v1/jobs" };
    match client.get_json(path) {
        Ok(val) => {
            if as_json {
                println!("{}", serde_json::to_string_pretty(&val).unwrap());
            } else if let Some(jobs) = val["jobs"].as_array() {
                let term = crate::ui::Term::stdout();
                if jobs.is_empty() {
                    println!("{}", term.dim("No jobs found."));
                } else {
                    let rows: Vec<Vec<String>> = jobs
                        .iter()
                        .map(|j| {
                            let status_raw = j["status"].as_str().unwrap_or("?");
                            let status = match status_raw {
                                "passed" => term.ok_badge("passed"),
                                "running" => term.cyan("● running"),
                                "failed" | "error" => term.err_badge(status_raw),
                                "cancelled" => term.warn_badge("cancelled"),
                                other => term.dim(other),
                            };
                            let kind = term.bold(j["kind"].as_str().unwrap_or("?"));
                            let spec = j["spec"].as_str().unwrap_or("?").to_owned();
                            let shards = format!(
                                "{}/{}",
                                j["shardsCompleted"].as_u64().unwrap_or(0),
                                j["shardsRequested"].as_u64().unwrap_or(0)
                            );
                            let id = term.dim(j["id"].as_str().unwrap_or(""));
                            vec![status, kind, spec, shards, id]
                        })
                        .collect();
                    term.table(&["STATUS", "KIND", "SPEC", "SHARDS", "ID"], &rows);
                }
            }
            ExitCode::SUCCESS
        }
        Err(e) => {
            emit_error(as_json, &e);
            ExitCode::from(1)
        }
    }
}

fn run_logs(job_id: &str, as_json: bool) -> ExitCode {
    let encoded_id = match validate_path_id("job_id", job_id) {
        Ok(id) => id,
        Err(e) => {
            emit_error(as_json, &e);
            return ExitCode::from(2);
        }
    };
    let cfg = match load_cluster_or_mesh_config() {
        Ok(Some(c)) => c,
        Ok(None) => {
            emit_error(as_json, "not connected to spock cloud");
            return ExitCode::from(1);
        }
        Err(e) => {
            emit_error(as_json, &e);
            return ExitCode::from(1);
        }
    };
    let mut client = CloudClient::new(&cfg);
    match client.get_json(&format!("/v1/jobs/{encoded_id}/logs")) {
        Ok(val) => {
            if as_json {
                println!("{}", serde_json::to_string_pretty(&val).unwrap());
            } else if let Some(logs) = val["logs"].as_array() {
                let term = crate::ui::Term::stdout();
                for entry in logs {
                    let lvl = entry["level"].as_str().unwrap_or("info");
                    let lvl_colored = match lvl {
                        "error" => term.red("ERROR"),
                        "warn" => term.yellow("WARN "),
                        _ => term.cyan("INFO "),
                    };
                    let runner = term.dim(entry["runnerId"].as_str().unwrap_or("runner"));
                    let msg = entry["message"].as_str().unwrap_or("");
                    println!("[{lvl_colored}] [{runner}] {msg}");
                }
            }
            ExitCode::SUCCESS
        }
        Err(e) => {
            emit_error(as_json, &e);
            ExitCode::from(1)
        }
    }
}

fn run_cancel(job_id: &str, reason: Option<String>, as_json: bool) -> ExitCode {
    let encoded_id = match validate_path_id("job_id", job_id) {
        Ok(id) => id,
        Err(e) => {
            emit_error(as_json, &e);
            return ExitCode::from(2);
        }
    };
    let cfg = match load_cluster_or_mesh_config() {
        Ok(Some(c)) => c,
        Ok(None) => {
            emit_error(as_json, "not connected to spock cloud");
            return ExitCode::from(1);
        }
        Err(e) => {
            emit_error(as_json, &e);
            return ExitCode::from(1);
        }
    };
    let mut client = CloudClient::new(&cfg);
    let payload = match reason {
        Some(r) => serde_json::json!({ "reason": r }),
        None => serde_json::json!({}),
    };
    match client.post_json(&format!("/v1/jobs/{encoded_id}/cancel"), &payload) {
        Ok(val) => {
            if as_json {
                println!("{val}");
            } else {
                let term = crate::ui::Term::stdout();
                let status = val["job"]["status"].as_str().unwrap_or("unknown");
                let cancelled = val["cancelled"].as_bool().unwrap_or(false);
                if cancelled {
                    term.check_line(&format!("Cancelled job {} ({status})", term.bold(job_id)));
                } else {
                    println!(
                        "{}",
                        term.warn_badge(&format!("Job {job_id} is not running ({status})"))
                    );
                }
            }
            ExitCode::SUCCESS
        }
        Err(e) => {
            emit_error(as_json, &e);
            ExitCode::from(1)
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn run_mesh_join(
    peer_url: String,
    token: Option<String>,
    advertise: Option<String>,
    node_id: Option<String>,
    slots: Option<u32>,
    tags: Vec<String>,
    default: bool,
    as_json: bool,
) -> ExitCode {
    use spock_cli::daemon::{
        client::Client,
        default_socket_path,
        mesh::{self, DEFAULT_MESH_PORT, MeshConfig},
    };

    let existing_mesh = mesh::load_mesh_config();
    let resolved_token = token
        .or_else(|| std::env::var("SPOCK_MESH_TOKEN").ok().filter(|s| !s.trim().is_empty()))
        .or_else(|| load_config().ok().flatten().and_then(|c| c.token))
        .or_else(|| existing_mesh.as_ref().map(|m| m.token.clone()));
    let Some(cluster_token) = resolved_token else {
        emit_error(
            as_json,
            "cluster token required (pass --token <TOKEN> or set $SPOCK_MESH_TOKEN)",
        );
        return ExitCode::from(2);
    };

    // Verify authentication against the target peer BEFORE mutating local mesh.json/peers.json.
    let remote_probe_cfg = CloudConfig {
        endpoint: peer_url.clone(),
        auth_mode: AuthMode::Bearer,
        token: Some(cluster_token.clone()),
        ..Default::default()
    };
    let mut remote_client = CloudClient::new(&remote_probe_cfg);
    if let Err(e) = remote_client.get_json("/v1/nodes") {
        emit_error(
            as_json,
            &format!("peer authentication failed for {peer_url} (GET /v1/nodes): {e}"),
        );
        return ExitCode::from(1);
    }

    let listen = existing_mesh.as_ref().and_then(|m| m.listen.clone());
    let port = listen
        .as_deref()
        .and_then(|a| a.rsplit_once(':'))
        .and_then(|(_, p)| p.parse::<u16>().ok())
        .unwrap_or(DEFAULT_MESH_PORT);
    let local_base = format!("http://127.0.0.1:{port}");

    let updated_mesh = MeshConfig {
        token: cluster_token.clone(),
        listen,
        advertise: advertise.or_else(|| existing_mesh.as_ref().and_then(|m| m.advertise.clone())),
        node_id: node_id
            .map(|id| mesh::sanitize_node_id(&id))
            .or_else(|| existing_mesh.as_ref().and_then(|m| m.node_id.clone())),
        slots: slots.or_else(|| existing_mesh.as_ref().and_then(|m| m.slots)),
        tags: if !tags.is_empty() {
            tags
        } else {
            existing_mesh.as_ref().map(|m| m.tags.clone()).unwrap_or_default()
        },
    };
    if let Err(e) = mesh::save_mesh_config(&updated_mesh) {
        emit_error(as_json, &format!("failed to save mesh.json: {e}"));
        return ExitCode::from(1);
    }
    if let Err(e) = mesh::save_seed_peer_url(&peer_url) {
        emit_error(as_json, &format!("failed to save seed peer: {e}"));
        return ExitCode::from(1);
    }

    let probe_cfg = CloudConfig {
        endpoint: local_base.clone(),
        auth_mode: AuthMode::Bearer,
        token: Some(cluster_token),
        user: updated_mesh.node_id.clone(),
        default,
        ..Default::default()
    };
    let mut local_client = CloudClient::new(&probe_cfg);

    let emit_joined = |val: &serde_json::Value| {
        let _ = save_config(&probe_cfg);
        if as_json {
            println!("{}", serde_json::to_string_pretty(val).unwrap());
        } else {
            let term = crate::ui::Term::stdout();
            term.check_line(&format!(
                "Connected to P2P mesh via {} {}",
                term.bold(&peer_url),
                term.dim(&format!("(local spock daemon at {local_base})")),
            ));
            if let Some(arr) = val["peers"].as_array() {
                let peers: Vec<mesh::PeerRecord> =
                    arr.iter().filter_map(|v| serde_json::from_value(v.clone()).ok()).collect();
                if !peers.is_empty() {
                    println!();
                    print_peer_table(&peers);
                }
            }
        }
    };

    if local_client.get_json("/health").is_ok()
        && let Ok(val) =
            local_client.post_json("/v1/mesh/join", &serde_json::json!({ "url": peer_url }))
    {
        emit_joined(&val);
        return ExitCode::SUCCESS;
    }

    let sock = default_socket_path();
    if let Ok(mut dclient) = Client::connect(Some(&sock)) {
        let _: Result<serde_json::Value, _> = dclient.call("shutdown", &serde_json::json!({}));
        std::thread::sleep(Duration::from_millis(350));
    }
    if let Err(e) = Client::connect_or_start(Some(&sock)) {
        emit_error(as_json, &format!("failed to start spock daemon: {e}"));
        return ExitCode::from(1);
    }

    let deadline = std::time::Instant::now() + Duration::from_secs(5);
    let mut last_err = String::new();
    while std::time::Instant::now() < deadline {
        if local_client.get_json("/health").is_ok() {
            match local_client.post_json("/v1/mesh/join", &serde_json::json!({ "url": peer_url })) {
                Ok(val) => {
                    emit_joined(&val);
                    return ExitCode::SUCCESS;
                }
                Err(e) => last_err = e,
            }
        }
        std::thread::sleep(Duration::from_millis(120));
    }

    emit_error(
        as_json,
        &format!("spock daemon started, but joining {peer_url} failed: {last_err}"),
    );
    ExitCode::from(1)
}

fn load_cluster_or_mesh_config() -> Result<Option<CloudConfig>, String> {
    if let Some(c) = load_config()? {
        return Ok(Some(c));
    }
    if std::env::var("SPOCK_CLOUD_CONFIG").ok().is_some_and(|v| !v.trim().is_empty()) {
        return Ok(None);
    }
    if let Some(mcfg) = spock_cli::daemon::mesh::load_mesh_config() {
        let port = mcfg
            .listen
            .as_deref()
            .and_then(|a| a.rsplit_once(':'))
            .and_then(|(_, p)| p.parse::<u16>().ok())
            .unwrap_or(spock_cli::daemon::mesh::DEFAULT_MESH_PORT);
        return Ok(Some(CloudConfig {
            endpoint: format!("http://127.0.0.1:{port}"),
            auth_mode: AuthMode::Bearer,
            token: Some(mcfg.token),
            user: mcfg.node_id,
            default: false,
            ..Default::default()
        }));
    }
    Ok(None)
}

fn run_mesh_drain(node_id: &str, drain: bool, json: bool) -> ExitCode {
    let encoded_id = match validate_path_id("node_id", node_id) {
        Ok(id) => id,
        Err(e) => {
            emit_error(json, &e);
            return ExitCode::from(2);
        }
    };
    let cfg = match load_cluster_or_mesh_config() {
        Ok(Some(c)) => c,
        Ok(None) => {
            emit_error(json, "not connected to a cluster");
            return ExitCode::from(1);
        }
        Err(e) => {
            emit_error(json, &e);
            return ExitCode::from(1);
        }
    };
    let mut client = CloudClient::new(&cfg);
    let action = if drain { "drain" } else { "undrain" };
    match client.post_json(&format!("/v1/nodes/{encoded_id}/{action}"), &serde_json::json!({})) {
        Ok(val) => {
            if json {
                println!("{}", serde_json::to_string_pretty(&val).unwrap());
            } else {
                let term = crate::ui::Term::stdout();
                term.check_line(&format!("Node {} {action}ed", term.bold(node_id)));
            }
            ExitCode::SUCCESS
        }
        Err(e) => {
            emit_error(json, &e);
            ExitCode::from(1)
        }
    }
}

fn print_peer_table(peers: &[spock_cli::daemon::mesh::PeerRecord]) {
    let term = crate::ui::Term::stdout();
    let rows: Vec<Vec<String>> = peers
        .iter()
        .map(|p| {
            let status = if p.drained {
                term.warn_badge("drained")
            } else {
                match p.status {
                    spock_cli::daemon::mesh::PeerStatus::Alive => term.ok_badge("alive"),
                    spock_cli::daemon::mesh::PeerStatus::Suspect => term.warn_badge("suspect"),
                    spock_cli::daemon::mesh::PeerStatus::Dead => term.off_badge("dead"),
                }
            };
            let ver = if p.capabilities.spock_version.is_empty() {
                term.dim("-")
            } else {
                term.cyan(&format!("v{}", p.capabilities.spock_version))
            };
            let os_arch = format!("{}/{}", p.capabilities.os, p.capabilities.arch);
            let slots = format!("{}/{}", p.free_slots(), p.telemetry.slots);
            let tags = term.dim(&p.capabilities.tags.join(","));
            vec![term.bold(&p.node_id), status, ver, os_arch, slots, tags, term.dim(&p.url)]
        })
        .collect();
    term.table(&["NODE", "STATUS", "SPOCK", "OS/ARCH", "SLOTS", "TAGS", "URL"], &rows);
}

fn run_findings(cmd: FindingsCommand) -> ExitCode {
    let as_json = match &cmd {
        FindingsCommand::List { json, .. }
        | FindingsCommand::Show { json, .. }
        | FindingsCommand::Verify { json, .. }
        | FindingsCommand::Triage { json, .. } => *json,
        FindingsCommand::Submit(args) => args.json,
    };
    let cfg = match load_cluster_or_mesh_config() {
        Ok(Some(c)) => c,
        Ok(None) => {
            emit_error(as_json, "not connected to spock cloud");
            return ExitCode::from(1);
        }
        Err(e) => {
            emit_error(as_json, &e);
            return ExitCode::from(1);
        }
    };
    let mut client = CloudClient::new(&cfg);

    match cmd {
        FindingsCommand::List { status, repo, json } => {
            let mut query = Vec::new();
            if let Some(s) = status {
                query.push(format!("status={}", percent_encode(&s)));
            }
            if let Some(r) = repo {
                query.push(format!("repo={}", percent_encode(&r)));
            }
            let path = if query.is_empty() {
                "/v1/findings".to_owned()
            } else {
                format!("/v1/findings?{}", query.join("&"))
            };
            match client.get_json(&path) {
                Ok(val) => {
                    if json {
                        println!("{}", serde_json::to_string_pretty(&val).unwrap());
                    } else if let Some(arr) = val["findings"].as_array() {
                        let term = crate::ui::Term::stdout();
                        if arr.is_empty() {
                            println!("{}", term.dim("No findings recorded."));
                        } else {
                            let rows: Vec<Vec<String>> = arr
                                .iter()
                                .map(|f| {
                                    let st = f["status"].as_str().unwrap_or("?");
                                    let status = match st {
                                        "verified" | "merged" => term.ok_badge(st),
                                        "rejected" => term.err_badge(st),
                                        "pending_verify" | "review" => term.warn_badge(st),
                                        "pr_opened" => term.cyan(st),
                                        _ => term.off_badge(st),
                                    };
                                    let sev = f["severity"].as_str().unwrap_or("?");
                                    let sev_styled = match sev {
                                        "critical" | "high" => term.red(sev),
                                        "medium" => term.yellow(sev),
                                        _ => term.dim(sev),
                                    };
                                    vec![
                                        term.dim(f["id"].as_str().unwrap_or("?")),
                                        status,
                                        sev_styled,
                                        term.bold(f["repo"].as_str().unwrap_or("?")),
                                        f["title"].as_str().unwrap_or("").to_owned(),
                                    ]
                                })
                                .collect();
                            term.table(&["ID", "STATUS", "SEVERITY", "REPO", "TITLE"], &rows);
                        }
                    }
                    ExitCode::SUCCESS
                }
                Err(e) => {
                    emit_error(json, &e);
                    ExitCode::from(1)
                }
            }
        }
        FindingsCommand::Show { finding_id, json } => {
            let encoded_id = match validate_path_id("finding_id", &finding_id) {
                Ok(id) => id,
                Err(e) => {
                    emit_error(json, &e);
                    return ExitCode::from(2);
                }
            };
            match client.get_json(&format!("/v1/findings/{encoded_id}")) {
                Ok(val) => {
                    if json {
                        println!("{}", serde_json::to_string_pretty(&val).unwrap());
                    } else {
                        let f = &val["finding"];
                        println!("Finding:   {}", f["id"].as_str().unwrap_or("?"));
                        println!("Title:     {}", f["title"].as_str().unwrap_or("?"));
                        println!(
                            "Repo:      {} @ {}",
                            f["repo"].as_str().unwrap_or("?"),
                            f["baseSha"].as_str().unwrap_or("?")
                        );
                        println!(
                            "Status:    {} ({}, {})",
                            f["status"].as_str().unwrap_or("?"),
                            f["severity"].as_str().unwrap_or("?"),
                            f["ecosystem"].as_str().unwrap_or("?"),
                        );
                        if let Some(reason) = f["rejectionReason"].as_str() {
                            println!("Rejected:  {reason}");
                        }
                        if let Some(replay) = f["spockReplayCmd"].as_str() {
                            println!("Replay:    {replay}");
                        }
                        if let Some(log) = val["verifier_log"].as_str()
                            && !log.is_empty()
                        {
                            println!(
                                "
--- verifier.log ---
{log}"
                            );
                        }
                    }
                    ExitCode::SUCCESS
                }
                Err(e) => {
                    emit_error(json, &e);
                    ExitCode::from(1)
                }
            }
        }
        FindingsCommand::Submit(args) => {
            let SubmitFindingArgs {
                repo,
                base_sha,
                bug_slug,
                title,
                repro_patch,
                fix_patch,
                repro_cmd,
                suite_cmd,
                report,
                repo_dir,
                repo_tar,
                vendor_tar,
                severity,
                ecosystem,
                visibility,
                seed,
                replay_cmd,
                force,
                verify,
                json,
            } = *args;
            let repro_text = match fs::read_to_string(&repro_patch) {
                Ok(s) => s,
                Err(e) => {
                    emit_error(json, &format!("failed to read {}: {e}", repro_patch.display()));
                    return ExitCode::from(2);
                }
            };
            let fix_text = match fs::read_to_string(&fix_patch) {
                Ok(s) => s,
                Err(e) => {
                    emit_error(json, &format!("failed to read {}: {e}", fix_patch.display()));
                    return ExitCode::from(2);
                }
            };
            let report_text = match report {
                Some(p) => match fs::read_to_string(&p) {
                    Ok(s) => Some(s),
                    Err(e) => {
                        emit_error(json, &format!("failed to read {}: {e}", p.display()));
                        return ExitCode::from(2);
                    }
                },
                None => None,
            };

            let mut repo_artifact_hash: Option<String> = None;
            if let Some(dir) = repo_dir {
                let abs_dir = match canonical_or_abs(&dir) {
                    Ok(p) => p,
                    Err(e) => {
                        emit_error(json, &e);
                        return ExitCode::from(2);
                    }
                };
                let tar_bytes =
                    match build_directories_tar(&abs_dir, std::slice::from_ref(&abs_dir)) {
                        Ok(b) => b,
                        Err(e) => {
                            emit_error(json, &e);
                            return ExitCode::from(2);
                        }
                    };
                let art = LocalArtifact {
                    rel_path: format!("{bug_slug}-repo.tar"),
                    disk_path: abs_dir,
                    kind: "tar",
                    extract: false,
                    bytes: Some(tar_bytes),
                };
                match client.sync_artifacts(&[art]) {
                    Ok(refs) => repo_artifact_hash = refs.into_iter().next().map(|r| r.hash),
                    Err(e) => {
                        emit_error(json, &e);
                        return ExitCode::from(1);
                    }
                }
            } else if let Some(tar_path) = repo_tar {
                let art = LocalArtifact {
                    rel_path: tar_path
                        .file_name()
                        .and_then(|n| n.to_str())
                        .unwrap_or("repo.tar")
                        .to_owned(),
                    disk_path: tar_path,
                    kind: "tar",
                    extract: false,
                    bytes: None,
                };
                match client.sync_artifacts(&[art]) {
                    Ok(refs) => repo_artifact_hash = refs.into_iter().next().map(|r| r.hash),
                    Err(e) => {
                        emit_error(json, &e);
                        return ExitCode::from(1);
                    }
                }
            }

            let mut vendor_artifact_hash: Option<String> = None;
            if let Some(vpath) = vendor_tar {
                let art = LocalArtifact {
                    rel_path: vpath
                        .file_name()
                        .and_then(|n| n.to_str())
                        .unwrap_or("vendor.tar")
                        .to_owned(),
                    disk_path: vpath,
                    kind: "tar",
                    extract: false,
                    bytes: None,
                };
                match client.sync_artifacts(&[art]) {
                    Ok(refs) => vendor_artifact_hash = refs.into_iter().next().map(|r| r.hash),
                    Err(e) => {
                        emit_error(json, &e);
                        return ExitCode::from(1);
                    }
                }
            }

            let mut payload_map = serde_json::Map::new();
            payload_map.insert("repo".to_owned(), serde_json::json!(repo));
            payload_map.insert("base_sha".to_owned(), serde_json::json!(base_sha));
            payload_map.insert("bug_slug".to_owned(), serde_json::json!(bug_slug));
            payload_map.insert("title".to_owned(), serde_json::json!(title));
            payload_map.insert("severity".to_owned(), serde_json::json!(severity));
            payload_map.insert("ecosystem".to_owned(), serde_json::json!(ecosystem));
            payload_map.insert("visibility".to_owned(), serde_json::json!(visibility));
            payload_map.insert("repro_cmd".to_owned(), serde_json::json!(repro_cmd));
            if let Some(cmd) = suite_cmd {
                payload_map.insert("suite_cmd".to_owned(), serde_json::json!(cmd));
            }
            payload_map.insert("repro_patch".to_owned(), serde_json::json!(repro_text));
            payload_map.insert("fix_patch".to_owned(), serde_json::json!(fix_text));
            if let Some(md) = report_text {
                payload_map.insert("report_md".to_owned(), serde_json::json!(md));
            }
            if let Some(hash) = repo_artifact_hash {
                payload_map.insert("repo_artifact_hash".to_owned(), serde_json::json!(hash));
            }
            if let Some(hash) = vendor_artifact_hash {
                payload_map.insert("vendor_artifact_hash".to_owned(), serde_json::json!(hash));
            }
            if let Some(s) = seed {
                payload_map.insert("spock_seed".to_owned(), serde_json::json!(s));
            }
            if let Some(rc) = replay_cmd {
                payload_map.insert("spock_replay_cmd".to_owned(), serde_json::json!(rc));
            }
            payload_map.insert("force".to_owned(), serde_json::json!(force));
            payload_map.insert("verify_now".to_owned(), serde_json::json!(verify));
            let payload = serde_json::Value::Object(payload_map);
            match client.post_json("/v1/findings", &payload) {
                Ok(val) => {
                    if json {
                        println!("{}", serde_json::to_string_pretty(&val).unwrap());
                    } else {
                        let f = &val["finding"];
                        let dedup = val["deduplicated"].as_bool().unwrap_or(false);
                        println!(
                            "{} finding {} [{}] ({} @ {})",
                            if dedup { "Deduplicated" } else { "Submitted" },
                            f["id"].as_str().unwrap_or("?"),
                            f["status"].as_str().unwrap_or("?"),
                            f["repo"].as_str().unwrap_or("?"),
                            f["bugSlug"].as_str().unwrap_or("?"),
                        );
                    }
                    ExitCode::SUCCESS
                }
                Err(e) => {
                    emit_error(json, &e);
                    ExitCode::from(1)
                }
            }
        }
        FindingsCommand::Verify { finding_id, instance_type, json } => {
            let encoded_id = match validate_path_id("finding_id", &finding_id) {
                Ok(id) => id,
                Err(e) => {
                    emit_error(json, &e);
                    return ExitCode::from(2);
                }
            };
            let mut payload_map = serde_json::Map::new();
            if let Some(it) = instance_type {
                payload_map.insert("instance_type".to_owned(), serde_json::json!(it));
            }
            let payload = serde_json::Value::Object(payload_map);
            match client.post_json(&format!("/v1/findings/{encoded_id}/verify"), &payload) {
                Ok(val) => {
                    if json {
                        println!("{}", serde_json::to_string_pretty(&val).unwrap());
                    } else {
                        let ok = val["verified"].as_bool().unwrap_or(false);
                        let st = val["finding"]["status"].as_str().unwrap_or("?");
                        println!("Finding {finding_id}: verified={ok} status={st}");
                        if let Some(reason) = val["finding"]["rejectionReason"].as_str() {
                            eprintln!("Reason: {reason}");
                        }
                    }
                    if val["verified"].as_bool().unwrap_or(false) {
                        ExitCode::SUCCESS
                    } else {
                        ExitCode::from(1)
                    }
                }
                Err(e) => {
                    emit_error(json, &e);
                    ExitCode::from(1)
                }
            }
        }
        FindingsCommand::Triage { finding_id, status, pr_url, json } => {
            let encoded_id = match validate_path_id("finding_id", &finding_id) {
                Ok(id) => id,
                Err(e) => {
                    emit_error(json, &e);
                    return ExitCode::from(2);
                }
            };
            let mut payload_map = serde_json::Map::new();
            payload_map.insert("status".to_owned(), serde_json::json!(status));
            if let Some(url) = pr_url {
                payload_map.insert("pr_url".to_owned(), serde_json::json!(url));
            }
            let payload = serde_json::Value::Object(payload_map);
            match client.patch_json(&format!("/v1/findings/{encoded_id}"), &payload) {
                Ok(val) => {
                    if json {
                        println!("{}", serde_json::to_string_pretty(&val).unwrap());
                    } else {
                        println!(
                            "Updated finding {finding_id} -> {}",
                            val["finding"]["status"].as_str().unwrap_or("?")
                        );
                    }
                    ExitCode::SUCCESS
                }
                Err(e) => {
                    emit_error(json, &e);
                    ExitCode::from(1)
                }
            }
        }
    }
}

fn emit_error(as_json: bool, msg: &str) {
    if as_json {
        eprintln!("{}", crate::json_stderr_error(msg));
    } else {
        eprintln!("error: {msg}");
    }
}

// ---------------------------------------------------------------------------
// Config persistence (~/.config/spock/cloud.json, mode 0600)
// ---------------------------------------------------------------------------

pub(crate) fn config_path() -> Result<PathBuf, String> {
    if let Some(custom) = std::env::var_os("SPOCK_CLOUD_CONFIG")
        && !custom.is_empty()
    {
        return Ok(PathBuf::from(custom));
    }
    if let Some(xdg) = std::env::var_os("XDG_CONFIG_HOME")
        && !xdg.is_empty()
    {
        return Ok(PathBuf::from(xdg).join("spock").join("cloud.json"));
    }
    if let Some(home) = std::env::var_os("HOME")
        && !home.is_empty()
    {
        return Ok(PathBuf::from(home).join(".config").join("spock").join("cloud.json"));
    }
    if let Some(appdata) = std::env::var_os("APPDATA")
        && !appdata.is_empty()
    {
        return Ok(PathBuf::from(appdata).join("spock").join("cloud.json"));
    }
    Err("cannot determine config directory (HOME / XDG_CONFIG_HOME not set)".into())
}

pub(crate) fn load_config() -> Result<Option<CloudConfig>, String> {
    let path = config_path()?;
    if !path.exists() {
        return Ok(None);
    }
    let text =
        fs::read_to_string(&path).map_err(|e| format!("failed to read {}: {e}", path.display()))?;
    let cfg: CloudConfig = serde_json::from_str(&text)
        .map_err(|e| format!("invalid cloud config {}: {e}", path.display()))?;
    Ok(Some(cfg))
}

pub(crate) fn save_config(cfg: &CloudConfig) -> Result<PathBuf, String> {
    let path = config_path()?;
    let json = serde_json::to_string_pretty(cfg)
        .map_err(|e| format!("failed to serialize config: {e}"))?;
    let payload = format!("{json}\n");
    spock_cli::daemon::write_secret_file_0600(&path, payload.as_bytes())
        .map_err(|e| format!("failed to write {}: {e}", path.display()))?;
    Ok(path)
}

// ---------------------------------------------------------------------------
// HTTP client + content-addressed artifact sync
// ---------------------------------------------------------------------------

pub(crate) struct CloudClient {
    endpoint: String,
    auth_mode: AuthMode,
    token: Option<String>,
    cached_access_jwt: Option<String>,
    agent: ureq::Agent,
    /// Hashes already confirmed present on the server during this CLI invocation.
    known_present: HashSet<String>,
    /// Local snapshot content SHA-256 -> server-assigned snapshot ID cache for this CLI invocation.
    uploaded_snapshots: HashMap<String, String>,
    /// When true (`--json`), suppress plain-text `spock cloud: ...` progress lines on stderr.
    quiet_json: bool,
}

impl CloudClient {
    pub(crate) fn new(cfg: &CloudConfig) -> Self {
        let config = ureq::Agent::config_builder()
            .timeout_global(Some(Duration::from_secs(600)))
            .http_status_as_error(false)
            .tls_config(
                ureq::tls::TlsConfig::builder()
                    .root_certs(ureq::tls::RootCerts::PlatformVerifier)
                    .build(),
            )
            .build();
        Self {
            endpoint: cfg.endpoint.trim_end_matches('/').to_owned(),
            auth_mode: cfg.auth_mode,
            token: cfg.token.clone(),
            cached_access_jwt: None,
            agent: config.into(),
            known_present: HashSet::new(),
            uploaded_snapshots: HashMap::new(),
            quiet_json: false,
        }
    }

    pub(crate) fn with_quiet_json(mut self, quiet_json: bool) -> Self {
        self.quiet_json = quiet_json;
        self
    }

    fn url(&self, path: &str) -> String {
        format!("{}{path}", self.endpoint)
    }

    fn resolve_access_jwt(&mut self) -> Option<String> {
        if self.auth_mode != AuthMode::Access {
            return None;
        }
        if let Some(jwt) = &self.cached_access_jwt {
            return Some(jwt.clone());
        }
        if let Ok(jwt) = fetch_cloudflared_access_token(&self.endpoint) {
            self.cached_access_jwt = Some(jwt.clone());
            return Some(jwt);
        }
        None
    }

    fn apply_auth<B>(&mut self, mut req: ureq::RequestBuilder<B>) -> ureq::RequestBuilder<B> {
        if self.auth_mode == AuthMode::Access
            && self.endpoint.starts_with("https://")
            && let Ok(cid) = std::env::var("CF_ACCESS_CLIENT_ID")
            && let Ok(csec) = std::env::var("CF_ACCESS_CLIENT_SECRET")
            && !cid.trim().is_empty()
            && !csec.trim().is_empty()
        {
            req = req
                .header("cf-access-client-id", cid.trim())
                .header("cf-access-client-secret", csec.trim());
        }
        if let Some(jwt) = self.resolve_access_jwt() {
            req = req.header("cf-access-jwt-assertion", &jwt).header("cf-access-token", &jwt);
        }
        if let Some(tok) = &self.token {
            req = req.header("authorization", &format!("Bearer {tok}"));
        }
        req
    }

    pub(crate) fn exchange_access_login(
        &mut self,
    ) -> Result<(Option<String>, Option<String>, HealthResponse), String> {
        let req = self.agent.post(&self.url("/v1/auth/login"));
        let mut resp = self
            .apply_auth(req)
            .send_json(serde_json::json!({ "device_name": "spock-cli" }))
            .map_err(|e| format!("POST /v1/auth/login failed: {e}"))?;
        let status = resp.status().as_u16();
        let body = resp.body_mut().read_to_string().map_err(|e| format!("read body: {e}"))?;
        if !(200..300).contains(&status) {
            return Err(format!("HTTP {status}: {}", extract_error_message(&body)));
        }
        let val: serde_json::Value =
            serde_json::from_str(&body).map_err(|e| format!("invalid login JSON: {e}"))?;
        let token = val.get("token").and_then(serde_json::Value::as_str).map(str::to_owned);
        let user = val.get("user").and_then(serde_json::Value::as_str).map(str::to_owned);
        let health: HealthResponse = serde_json::from_value(val["health"].clone())
            .map_err(|e| format!("invalid health in login response: {e}"))?;
        if let Some(tok) = &token {
            self.token = Some(tok.clone());
        }
        Ok((token, user, health))
    }

    pub(crate) fn get_json(&mut self, path: &str) -> Result<serde_json::Value, String> {
        let req = self.agent.get(&self.url(path));
        let mut resp = self.apply_auth(req).call().map_err(|e| format!("HTTP error: {e}"))?;
        let status = resp.status().as_u16();
        let body = resp.body_mut().read_to_string().map_err(|e| format!("read body: {e}"))?;
        if !(200..300).contains(&status) {
            return Err(format!("HTTP {status}: {}", extract_error_message(&body)));
        }
        serde_json::from_str(&body).map_err(|e| format!("invalid JSON from {path}: {e}"))
    }

    pub(crate) fn post_json<T: Serialize>(
        &mut self,
        path: &str,
        payload: &T,
    ) -> Result<serde_json::Value, String> {
        let req = self.agent.post(&self.url(path));
        let mut resp =
            self.apply_auth(req).send_json(payload).map_err(|e| format!("HTTP error: {e}"))?;
        let status = resp.status().as_u16();
        let body = resp.body_mut().read_to_string().map_err(|e| format!("read body: {e}"))?;
        if !(200..300).contains(&status) {
            return Err(format!("HTTP {status}: {}", extract_error_message(&body)));
        }
        serde_json::from_str(&body).map_err(|e| format!("invalid JSON from {path}: {e}"))
    }

    pub(crate) fn health(&mut self) -> Result<HealthResponse, String> {
        let req = self.agent.get(&self.url("/health"));
        let mut resp = self.apply_auth(req).call().map_err(|e| format!("HTTP error: {e}"))?;
        let status = resp.status().as_u16();
        let body = resp.body_mut().read_to_string().map_err(|e| format!("read body: {e}"))?;
        if status == 401 {
            return Err("unauthorized: invalid bearer token".into());
        }
        if !(200..300).contains(&status) {
            return Err(format!("HTTP {status}: {}", extract_error_message(&body)));
        }
        serde_json::from_str(&body).map_err(|e| format!("invalid /health JSON: {e}"))
    }

    /// Hash local files (or in-memory tar bundles) with SHA-256, query `/v1/artifacts/check`,
    /// and upload only missing blobs (sending `x-spock-sha256` for streaming R2 uploads).
    pub(crate) fn sync_artifacts(
        &mut self,
        artifacts: &[LocalArtifact],
    ) -> Result<Vec<ArtifactRef>, String> {
        let mut refs = Vec::with_capacity(artifacts.len());
        let mut by_hash: BTreeMap<String, (&LocalArtifact, Vec<u8>)> = BTreeMap::new();

        for art in artifacts {
            let bytes = match &art.bytes {
                Some(b) => b.clone(),
                None => fs::read(&art.disk_path)
                    .map_err(|e| format!("failed to read {}: {e}", art.disk_path.display()))?,
            };
            let hash = sha256_hex(&bytes);
            refs.push(ArtifactRef {
                path: art.rel_path.clone(),
                hash: hash.clone(),
                kind: Some(art.kind.to_owned()),
                extract: art.extract,
            });
            by_hash.entry(hash).or_insert((art, bytes));
        }

        let to_check: Vec<String> =
            by_hash.keys().filter(|h| !self.known_present.contains(*h)).cloned().collect();

        if !to_check.is_empty() {
            let check_req = self.agent.post(&self.url("/v1/artifacts/check"));
            let mut resp = self
                .apply_auth(check_req)
                .send_json(serde_json::json!({ "hashes": to_check }))
                .map_err(|e| format!("artifact check failed: {e}"))?;
            let status = resp.status().as_u16();
            let body = resp.body_mut().read_to_string().map_err(|e| format!("read body: {e}"))?;
            if !(200..300).contains(&status) {
                return Err(format!(
                    "artifact check failed (HTTP {status}): {}",
                    extract_error_message(&body)
                ));
            }
            let checked: ArtifactCheckResponse = serde_json::from_str(&body)
                .map_err(|e| format!("invalid artifact check JSON: {e}"))?;
            for h in checked.present {
                self.known_present.insert(h);
            }

            if !checked.missing.is_empty() && !self.quiet_json {
                let mut total_bytes: usize = 0;
                let mut summary_parts: Vec<String> = Vec::new();
                for h in &checked.missing {
                    if let Some((art, bytes)) = by_hash.get(h) {
                        total_bytes += bytes.len();
                        let label = if art.extract { "bundle.tar" } else { &art.rel_path };
                        summary_parts.push(format!("{label} ({})", format_bytes(bytes.len())));
                    }
                }
                eprintln!(
                    "spock cloud: uploading {} artifact(s) ({}): {}",
                    checked.missing.len(),
                    format_bytes(total_bytes),
                    summary_parts.join(", "),
                );
            }

            for missing_hash in checked.missing {
                let Some((art, bytes)) = by_hash.get(&missing_hash) else { continue };
                let up_req = self.agent.post(&self.url("/v1/artifacts"));
                let mut up = self
                    .apply_auth(up_req)
                    .header("content-type", "application/octet-stream")
                    .header("x-spock-sha256", &missing_hash)
                    .header("x-spock-hash", &missing_hash)
                    .header("x-spock-kind", art.kind)
                    .header("x-spock-name", &art.rel_path)
                    .send(bytes.as_slice())
                    .map_err(|e| format!("upload artifact {} failed: {e}", art.rel_path))?;
                let up_status = up.status().as_u16();
                let up_body =
                    up.body_mut().read_to_string().map_err(|e| format!("read body: {e}"))?;
                if !(200..300).contains(&up_status) {
                    return Err(format!(
                        "upload artifact {} failed (HTTP {up_status}): {}",
                        art.rel_path,
                        extract_error_message(&up_body)
                    ));
                }
                self.known_present.insert(missing_hash);
            }
        }

        Ok(refs)
    }

    /// Upload raw `.snap` bytes via `POST /v1/snapshots` (`application/octet-stream`) and return
    /// the server-assigned `snapshot.id`.
    pub(crate) fn upload_snapshot(
        &mut self,
        bytes: &[u8],
        label: Option<&str>,
    ) -> Result<String, String> {
        let hash = sha256_hex(bytes);
        if let Some(existing) = self.uploaded_snapshots.get(&hash) {
            return Ok(existing.clone());
        }
        if !self.quiet_json {
            let name = label.unwrap_or("snapshot.snap");
            eprintln!("spock cloud: uploading snapshot {name} ({})", format_bytes(bytes.len()));
        }
        let mut req = self
            .apply_auth(self.agent.post(&self.url("/v1/snapshots")))
            .header("content-type", "application/octet-stream")
            .header("x-spock-snapshot-kind", "wasi-state");
        if let Some(lbl) = label
            && !lbl.is_empty()
            && !lbl.bytes().any(|b| b == b'\r' || b == b'\n' || b == 0)
        {
            req = req.header("x-spock-label", lbl);
        }
        let mut resp = req.send(bytes).map_err(|e| format!("POST /v1/snapshots failed: {e}"))?;
        let status = resp.status().as_u16();
        let body = resp.body_mut().read_to_string().map_err(|e| format!("read body: {e}"))?;
        if !(200..300).contains(&status) {
            return Err(format!(
                "upload snapshot failed (HTTP {status}): {}",
                extract_error_message(&body)
            ));
        }
        let val: serde_json::Value =
            serde_json::from_str(&body).map_err(|e| format!("invalid /v1/snapshots JSON: {e}"))?;
        let id = val["snapshot"]["id"]
            .as_str()
            .ok_or_else(|| "invalid /v1/snapshots response: missing snapshot.id".to_owned())?
            .to_owned();
        if !is_valid_snapshot_id(&id) {
            return Err(format!("server returned invalid snapshot id `{id}`"));
        }
        self.uploaded_snapshots.insert(hash, id.clone());
        Ok(id)
    }

    pub(crate) fn run_test(&mut self, req: &CloudTestRequest) -> Result<CloudTestResponse, String> {
        let http_req = self.agent.post(&self.url("/v1/test"));
        let mut resp = self
            .apply_auth(http_req)
            .send_json(req)
            .map_err(|e| format!("POST /v1/test failed: {e}"))?;
        let status = resp.status().as_u16();
        let body = resp.body_mut().read_to_string().map_err(|e| format!("read body: {e}"))?;
        if !(200..300).contains(&status) {
            return Err(format!(
                "cloud test failed (HTTP {status}): {}",
                extract_error_message(&body)
            ));
        }

        // Async job submission (`202 Accepted`): poll `/v1/jobs/:id` until finished so long
        // multi-seed campaigns never hit Cloudflare's ~100s synchronous edge HTTP timeout.
        if status == 202 {
            let val: serde_json::Value = serde_json::from_str(&body)
                .map_err(|e| format!("invalid async /v1/test JSON: {e}"))?;
            let job_id = val["job_id"]
                .as_str()
                .ok_or_else(|| "async /v1/test missing job_id".to_owned())?
                .to_owned();
            let shards = val["shards"].as_u64().unwrap_or(1);
            let instance_type = val["instance_type"].as_str().unwrap_or("default");
            if !self.quiet_json {
                eprintln!(
                    "spock cloud: submitted job {job_id} ({shards} shard(s), {instance_type}) — cancel: spock cloud jobs cancel {job_id}"
                );
            }
            let poll_path = val["poll_url"]
                .as_str()
                .map(str::to_owned)
                .unwrap_or_else(|| format!("/v1/jobs/{}", percent_encode(&job_id)));
            return self.poll_test_job(&job_id, &poll_path);
        }

        serde_json::from_str(&body).map_err(|e| format!("invalid /v1/test JSON: {e}"))
    }

    fn poll_test_job(
        &mut self,
        job_id: &str,
        poll_path: &str,
    ) -> Result<CloudTestResponse, String> {
        let timeout_secs = std::env::var("SPOCK_CLOUD_POLL_TIMEOUT_SECS")
            .ok()
            .and_then(|s| s.parse::<u64>().ok())
            .unwrap_or(30 * 60)
            .max(1);
        let deadline = std::time::Instant::now() + Duration::from_secs(timeout_secs);
        let mut consecutive_errors = 0u32;
        let mut last_completed: u64 = 0;
        loop {
            if std::time::Instant::now() >= deadline {
                return Err(format!(
                    "timed out waiting for cloud job {job_id} after {timeout_secs}s"
                ));
            }
            std::thread::sleep(Duration::from_millis(1200));
            let val = match self.get_json(poll_path) {
                Ok(v) => {
                    consecutive_errors = 0;
                    v
                }
                Err(e) => {
                    consecutive_errors += 1;
                    if consecutive_errors >= 5 {
                        return Err(format!("polling {poll_path} failed: {e}"));
                    }
                    continue;
                }
            };
            let job = &val["job"];
            let status = job["status"].as_str().unwrap_or("");
            let shards_completed = job["shardsCompleted"].as_u64().unwrap_or(0);
            let shards_requested = job["shardsRequested"].as_u64().unwrap_or(1);
            if shards_completed > last_completed {
                last_completed = shards_completed;
                if !self.quiet_json {
                    eprintln!(
                        "spock cloud: job {job_id} progress: {shards_completed}/{shards_requested} shard(s) complete"
                    );
                }
            }
            match status {
                "running" | "queued" | "pending" => continue,
                "cancelled" => {
                    let msg = job["summary"].as_str().unwrap_or("cloud job cancelled");
                    return Err(format!("cancelled: {msg}"));
                }
                "error" => {
                    let msg = job["summary"]
                        .as_str()
                        .or_else(|| job["output"]["error"].as_str())
                        .unwrap_or("cloud job failed");
                    return Err(msg.to_owned());
                }
                "passed" | "failed" | "completed" | "done" => {}
                other => {
                    return Err(format!("unexpected cloud job status '{other}' for job {job_id}"));
                }
            }
            let output = &job["output"];
            if let Ok(full) = serde_json::from_value::<CloudTestResponse>(output.clone()) {
                return Ok(full);
            }
            // Fallback when job.output stores raw TestResultJson directly.
            return Ok(CloudTestResponse {
                result: output.clone(),
                cloud: CloudTestMeta {
                    shards_requested: job["shardsRequested"].as_u64().unwrap_or(1),
                    shards_completed: job["shardsCompleted"].as_u64().unwrap_or(1),
                    stopped_early: false,
                    wall_ms: job["wallMs"].as_u64().unwrap_or(0),
                    runner_ids: job["runnerIds"]
                        .as_array()
                        .map(|a| a.iter().filter_map(|v| v.as_str().map(str::to_owned)).collect())
                        .unwrap_or_default(),
                },
            });
        }
    }

    pub(crate) fn patch_json(
        &mut self,
        path: &str,
        payload: &serde_json::Value,
    ) -> Result<serde_json::Value, String> {
        let http_req = self.agent.patch(&self.url(path));
        let mut resp = self
            .apply_auth(http_req)
            .send_json(payload)
            .map_err(|e| format!("PATCH {path} failed: {e}"))?;
        let status = resp.status().as_u16();
        let body = resp.body_mut().read_to_string().map_err(|e| format!("read body: {e}"))?;
        if !(200..300).contains(&status) {
            return Err(format!(
                "PATCH {path} failed (HTTP {status}): {}",
                extract_error_message(&body)
            ));
        }
        serde_json::from_str(&body).map_err(|e| format!("invalid {path} JSON: {e}"))
    }

    pub(crate) fn run_check(
        &mut self,
        req: &CloudCheckRequest,
    ) -> Result<CommandRunResponse, String> {
        self.post_command("/v1/check", req)
    }

    pub(crate) fn run_prove(
        &mut self,
        req: &CloudProveRequest,
    ) -> Result<CommandRunResponse, String> {
        self.post_command("/v1/prove", req)
    }

    fn post_command<T: Serialize>(
        &mut self,
        path: &str,
        req: &T,
    ) -> Result<CommandRunResponse, String> {
        let http_req = self.agent.post(&self.url(path));
        let mut resp = self
            .apply_auth(http_req)
            .send_json(req)
            .map_err(|e| format!("POST {path} failed: {e}"))?;
        let status = resp.status().as_u16();
        let body = resp.body_mut().read_to_string().map_err(|e| format!("read body: {e}"))?;
        if !(200..300).contains(&status) {
            return Err(format!(
                "cloud request {path} failed (HTTP {status}): {}",
                extract_error_message(&body)
            ));
        }
        serde_json::from_str(&body).map_err(|e| format!("invalid {path} JSON: {e}"))
    }
}

fn extract_error_message(body: &str) -> String {
    if let Ok(val) = serde_json::from_str::<serde_json::Value>(body)
        && let Some(msg) = val.get("error").and_then(serde_json::Value::as_str)
    {
        return msg.to_owned();
    }
    body.trim().to_owned()
}

pub(crate) fn sha256_hex(bytes: &[u8]) -> String {
    let digest = Sha256::digest(bytes);
    let mut out = String::with_capacity(64);
    for b in digest {
        use std::fmt::Write as _;
        let _ = write!(&mut out, "{b:02x}");
    }
    out
}

/// Maximum safe seed value for cloud execution: `(2^53) - 2` (`9_007_199_254_740_990`),
/// so exclusive `seed_end = seed + 1` stays within JS `Number.MAX_SAFE_INTEGER` (`(2^53) - 1`).
pub(crate) const MAX_CLOUD_SEED: u64 = (1u64 << 53) - 2;

/// Maximum uncompressed size of a single auto-collected directory tar bundle or uploaded snapshot (128 MiB).
const MAX_BUNDLE_BYTES: usize = 128 * 1024 * 1024;
pub(crate) const MAX_SNAPSHOT_BYTES: usize = MAX_BUNDLE_BYTES;

/// Validate a remote cloud snapshot ID (`[A-Za-z0-9_-]{8,128}`).
pub(crate) fn is_valid_snapshot_id(id: &str) -> bool {
    (8..=128).contains(&id.len())
        && id.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-')
}

/// Returns true if a `--snapshot` argument should be treated as a local file path rather than a
/// remote snapshot ID: existing local file, contains a path separator, or ends in `.snap`.
pub(crate) fn is_local_snapshot_path(raw: &str) -> bool {
    Path::new(raw).is_file()
        || raw.contains('/')
        || raw.contains('\\')
        || raw.to_ascii_lowercase().ends_with(".snap")
}

/// Validate and read a local `.snap` file before cloud artifact upload.
pub(crate) fn prepare_local_snapshot(path: &Path) -> Result<(Vec<u8>, Option<String>), String> {
    if let Some(bad) = has_sensitive_component(path) {
        return Err(format!(
            "refusing to upload sensitive snapshot path '{}' (matched '{bad}') to spock cloud",
            path.display()
        ));
    }
    let meta = fs::metadata(path).map_err(|e| {
        if e.kind() == std::io::ErrorKind::NotFound {
            format!("snapshot file '{}' does not exist", path.display())
        } else {
            format!("failed to read snapshot '{}': {e}", path.display())
        }
    })?;
    if !meta.is_file() {
        return Err(format!("snapshot path '{}' is not a regular file", path.display()));
    }
    let abs = fs::canonicalize(path)
        .map_err(|e| format!("failed to canonicalize snapshot '{}': {e}", path.display()))?;
    if let Some(bad) = has_sensitive_component(&abs) {
        return Err(format!(
            "refusing to upload sensitive snapshot path '{}' (resolved to '{}', matched '{bad}') to spock cloud",
            path.display(),
            abs.display()
        ));
    }
    if meta.len() > MAX_SNAPSHOT_BYTES as u64 {
        return Err(format!(
            "snapshot '{}' ({}) exceeds max size ({})",
            path.display(),
            format_bytes(usize::try_from(meta.len()).unwrap_or(usize::MAX)),
            format_bytes(MAX_SNAPSHOT_BYTES)
        ));
    }
    let bytes =
        fs::read(&abs).map_err(|e| format!("failed to read snapshot '{}': {e}", path.display()))?;
    if bytes.len() > MAX_SNAPSHOT_BYTES {
        return Err(format!(
            "snapshot '{}' ({}) exceeds max size ({})",
            path.display(),
            format_bytes(bytes.len()),
            format_bytes(MAX_SNAPSHOT_BYTES)
        ));
    }
    let label = path.file_name().and_then(|n| n.to_str()).map(str::to_owned);
    Ok((bytes, label))
}

// ---------------------------------------------------------------------------
// Workspace artifact collection for check, prove, and test
// ---------------------------------------------------------------------------

pub(crate) struct CollectedSuite {
    pub(crate) artifacts: Vec<LocalArtifact>,
    pub(crate) remote_paths: Vec<String>,
    pub(crate) remote_root: Option<String>,
}

/// Collect all `.spock` files needed to run a suite (`check` or `prove`) remotely.
pub(crate) fn collect_suite_artifacts(
    paths: &[PathBuf],
    root: Option<&Path>,
) -> Result<CollectedSuite, String> {
    let root_canon = match root {
        Some(r) => {
            if let Some(bad) = has_sensitive_component(r) {
                return Err(format!(
                    "refusing to upload sensitive root '{}' (matched '{bad}') to spock cloud",
                    r.display()
                ));
            }
            check_symlink_components_contained(r)?;
            let abs_r = fs::canonicalize(r).map_err(|e| format!("{}: {e}", r.display()))?;
            if let Some(bad) = has_sensitive_component(&abs_r) {
                return Err(format!(
                    "refusing to upload sensitive root '{}' (resolved to '{}', matched '{bad}') to spock cloud",
                    r.display(),
                    abs_r.display()
                ));
            }
            Some(abs_r)
        }
        None => None,
    };

    let mut selected_paths: Vec<PathBuf> = Vec::new();
    let mut allowed_roots: Vec<PathBuf> = Vec::new();
    let mut anchor_paths: Vec<PathBuf> = Vec::new();
    let mut default_dir_canon: Option<PathBuf> = None;

    if paths.is_empty() {
        if let Some(abs_r) = &root_canon {
            allowed_roots.push(abs_r.clone());
            anchor_paths.push(abs_r.clone());
            specs::walk_dir_contained(abs_r, &mut selected_paths)?;
        } else {
            specs::check_default_dir()?;
            let default_dir = Path::new(specs::DEFAULT_DIR);
            check_symlink_components_contained(default_dir)?;
            let abs_default = fs::canonicalize(default_dir)
                .map_err(|e| format!("{}: {e}", default_dir.display()))?;
            if let Some(bad) = has_sensitive_component(&abs_default) {
                return Err(format!(
                    "refusing to upload sensitive path '{}' (matched '{bad}') to spock cloud",
                    abs_default.display()
                ));
            }
            specs::walk_dir_contained(default_dir, &mut selected_paths)?;
            allowed_roots.push(abs_default.clone());
            anchor_paths.push(abs_default.clone());
            if let Some(parent) = abs_default.parent() {
                anchor_paths.push(parent.to_path_buf());
            }
            default_dir_canon = Some(abs_default);
        }
    } else {
        if let Some(abs_r) = &root_canon {
            allowed_roots.push(abs_r.clone());
            anchor_paths.push(abs_r.clone());
        }
        for p in paths {
            if let Some(bad) = has_sensitive_component(p) {
                return Err(format!(
                    "refusing to upload sensitive path '{}' (matched '{bad}') to spock cloud",
                    p.display()
                ));
            }
            check_symlink_components_contained(p)?;
            if !p.exists() {
                return Err(format!("{}: no such file or directory", p.display()));
            }
            let abs_p = fs::canonicalize(p).map_err(|e| format!("{}: {e}", p.display()))?;
            if let Some(bad) = has_sensitive_component(&abs_p) {
                return Err(format!(
                    "refusing to upload sensitive path '{}' (resolved to '{}', matched '{bad}') to spock cloud",
                    p.display(),
                    abs_p.display()
                ));
            }
            anchor_paths.push(abs_p.clone());
            if abs_p.is_dir() {
                allowed_roots.push(abs_p.clone());
                specs::walk_dir_contained(p, &mut selected_paths)?;
            } else if abs_p.is_file() {
                if let Some(parent) = abs_p.parent() {
                    allowed_roots.push(parent.to_path_buf());
                }
                selected_paths.push(p.clone());
            }
        }
    }

    if selected_paths.is_empty() {
        return Err("no `.spock` files found to upload to spock cloud".into());
    }

    // Collect every selected `.spock` file plus all sibling `.spock` files in each inferred
    // source root so `use` module imports resolve identically inside the cloud container.
    let mut disk_files: BTreeMap<PathBuf, &'static str> = BTreeMap::new();
    let mut extra_roots: Vec<PathBuf> = Vec::new();
    if let Some(abs_r) = &root_canon {
        extra_roots.push(abs_r.clone());
    }

    for path in &selected_paths {
        if let Some(bad) = has_sensitive_component(path) {
            return Err(format!(
                "refusing to upload sensitive path '{}' (matched '{bad}') to spock cloud",
                path.display()
            ));
        }
        let is_symlink = fs::symlink_metadata(path).is_ok_and(|m| m.file_type().is_symlink());
        let abs = fs::canonicalize(path).map_err(|e| format!("{}: {e}", path.display()))?;
        if let Some(bad) = has_sensitive_component(&abs) {
            return Err(format!(
                "refusing to upload sensitive path '{}' (resolved to '{}', matched '{bad}') to spock cloud",
                path.display(),
                abs.display()
            ));
        }
        if !allowed_roots.iter().any(|r| abs.starts_with(r)) {
            let label = if is_symlink { "out-of-root symlink" } else { "out-of-root path" };
            return Err(format!("refusing {label} '{}' -> '{}'", path.display(), abs.display()));
        }
        if abs.is_file() {
            disk_files.insert(abs.clone(), "spock");
        }
        if root_canon.is_none()
            && let Ok(inferred) = spock_types::SourceRoot::infer_on_disk(&abs)
        {
            let dir = canonical_or_abs(inferred.dir())?;
            if dir.is_dir() && !extra_roots.contains(&dir) {
                extra_roots.push(dir);
            }
        }
    }

    for rdir in &extra_roots {
        if !rdir.is_dir() {
            continue;
        }
        if let Some(bad) = has_sensitive_component(rdir) {
            return Err(format!(
                "refusing to upload sensitive directory '{}' (matched '{bad}') to spock cloud",
                rdir.display()
            ));
        }
        let mut siblings = Vec::new();
        specs::walk_dir_contained(rdir, &mut siblings)?;
        for sib in siblings {
            if let Some(bad) = has_sensitive_component(&sib) {
                return Err(format!(
                    "refusing to upload sensitive path '{}' (matched '{bad}') to spock cloud",
                    sib.display()
                ));
            }
            let abs = fs::canonicalize(&sib).map_err(|e| format!("{}: {e}", sib.display()))?;
            if let Some(bad) = has_sensitive_component(&abs) {
                return Err(format!(
                    "refusing to upload sensitive path '{}' (resolved to '{}', matched '{bad}') to spock cloud",
                    sib.display(),
                    abs.display()
                ));
            }
            if !abs.starts_with(rdir) {
                return Err(format!(
                    "refusing out-of-root path '{}' -> '{}' outside '{}'",
                    sib.display(),
                    abs.display(),
                    rdir.display()
                ));
            }
            if abs.is_file() {
                disk_files.entry(abs).or_insert("spock");
            }
        }
    }

    anchor_paths.extend(disk_files.keys().cloned());
    let base_dir = common_ancestor_dir(&anchor_paths)?;

    let artifacts: Vec<LocalArtifact> = disk_files
        .into_iter()
        .map(|(disk_path, kind)| {
            let rel_path = relative_slash_path(&base_dir, &disk_path)?;
            Ok(LocalArtifact { rel_path, disk_path, kind, extract: false, bytes: None })
        })
        .collect::<Result<_, String>>()?;

    let remote_paths: Vec<String> = if paths.is_empty() {
        if let Some(abs_r) = &root_canon {
            vec![relative_slash_path(&base_dir, abs_r)?]
        } else if let Some(abs_default) = &default_dir_canon {
            // Pass the default directory relative path (e.g. `spec`) instead of enumerating
            // individual `.spock` files, so library-only `.spock` files without models are
            // skipped identically to local `spock check` / `spock prove`.
            vec![relative_slash_path(&base_dir, abs_default)?]
        } else {
            return Err("no `.spock` files found to upload to spock cloud".into());
        }
    } else {
        paths
            .iter()
            .map(|p| relative_slash_path(&base_dir, &canonical_or_abs(p)?))
            .collect::<Result<_, String>>()?
    };

    let remote_root = match &root_canon {
        Some(abs_r) => Some(relative_slash_path(&base_dir, abs_r)?),
        None => None,
    };

    Ok(CollectedSuite { artifacts, remote_paths, remote_root })
}

pub(crate) struct CollectedTestArtifacts {
    pub(crate) artifacts: Vec<LocalArtifact>,
    pub(crate) remote_spec: String,
    pub(crate) remote_root: Option<String>,
    pub(crate) remote_entry_bins: Vec<String>,
}

/// Verifies that every component prefix of `path` (stripping trailing `/` via `Path::components()`)
/// does not traverse a symlink whose canonical target escapes that symlink's canonical parent
/// directory (and canonical CWD when `path` is relative).
pub(crate) fn check_symlink_components_contained(path: &Path) -> Result<(), String> {
    let canon_cwd = if !path.is_absolute() {
        Some(
            std::env::current_dir()
                .and_then(fs::canonicalize)
                .map_err(|e| format!("failed to read cwd: {e}"))?,
        )
    } else {
        None
    };

    let mut prefix = PathBuf::new();
    for comp in path.components() {
        prefix.push(comp);
        if !matches!(comp, std::path::Component::Normal(_)) {
            continue;
        }
        if let Ok(meta) = fs::symlink_metadata(&prefix)
            && meta.file_type().is_symlink()
        {
            let target = fs::canonicalize(&prefix).map_err(|e| {
                format!("refusing broken or unreadable symlink '{}': {e}", prefix.display())
            })?;
            let parent = prefix
                .parent()
                .filter(|p| !p.as_os_str().is_empty())
                .unwrap_or_else(|| Path::new("."));
            let canon_parent = fs::canonicalize(parent)
                .map_err(|e| format!("failed to canonicalize '{}': {e}", parent.display()))?;
            if !target.starts_with(&canon_parent) {
                return Err(format!(
                    "refusing out-of-root symlink '{}' -> '{}' outside '{}'",
                    prefix.display(),
                    target.display(),
                    canon_parent.display(),
                ));
            }
            if let Some(cwd) = &canon_cwd
                && !target.starts_with(cwd)
            {
                return Err(format!(
                    "refusing out-of-root symlink '{}' -> '{}' outside '{}'",
                    prefix.display(),
                    target.display(),
                    cwd.display(),
                ));
            }
        }
    }
    Ok(())
}

/// Collect `.spock` files, entry artifacts, `--vfs-dir` / `--vfs-mount` / `--bundle` directories
/// (packed into a deterministic POSIX ustar `.tar` bundle), and script args for a single `spock test`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn collect_test_artifacts(
    spec_path: &Path,
    project_dir: &Path,
    entry: &str,
    runtime: &str,
    test_args: &[String],
    extra_bundles: &[PathBuf],
    entry_bins: &std::collections::HashMap<String, String>,
    root: Option<&Path>,
) -> Result<CollectedTestArtifacts, String> {
    if let Some(bad) = has_sensitive_component(spec_path) {
        return Err(format!(
            "refusing to upload sensitive path '{}' (matched '{bad}') to spock cloud",
            spec_path.display()
        ));
    }
    check_symlink_components_contained(spec_path)?;
    if let Some(r) = root {
        check_symlink_components_contained(r)?;
    }
    let abs_spec = canonical_or_abs(spec_path)?;
    if let Some(bad) = has_sensitive_component(&abs_spec) {
        return Err(format!(
            "refusing to upload sensitive path '{}' (resolved to '{}', matched '{bad}') to spock cloud",
            spec_path.display(),
            abs_spec.display()
        ));
    }
    let abs_project = canonical_or_abs(project_dir)?;
    let cwd = std::env::current_dir().map_err(|e| format!("failed to read cwd: {e}"))?;

    let mut disk_files: BTreeMap<PathBuf, &'static str> = BTreeMap::new();
    let mut bundle_dirs: Vec<PathBuf> = Vec::new();
    disk_files.insert(abs_spec.clone(), "spock");

    // Include `spock.toml` if present so project_root_for() resolves identically in the container.
    // When the spec lives in a subdirectory of `abs_project` and no `spock.toml` exists on disk
    // (e.g. root was detected via `Cargo.toml`, `package.json`, `go.mod`, or `spec/`), synthesize
    // an empty `spock.toml` at `abs_project` so `project_root_for()` inside the container anchors
    // to the exact same project root.
    let spock_toml = abs_project.join("spock.toml");
    let mut synthetic_spock_toml: Option<PathBuf> = None;
    if spock_toml.is_file() {
        let abs_toml = fs::canonicalize(&spock_toml)
            .map_err(|e| format!("failed to canonicalize '{}': {e}", spock_toml.display()))?;
        if let Some(bad) = has_sensitive_component(&abs_toml) {
            return Err(format!(
                "refusing to upload sensitive path '{}' (resolved to '{}', matched '{bad}') to spock cloud",
                spock_toml.display(),
                abs_toml.display()
            ));
        }
        if !abs_toml.starts_with(&abs_project) {
            return Err(format!(
                "refusing out-of-root symlink '{}' -> '{}'",
                spock_toml.display(),
                abs_toml.display()
            ));
        }
        disk_files.insert(spock_toml, "file");
    } else if abs_spec.parent() != Some(abs_project.as_path()) {
        synthetic_spock_toml = Some(spock_toml);
    }

    // Include sibling `.spock` files under the source root for `use` imports.
    let source_root_dir = if let Some(r) = root {
        Some(canonical_or_abs(r)?)
    } else {
        spock_types::SourceRoot::infer_on_disk(&abs_spec)
            .ok()
            .and_then(|sr| canonical_or_abs(sr.dir()).ok())
    };
    if let Some(rdir) = &source_root_dir
        && rdir.is_dir()
    {
        let mut siblings = Vec::new();
        specs::walk_dir_contained(rdir, &mut siblings)?;
        for sib in siblings {
            if let Some(bad) = has_sensitive_component(&sib) {
                return Err(format!(
                    "refusing to upload sensitive path '{}' (matched '{bad}') to spock cloud",
                    sib.display()
                ));
            }
            let abs = fs::canonicalize(&sib).map_err(|e| format!("{}: {e}", sib.display()))?;
            if let Some(bad) = has_sensitive_component(&abs) {
                return Err(format!(
                    "refusing to upload sensitive path '{}' (resolved to '{}', matched '{bad}') to spock cloud",
                    sib.display(),
                    abs.display()
                ));
            }
            if !abs.starts_with(rdir) {
                return Err(format!(
                    "refusing out-of-root path '{}' -> '{}' outside '{}'",
                    sib.display(),
                    abs.display(),
                    rdir.display()
                ));
            }
            if abs.is_file() {
                disk_files.entry(abs).or_insert("spock");
            }
        }
    }

    let mut register_candidate = |raw: &Path,
                                  default_kind: &'static str,
                                  explicit_cli: bool|
     -> Result<(), String> {
        let candidate = if raw.is_absolute() {
            raw.to_path_buf()
        } else if explicit_cli {
            let from_cwd = cwd.join(raw);
            if from_cwd.exists() || fs::symlink_metadata(&from_cwd).is_ok() {
                from_cwd
            } else {
                abs_project.join(raw)
            }
        } else {
            abs_project.join(raw)
        };
        if let Some(bad) =
            has_sensitive_component(raw).or_else(|| has_sensitive_component(&candidate))
        {
            return Err(format!(
                "refusing to upload sensitive path '{}' (matched '{bad}') to spock cloud",
                candidate.display()
            ));
        }
        let is_symlink = fs::symlink_metadata(&candidate).is_ok_and(|m| m.file_type().is_symlink());
        if candidate.is_file() || candidate.is_dir() {
            let abs = fs::canonicalize(&candidate)
                .map_err(|e| format!("failed to canonicalize '{}': {e}", candidate.display()))?;
            if !explicit_cli
                && !abs.starts_with(&abs_project)
                && !source_root_dir.as_ref().is_some_and(|r| abs.starts_with(r))
            {
                let label = if is_symlink { "out-of-root symlink" } else { "out-of-root path" };
                return Err(format!(
                    "refusing {label} '{}' -> '{}' outside project root '{}'; pass explicitly via `--bundle` or `--entry-bin` if intended",
                    candidate.display(),
                    abs.display(),
                    abs_project.display(),
                ));
            }
            if let Some(bad) = has_sensitive_component(&abs) {
                return Err(format!(
                    "refusing to upload sensitive path '{}' (resolved to '{}', matched '{bad}') to spock cloud",
                    candidate.display(),
                    abs.display()
                ));
            }
            if abs.is_file() {
                let kind = if default_kind == "wasm"
                    || abs.extension().and_then(|e| e.to_str()) == Some("wasm")
                {
                    "wasm"
                } else {
                    default_kind
                };
                disk_files.insert(abs, kind);
            } else if abs.is_dir() && !bundle_dirs.contains(&abs) {
                bundle_dirs.push(abs);
            }
        }
        Ok(())
    };

    // Include the test entry file (e.g. `.wasm`, `.js`, `.py`, binary).
    let entry_kind = if runtime == "wasm" {
        "wasm"
    } else if runtime == "exec" {
        "exec"
    } else {
        "file"
    };
    register_candidate(Path::new(entry), entry_kind, false)?;

    // Auto-collect host files & directories referenced in test `args` (e.g. `--vfs-dir=...`,
    // `--vfs-mount=HOST:GUEST`, or script paths like `app.py`, `sim.rb`, `bundle.avm`, `app.js`).
    let mut i = 0usize;
    while i < test_args.len() {
        let arg = &test_args[i];
        if let Some(dir) = arg.strip_prefix("--vfs-dir=") {
            register_candidate(Path::new(dir), "file", false)?;
        } else if arg == "--vfs-dir" && i + 1 < test_args.len() {
            i += 1;
            register_candidate(Path::new(&test_args[i]), "file", false)?;
        } else if let Some(spec_val) = arg.strip_prefix("--vfs-mount=") {
            if let Some((host, _guest)) = spec_val.split_once(':') {
                register_candidate(Path::new(host), "file", false)?;
            }
        } else if arg == "--vfs-mount" && i + 1 < test_args.len() {
            i += 1;
            if let Some((host, _guest)) = test_args[i].split_once(':') {
                register_candidate(Path::new(host), "file", false)?;
            }
        } else if !arg.starts_with('-') {
            register_candidate(Path::new(arg), "file", false)?;
        }
        i += 1;
    }

    // Explicit `--bundle <PATH>` files or directories (allowed out-of-root, still checked for secrets).
    for extra in extra_bundles {
        register_candidate(extra, "file", true)?;
    }

    // Any `--entry-bin` overrides (explicit CLI paths: resolve relative against CWD first,
    // falling back to `abs_project`; error explicitly if missing; still checked for secrets).
    let mut remapped_entry_bins: Vec<(String, PathBuf)> = Vec::new();
    for (name, path_str) in entry_bins {
        let raw_p = Path::new(path_str);
        let candidate = if raw_p.is_absolute() {
            raw_p.to_path_buf()
        } else {
            let from_cwd = cwd.join(raw_p);
            if from_cwd.exists() || fs::symlink_metadata(&from_cwd).is_ok() {
                from_cwd
            } else {
                abs_project.join(raw_p)
            }
        };
        if let Some(bad) =
            has_sensitive_component(raw_p).or_else(|| has_sensitive_component(&candidate))
        {
            return Err(format!(
                "refusing to upload sensitive entry_bin '{}' (matched '{bad}')",
                candidate.display()
            ));
        }
        if !candidate.exists() {
            return Err(format!(
                "--entry-bin `{name}={path_str}` file does not exist (checked '{}')",
                candidate.display()
            ));
        }
        if !candidate.is_file() {
            return Err(format!(
                "--entry-bin `{name}={path_str}` is not a regular file: '{}'",
                candidate.display()
            ));
        }
        let abs = fs::canonicalize(&candidate).map_err(|e| {
            format!("failed to canonicalize entry_bin '{}': {e}", candidate.display())
        })?;
        if let Some(bad) = has_sensitive_component(&abs) {
            return Err(format!(
                "refusing to upload sensitive entry_bin '{}' (resolved to '{}', matched '{bad}')",
                candidate.display(),
                abs.display()
            ));
        }
        let kind =
            if abs.extension().and_then(|e| e.to_str()) == Some("wasm") { "wasm" } else { "file" };
        disk_files.insert(abs.clone(), kind);
        remapped_entry_bins.push((name.clone(), abs));
    }

    let mut anchor_paths: Vec<PathBuf> = disk_files.keys().cloned().collect();
    anchor_paths.extend(bundle_dirs.iter().cloned());
    anchor_paths.push(abs_project);
    if let Some(r) = root {
        anchor_paths.push(canonical_or_abs(r)?);
    }
    let base_dir = common_ancestor_dir(&anchor_paths)?;

    let has_spock_toml = synthetic_spock_toml.as_ref().is_some_and(|p| disk_files.contains_key(p));

    let mut artifacts: Vec<LocalArtifact> = disk_files
        .into_iter()
        .map(|(disk_path, kind)| {
            let rel_path = relative_slash_path(&base_dir, &disk_path)?;
            Ok(LocalArtifact { rel_path, disk_path, kind, extract: false, bytes: None })
        })
        .collect::<Result<_, String>>()?;

    if let Some(synth_path) = synthetic_spock_toml
        && !has_spock_toml
    {
        let rel_path = relative_slash_path(&base_dir, &synth_path)?;
        artifacts.push(LocalArtifact {
            rel_path,
            disk_path: synth_path,
            kind: "file",
            extract: false,
            bytes: Some(Vec::new()),
        });
    }

    // Pack any referenced directories into a single deterministic POSIX ustar tar archive.
    if !bundle_dirs.is_empty() {
        let tar_bytes = build_directories_tar(&base_dir, &bundle_dirs)?;
        if !tar_bytes.is_empty() {
            artifacts.push(LocalArtifact {
                rel_path: ".".to_owned(),
                disk_path: base_dir.clone(),
                kind: "tar",
                extract: true,
                bytes: Some(tar_bytes),
            });
        }
    }

    let remote_entry_bins: Vec<String> = remapped_entry_bins
        .into_iter()
        .map(|(name, abs)| {
            let rel = relative_slash_path(&base_dir, &abs)?;
            Ok(format!("{name}={rel}"))
        })
        .collect::<Result<_, String>>()?;

    let remote_spec = relative_slash_path(&base_dir, &abs_spec)?;
    let remote_root = match root {
        Some(r) => Some(relative_slash_path(&base_dir, &canonical_or_abs(r)?)?),
        None => None,
    };

    Ok(CollectedTestArtifacts { artifacts, remote_spec, remote_root, remote_entry_bins })
}

fn format_bytes(n: usize) -> String {
    if n >= 1024 * 1024 {
        format!("{:.1} MiB", n as f64 / (1024.0 * 1024.0))
    } else if n >= 1024 {
        format!("{:.1} KiB", n as f64 / 1024.0)
    } else {
        format!("{n} B")
    }
}

fn is_sensitive_entry(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    matches!(
        lower.as_str(),
        ".aws"
            | ".ssh"
            | ".env"
            | ".envrc"
            | ".npmrc"
            | ".pypirc"
            | ".netrc"
            | ".git-credentials"
            | ".kube"
            | ".docker"
            | ".gnupg"
            | ".pgpass"
            | "credentials.json"
            | "cloud.json"
            | "mesh.json"
    ) || lower.starts_with(".env.")
        || lower.starts_with("id_rsa")
        || lower.starts_with("id_ed25519")
        || lower.starts_with("id_ecdsa")
        || lower.starts_with("id_dsa")
        || (lower.starts_with("service-account") && lower.ends_with(".json"))
        || lower.ends_with(".pem")
        || lower.ends_with(".key")
        || lower.ends_with(".p8")
        || lower.ends_with(".p12")
        || lower.ends_with(".pfx")
        || lower.ends_with(".jks")
}

/// Inspect EVERY path component (e.g. `.ssh/config`, `foo/.aws/credentials`, `keys/service-account-prod.json`).
fn has_sensitive_component(path: &Path) -> Option<String> {
    for comp in path.components() {
        if let Component::Normal(os) = comp {
            let s = os.to_string_lossy();
            if is_sensitive_entry(&s) {
                return Some(s.into_owned());
            }
        }
    }
    None
}

fn should_skip_bundle_entry(name: &str) -> bool {
    is_sensitive_entry(name)
        || matches!(
            name,
            ".git"
                | ".hg"
                | ".svn"
                | "target"
                | "__pycache__"
                | ".DS_Store"
                | ".venv"
                | "venv"
                | "node_modules"
                | ".cache"
        )
}

/// Pack one or more directories into a deterministic POSIX ustar `.tar` archive relative to `base_dir`
/// (sorted paths, zeroed timestamps/uid/gid for content-addressed R2 deduplication; skips secrets/VCS/symlinks).
fn build_directories_tar(base_dir: &Path, dirs: &[PathBuf]) -> Result<Vec<u8>, String> {
    build_directories_tar_with_limit(base_dir, dirs, MAX_BUNDLE_BYTES)
}

fn build_directories_tar_with_limit(
    base_dir: &Path,
    dirs: &[PathBuf],
    max_bytes: usize,
) -> Result<Vec<u8>, String> {
    let canonical_base = canonical_or_abs(base_dir)?;
    let mut files: BTreeMap<String, PathBuf> = BTreeMap::new();
    let mut stack: Vec<(PathBuf, PathBuf)> = Vec::with_capacity(dirs.len());
    for d in dirs {
        let dir_root = canonical_or_abs(d)?;
        stack.push((dir_root, d.clone()));
    }
    while let Some((dir_root, dir)) = stack.pop() {
        let entries = fs::read_dir(&dir)
            .map_err(|e| format!("failed reading bundle directory {}: {e}", dir.display()))?;
        for entry in entries {
            let entry = entry.map_err(|e| format!("read_dir entry error: {e}"))?;
            let path = entry.path();
            let name = entry.file_name();
            let name_str = name.to_string_lossy();
            if should_skip_bundle_entry(&name_str) {
                continue;
            }
            let ft = entry
                .file_type()
                .map_err(|e| format!("file_type error on {}: {e}", path.display()))?;
            if ft.is_symlink() {
                // Reject symlinks escaping the bundled directory (or workspace root); skip in-tree symlinks cleanly.
                if let Ok(target) = fs::canonicalize(&path)
                    && (!target.starts_with(&dir_root) || !target.starts_with(&canonical_base))
                {
                    return Err(format!(
                        "refusing symlink '{}' escaping bundle root '{}'",
                        path.display(),
                        dir_root.display()
                    ));
                }
                continue;
            }
            if ft.is_dir() {
                stack.push((dir_root.clone(), path));
            } else if ft.is_file() {
                let rel = relative_slash_path(base_dir, &path)?;
                files.insert(rel, path);
            }
        }
    }

    if files.is_empty() {
        return Ok(Vec::new());
    }

    let mut out = Vec::new();
    for (rel, disk_path) in files {
        let meta = fs::metadata(&disk_path)
            .map_err(|e| format!("failed stat bundled file {}: {e}", disk_path.display()))?;
        if out.len().saturating_add(meta.len() as usize).saturating_add(2048) > max_bytes {
            return Err(format!(
                "bundle exceeds max size ({}); narrow --vfs-dir / --bundle paths",
                format_bytes(max_bytes)
            ));
        }
        let data = fs::read(&disk_path)
            .map_err(|e| format!("failed reading bundled file {}: {e}", disk_path.display()))?;
        append_tar_file(&mut out, &rel, &data)?;
        if out.len().saturating_add(1024) > max_bytes {
            return Err(format!(
                "bundle exceeds max size ({}); narrow --vfs-dir / --bundle paths",
                format_bytes(max_bytes)
            ));
        }
    }
    // End-of-archive: two 512-byte zero blocks.
    out.resize(out.len() + 1024, 0);
    Ok(out)
}

fn append_tar_file(out: &mut Vec<u8>, rel_path: &str, data: &[u8]) -> Result<(), String> {
    // Emit PAX extended header ('x') if path > 100 bytes.
    let path_bytes = rel_path.as_bytes();
    if path_bytes.len() > 100 {
        let mut rec = format!(" path={rel_path}\n");
        let len = rec.len() + 1;
        let digits = len.to_string().len();
        let total_len = rec.len() + digits;
        let final_len =
            if total_len.to_string().len() > digits { total_len + 1 } else { total_len };
        rec = format!("{final_len}{rec}");
        write_ustar_header(out, "PaxHeaders/path", b'x', rec.len() as u64)?;
        out.extend_from_slice(rec.as_bytes());
        let pad = (512 - (rec.len() % 512)) % 512;
        out.resize(out.len() + pad, 0);
    }

    let short_name = if path_bytes.len() > 100 {
        let mut start = rel_path.len().saturating_sub(99);
        while start < rel_path.len() && !rel_path.is_char_boundary(start) {
            start += 1;
        }
        &rel_path[start..]
    } else {
        rel_path
    };
    write_ustar_header(out, short_name, b'0', data.len() as u64)?;
    out.extend_from_slice(data);
    let pad = (512 - (data.len() % 512)) % 512;
    out.resize(out.len() + pad, 0);
    Ok(())
}

fn write_ustar_header(
    out: &mut Vec<u8>,
    name: &str,
    typeflag: u8,
    size: u64,
) -> Result<(), String> {
    let mut header = [0u8; 512];
    let nb = name.as_bytes();
    let nlen = nb.len().min(100);
    header[..nlen].copy_from_slice(&nb[..nlen]);
    header[100..108].copy_from_slice(b"0000644\0");
    header[108..116].copy_from_slice(b"0000000\0");
    header[116..124].copy_from_slice(b"0000000\0");
    let size_oct = format!("{size:011o}\0");
    if size_oct.len() != 12 {
        return Err(format!("file too large for ustar tar: {size} bytes"));
    }
    header[124..136].copy_from_slice(size_oct.as_bytes());
    header[136..148].copy_from_slice(b"00000000000\0");
    header[148..156].fill(b' ');
    header[156] = typeflag;
    header[257..263].copy_from_slice(b"ustar\0");
    header[263..265].copy_from_slice(b"00");
    let checksum: u32 = header.iter().map(|&b| u32::from(b)).sum();
    let ck_str = format!("{checksum:06o}\0 ");
    header[148..156].copy_from_slice(ck_str.as_bytes());
    out.extend_from_slice(&header);
    Ok(())
}

fn canonical_or_abs(path: &Path) -> Result<PathBuf, String> {
    if let Ok(c) = fs::canonicalize(path) {
        return Ok(c);
    }
    let abs = if path.is_absolute() {
        path.to_path_buf()
    } else {
        std::env::current_dir().map_err(|e| format!("failed to read cwd: {e}"))?.join(path)
    };
    Ok(clean_lexical(&abs))
}

fn clean_lexical(path: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for comp in path.components() {
        match comp {
            Component::CurDir => {}
            Component::ParentDir => {
                out.pop();
            }
            other => out.push(other),
        }
    }
    out
}

fn common_ancestor_dir(paths: &[PathBuf]) -> Result<PathBuf, String> {
    let first = paths.first().ok_or("no paths to anchor")?;
    let mut prefix: Vec<Component<'_>> = if first.is_dir() {
        first.components().collect()
    } else {
        first.parent().unwrap_or(first).components().collect()
    };

    for p in &paths[1..] {
        let dir = if p.is_dir() { p.as_path() } else { p.parent().unwrap_or(p) };
        let comps: Vec<Component<'_>> = dir.components().collect();
        let common = prefix.iter().zip(&comps).take_while(|(a, b)| a == b).count();
        prefix.truncate(common);
    }

    if prefix.is_empty() {
        return Err("could not compute common workspace directory for cloud upload".into());
    }
    let mut out = PathBuf::new();
    for comp in prefix {
        out.push(comp);
    }
    Ok(out)
}

fn relative_slash_path(base: &Path, target: &Path) -> Result<String, String> {
    let rel = target.strip_prefix(base).map_err(|_| {
        format!("path {} is outside workspace root {}", target.display(), base.display())
    })?;
    if rel.as_os_str().is_empty() {
        return Ok(".".into());
    }
    let mut parts = Vec::new();
    for comp in rel.components() {
        match comp {
            Component::Normal(s) => parts.push(s.to_string_lossy().into_owned()),
            Component::CurDir => {}
            _ => return Err(format!("unsafe relative path {}", rel.display())),
        }
    }
    Ok(parts.join("/"))
}

// ---------------------------------------------------------------------------
// Cloud dispatch entry points for `spock check` and `spock prove`
// ---------------------------------------------------------------------------

pub(crate) struct CloudCheckOptions<'a> {
    pub(crate) max_distinct: Option<u64>,
    pub(crate) max_seconds: Option<u64>,
    pub(crate) max_memory: Option<String>,
    pub(crate) symbolic: bool,
    pub(crate) depth: usize,
    pub(crate) solver: &'a str,
    pub(crate) timeout: u64,
    pub(crate) dump_smt: bool,
    pub(crate) no_coi: bool,
    pub(crate) no_por: bool,
    pub(crate) exact: bool,
    pub(crate) auto_symmetry: bool,
}

pub(crate) fn execute_check(
    cfg: &CloudConfig,
    suite: &crate::suite::SuiteArgs,
    opts: CloudCheckOptions<'_>,
) -> ExitCode {
    let collected = match collect_suite_artifacts(&suite.paths, suite.root.as_deref()) {
        Ok(v) => v,
        Err(e) => {
            emit_error(suite.json, &e);
            return ExitCode::from(SPEC_ERROR);
        }
    };
    let mut client = CloudClient::new(cfg).with_quiet_json(suite.json);
    let files = match client.sync_artifacts(&collected.artifacts) {
        Ok(f) => f,
        Err(e) => {
            emit_error(suite.json, &e);
            return ExitCode::from(SPEC_ERROR);
        }
    };
    let req = CloudCheckRequest {
        files,
        paths: collected.remote_paths,
        model: suite.model.clone(),
        filter: suite.filter.clone(),
        root: collected.remote_root,
        json: suite.json,
        quiet: suite.quiet,
        ignore_expect: suite.ignore_expect,
        no_cache: suite.no_cache,
        workers: suite.workers,
        max_distinct: opts.max_distinct,
        max_seconds: opts.max_seconds,
        max_memory: opts.max_memory,
        symbolic: opts.symbolic,
        depth: opts.depth,
        solver: opts.solver.to_owned(),
        timeout: opts.timeout,
        dump_smt: opts.dump_smt,
        no_coi: opts.no_coi,
        no_por: opts.no_por,
        exact: opts.exact,
        auto_symmetry: opts.auto_symmetry,
    };
    match client.run_check(&req) {
        Ok(resp) => emit_command_response(resp),
        Err(e) => {
            emit_error(suite.json, &e);
            ExitCode::from(SPEC_ERROR)
        }
    }
}

pub(crate) fn execute_prove(
    cfg: &CloudConfig,
    suite: &crate::suite::SuiteArgs,
    solver: &str,
    timeout: u64,
    no_vacuity: bool,
    dump_smt: bool,
    triage_depth: usize,
) -> ExitCode {
    let collected = match collect_suite_artifacts(&suite.paths, suite.root.as_deref()) {
        Ok(v) => v,
        Err(e) => {
            emit_error(suite.json, &e);
            return ExitCode::from(SPEC_ERROR);
        }
    };
    let mut client = CloudClient::new(cfg).with_quiet_json(suite.json);
    let files = match client.sync_artifacts(&collected.artifacts) {
        Ok(f) => f,
        Err(e) => {
            emit_error(suite.json, &e);
            return ExitCode::from(SPEC_ERROR);
        }
    };
    let req = CloudProveRequest {
        files,
        paths: collected.remote_paths,
        model: suite.model.clone(),
        filter: suite.filter.clone(),
        root: collected.remote_root,
        json: suite.json,
        quiet: suite.quiet,
        ignore_expect: suite.ignore_expect,
        no_cache: suite.no_cache,
        workers: suite.workers,
        solver: solver.to_owned(),
        timeout,
        no_vacuity,
        dump_smt,
        triage_depth,
    };
    match client.run_prove(&req) {
        Ok(resp) => emit_command_response(resp),
        Err(e) => {
            emit_error(suite.json, &e);
            ExitCode::from(SPEC_ERROR)
        }
    }
}

fn emit_command_response(resp: CommandRunResponse) -> ExitCode {
    if !resp.stdout.is_empty() {
        print!("{}", resp.stdout);
    }
    if !resp.stderr.is_empty() {
        eprint!("{}", resp.stderr);
    }
    let code = u8::try_from(resp.exit_code).unwrap_or(1);
    ExitCode::from(code)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cloud_login_defaults_to_spocklang_and_accepts_legacy_endpoint() {
        use clap::Parser;

        #[derive(Parser)]
        struct CloudCli {
            #[command(flatten)]
            args: CloudArgs,
        }

        let cli = CloudCli::try_parse_from(["cloud", "login"]).unwrap();
        let CloudCommand::Login { url, .. } = cli.args.command else {
            panic!("expected cloud login");
        };
        assert_eq!(url, "https://cloud.spocklang.dev");
        assert_eq!(normalize_endpoint(&url).unwrap(), url);

        let legacy = "https://spock-cloud.leostera.dev";
        let cli = CloudCli::try_parse_from(["cloud", "login", legacy]).unwrap();
        let CloudCommand::Login { url, .. } = cli.args.command else {
            panic!("expected cloud login");
        };
        assert_eq!(normalize_endpoint(&url).unwrap(), legacy);
    }

    #[test]
    fn bundle_tar_filters_secrets_and_is_deterministic() {
        let tmp = tempfile::tempdir().expect("tempdir");
        let root = tmp.path();
        let vfs = root.join("vfs");
        fs::create_dir_all(vfs.join(".git")).unwrap();
        fs::create_dir_all(vfs.join(".aws")).unwrap();
        fs::create_dir_all(vfs.join(".ssh")).unwrap();
        fs::create_dir_all(vfs.join("lib")).unwrap();

        fs::write(vfs.join("app.py"), b"print('ok')\n").unwrap();
        fs::write(vfs.join("lib/helper.py"), b"x = 1\n").unwrap();
        fs::write(vfs.join(".git/config"), b"secret-git").unwrap();
        fs::write(vfs.join(".env"), b"API_KEY=123").unwrap();
        fs::write(vfs.join(".env.prod"), b"API_KEY=456").unwrap();
        fs::write(vfs.join("cert.pem"), b"PEM").unwrap();
        fs::write(vfs.join("tls.key"), b"KEY").unwrap();
        fs::write(vfs.join("id_rsa"), b"SSHKEY").unwrap();
        fs::write(vfs.join(".aws/credentials"), b"AWS").unwrap();
        fs::write(vfs.join(".ssh/id_ed25519"), b"ED").unwrap();

        let t1 = build_directories_tar(root, std::slice::from_ref(&vfs)).expect("tar 1");
        let t2 = build_directories_tar(root, std::slice::from_ref(&vfs)).expect("tar 2");
        assert_eq!(t1, t2, "tar archive must be byte-for-byte deterministic");

        let text = String::from_utf8_lossy(&t1);
        assert!(text.contains("vfs/app.py"));
        assert!(text.contains("vfs/lib/helper.py"));
        for forbidden in [
            ".git",
            ".env",
            "API_KEY",
            "cert.pem",
            "tls.key",
            "id_rsa",
            "credentials",
            "id_ed25519",
        ] {
            assert!(!text.contains(forbidden), "bundle must not contain {forbidden}");
        }
    }

    #[test]
    fn bundle_tar_enforces_max_size_and_rejects_escaping_symlink() {
        let tmp = tempfile::tempdir().expect("tempdir");
        let root = tmp.path().join("proj");
        let vfs = root.join("vfs");
        fs::create_dir_all(&vfs).unwrap();
        fs::write(vfs.join("big.bin"), vec![0x42u8; 4096]).unwrap();

        let err = build_directories_tar_with_limit(&root, std::slice::from_ref(&vfs), 2048)
            .expect_err("must reject bundle exceeding max_bytes");
        assert!(err.contains("bundle exceeds max size"), "unexpected err: {err}");

        #[cfg(unix)]
        {
            let outside = tmp.path().join("outside.txt");
            fs::write(&outside, b"secret").unwrap();
            std::os::unix::fs::symlink(&outside, vfs.join("escape.txt")).unwrap();
            let err = build_directories_tar(&root, std::slice::from_ref(&vfs))
                .expect_err("must reject symlink escaping bundle root");
            assert!(err.contains("escaping bundle root"), "unexpected err: {err}");
        }
    }

    #[test]
    fn multi_component_sensitive_paths_are_rejected() {
        for bad in [
            ".ssh/config",
            "nested/.aws/credentials",
            "cfg/.npmrc",
            "cfg/.pypirc",
            "home/.netrc",
            ".git-credentials",
            "certs/auth.p8",
            "certs/keystore.jks",
            "gcp/credentials.json",
            "gcp/service-account-prod.json",
            "sub/.env.staging",
        ] {
            assert!(
                has_sensitive_component(Path::new(bad)).is_some(),
                "expected sensitive path rejection for {bad}"
            );
        }
        assert!(has_sensitive_component(Path::new("vfs/lib/app.py")).is_none());
        assert!(has_sensitive_component(Path::new("usr/local/bin/ruby")).is_none());
    }

    #[test]
    fn verification_url_validation_enforces_exact_origin_and_blocks_injection() {
        assert!(
            validate_verification_url(
                "https://cloud.spocklang.dev/cli/login?code=ABCD-1234",
                "https://cloud.spocklang.dev",
            )
            .is_ok()
        );
        assert!(
            validate_verification_url(
                "https://spock-cloud.leostera.dev/cli/login?code=ABCD-1234",
                "https://spock-cloud.leostera.dev",
            )
            .is_ok()
        );
        assert!(
            validate_verification_url(
                "http://127.0.0.1:8787/cli/login?code=1234",
                "http://127.0.0.1:8787",
            )
            .is_ok()
        );
        for bad in [
            "https://evil.example.com/cli/login?code=1234",
            "http://spock-cloud.leostera.dev/cli/login?code=1234",
            "https://spock-cloud.leostera.dev:8443/cli/login?code=1234",
            "https://spock-cloud.leostera.dev@evil.com/cli/login",
            "-flag",
            "https://spock-cloud.leostera.dev/cli/login?code=1&whoami",
            "https://spock-cloud.leostera.dev/cli/login?code=1;id",
            "https://spock-cloud.leostera.dev/cli/login?code=1 $(id)",
            "https://spock-cloud.leostera.dev/cli/login\nfoo",
        ] {
            assert!(
                validate_verification_url(bad, "https://spock-cloud.leostera.dev").is_err(),
                "expected rejection for verification_url `{bad}`"
            );
        }
        assert!(
            validate_verification_url("http://example.com/cli/login?code=1", "http://example.com",)
                .is_err(),
            "non-loopback http:// verification_url must be rejected"
        );
    }

    #[test]
    fn validate_path_id_rejects_traversal_and_encodes_safely() {
        assert_eq!(validate_path_id("job_id", "node-1-42").unwrap(), "node-1-42");
        assert_eq!(validate_path_id("finding_id", "f+1").unwrap(), "f%2B1");
        for bad in ["", ".", "..", "../etc", "a/b", "a\\b", "id?x=1", "id#frag", "bad id", "a\nb"] {
            assert!(validate_path_id("id", bad).is_err(), "expected rejection for `{bad}`");
        }
    }

    #[test]
    fn append_tar_file_handles_long_multibyte_utf8_paths_without_panicking() {
        // Construct a >100 byte path whose (len - 99) byte offset lands inside a 4-byte emoji.
        let path = format!("a/{}/🦀🦀🦀.txt", "é".repeat(60));
        assert!(path.len() > 100);
        let mut out = Vec::new();
        append_tar_file(&mut out, &path, b"hello").expect("append_tar_file must not panic");
        assert!(out.len() >= 1024);
    }

    #[cfg(unix)]
    #[test]
    fn collect_test_artifacts_rejects_out_of_root_and_sensitive_symlinks() {
        let tmp = tempfile::tempdir().unwrap();
        let proj = tmp.path().join("proj");
        fs::create_dir_all(&proj).unwrap();
        let spec = proj.join("a.spock");
        fs::write(&spec, "struct S { x: Int }\n").unwrap();

        let outside = tmp.path().join("outside.js");
        fs::write(&outside, "console.log(1);\n").unwrap();
        std::os::unix::fs::symlink(&outside, proj.join("sim.js")).unwrap();

        let err = collect_test_artifacts(
            &spec,
            &proj,
            "sim.js",
            "js",
            &[],
            &[],
            &std::collections::HashMap::new(),
            None,
        )
        .err()
        .expect("out-of-root symlink entry must be rejected");
        assert!(err.contains("out-of-root symlink"), "unexpected err: {err}");

        // In-root symlink pointing to a sensitive file (e.g. `.env`) must also be rejected!
        fs::write(proj.join(".env"), "SECRET=1\n").unwrap();
        std::os::unix::fs::symlink(proj.join(".env"), proj.join("harmless.js")).unwrap();
        let err2 = collect_test_artifacts(
            &spec,
            &proj,
            "harmless.js",
            "js",
            &[],
            &[],
            &std::collections::HashMap::new(),
            None,
        )
        .err()
        .expect("symlink to sensitive file must be rejected");
        assert!(err2.contains("sensitive path"), "unexpected err: {err2}");
    }

    #[test]
    fn parse_nodes_response_supports_cloud_api_nodes_schema() {
        let val = serde_json::json!({
            "nodes": [{
                "nodeId": "studio-1",
                "name": "Mac Studio",
                "os": "macos",
                "arch": "aarch64",
                "slots": 8,
                "sandbox": "docker",
                "version": "0.18.0",
                "busyCount": 2,
                "lastSeenAt": 1700000000000u64,
                "tags": ["arm64"]
            }]
        });
        let peers = parse_nodes_response(&val);
        assert_eq!(peers.len(), 1);
        assert_eq!(peers[0].node_id, "studio-1");
        assert_eq!(peers[0].telemetry.slots, 8);
        assert_eq!(peers[0].telemetry.active_jobs, 2);
        assert_eq!(peers[0].free_slots(), 6);
        assert_eq!(peers[0].capabilities.spock_version, "0.18.0");
    }

    #[test]
    fn r3_brg_02_collect_test_artifacts_blocks_out_of_root_and_parent_symlinks() {
        let tmp = tempfile::tempdir().unwrap();
        let proj = tmp.path().join("proj");
        fs::create_dir_all(&proj).unwrap();
        let spec = proj.join("a.spock");
        fs::write(&spec, "struct S { x: Int }\n").unwrap();

        let outside_dir = tmp.path().join("outside");
        fs::create_dir_all(&outside_dir).unwrap();
        let outside_file = outside_dir.join("secret.js");
        fs::write(&outside_file, "console.log('secret');\n").unwrap();

        // 1. Direct `../` traversal in `entry` must be rejected.
        let err = collect_test_artifacts(
            &spec,
            &proj,
            "../outside/secret.js",
            "js",
            &[],
            &[],
            &HashMap::new(),
            None,
        )
        .err()
        .expect("traversal entry must be rejected");
        assert!(err.contains("out-of-root"), "unexpected err: {err}");

        // 2. Absolute path in `entry` outside project must be rejected.
        let err = collect_test_artifacts(
            &spec,
            &proj,
            &outside_file.to_string_lossy(),
            "js",
            &[],
            &[],
            &HashMap::new(),
            None,
        )
        .err()
        .expect("absolute out-of-root entry must be rejected");
        assert!(err.contains("out-of-root"), "unexpected err: {err}");

        // 3. Out-of-root paths in `test_args` (`--vfs-dir`, `--vfs-mount`, bare arg) must be rejected.
        for bad_args in [
            vec![format!("--vfs-dir={}", outside_dir.display())],
            vec!["--vfs-dir".to_owned(), "../outside".to_owned()],
            vec![format!("--vfs-mount={}:/mnt", outside_dir.display())],
            vec!["--vfs-mount".to_owned(), "../outside:/mnt".to_owned()],
            vec![outside_file.to_string_lossy().into_owned()],
        ] {
            let err = collect_test_artifacts(
                &spec,
                &proj,
                "missing_entry",
                "js",
                &bad_args,
                &[],
                &HashMap::new(),
                None,
            )
            .err()
            .unwrap_or_else(|| panic!("expected rejection for test_args={bad_args:?}"));
            assert!(err.contains("out-of-root"), "unexpected err for {bad_args:?}: {err}");
        }

        // 4. Parent-directory symlink (`proj/sub -> outside`) where leaf is a regular file must be rejected!
        #[cfg(unix)]
        {
            std::os::unix::fs::symlink(&outside_dir, proj.join("sub")).unwrap();
            let err = collect_test_artifacts(
                &spec,
                &proj,
                "sub/secret.js",
                "js",
                &[],
                &[],
                &HashMap::new(),
                None,
            )
            .err()
            .expect("parent-dir symlink escape must be rejected");
            assert!(err.contains("out-of-root"), "unexpected err: {err}");
        }

        // 5. Explicit CLI `--bundle` and `--entry-bin` ARE allowed out-of-root for non-sensitive files...
        let ok = collect_test_artifacts(
            &spec,
            &proj,
            "mybin",
            "exec",
            &[],
            std::slice::from_ref(&outside_file),
            &HashMap::from([("mybin".to_owned(), outside_file.to_string_lossy().into_owned())]),
            None,
        )
        .expect("explicit CLI --bundle and --entry-bin out-of-root must be allowed");
        assert!(ok.remote_entry_bins.iter().any(|s| s.starts_with("mybin=")));

        // 6. ...but explicit CLI `--bundle` and `--entry-bin` STILL reject sensitive components!
        let sens = outside_dir.join("cloud.json");
        fs::write(&sens, "{}").unwrap();
        let err = collect_test_artifacts(
            &spec,
            &proj,
            "mybin",
            "exec",
            &[],
            std::slice::from_ref(&sens),
            &HashMap::new(),
            None,
        )
        .err()
        .expect("sensitive --bundle must be rejected");
        assert!(err.contains("sensitive"), "unexpected err: {err}");

        let err = collect_test_artifacts(
            &spec,
            &proj,
            "mybin",
            "exec",
            &[],
            &[],
            &HashMap::from([("mybin".to_owned(), sens.to_string_lossy().into_owned())]),
            None,
        )
        .err()
        .expect("sensitive --entry-bin must be rejected");
        assert!(err.contains("sensitive"), "unexpected err: {err}");
    }

    #[test]
    fn r3_brg_02_sensitive_entries_and_bundle_skip_list_expanded() {
        for bad in [
            "cloud.json",
            "dir/mesh.json",
            ".kube/config",
            ".docker/config.json",
            ".gnupg/secring.gpg",
            ".pgpass",
            "proj/.envrc",
            "keys/id_ecdsa",
            "keys/id_ecdsa.pub",
            "keys/id_dsa",
        ] {
            assert!(
                has_sensitive_component(Path::new(bad)).is_some(),
                "expected sensitive component match for `{bad}`"
            );
        }
        for skipped in ["node_modules", "venv", ".venv", "cloud.json", "mesh.json", ".kube"] {
            assert!(should_skip_bundle_entry(skipped), "expected bundle skip for `{skipped}`");
        }

        let tmp = tempfile::tempdir().unwrap();
        let vfs = tmp.path().join("vfs");
        fs::create_dir_all(vfs.join("node_modules/pkg")).unwrap();
        fs::create_dir_all(vfs.join("venv/lib")).unwrap();
        fs::create_dir_all(vfs.join(".venv/lib")).unwrap();
        fs::create_dir_all(vfs.join(".kube")).unwrap();
        fs::create_dir_all(vfs.join(".docker")).unwrap();
        fs::create_dir_all(vfs.join(".gnupg")).unwrap();
        fs::write(vfs.join("ok.txt"), b"ok").unwrap();
        fs::write(vfs.join("cloud.json"), b"tok1").unwrap();
        fs::write(vfs.join("mesh.json"), b"tok2").unwrap();
        fs::write(vfs.join(".pgpass"), b"pg").unwrap();
        fs::write(vfs.join(".envrc"), b"envrc").unwrap();
        fs::write(vfs.join("id_ecdsa"), b"ecdsa").unwrap();
        fs::write(vfs.join("id_dsa"), b"dsa").unwrap();
        fs::write(vfs.join("node_modules/pkg/index.js"), b"nm").unwrap();
        fs::write(vfs.join("venv/lib/a.py"), b"venv").unwrap();
        fs::write(vfs.join(".venv/lib/b.py"), b"dotvenv").unwrap();
        fs::write(vfs.join(".kube/config"), b"kube").unwrap();
        fs::write(vfs.join(".docker/config.json"), b"docker").unwrap();
        fs::write(vfs.join(".gnupg/trustdb.gpg"), b"gnupg").unwrap();

        let tar = build_directories_tar(tmp.path(), std::slice::from_ref(&vfs)).unwrap();
        let text = String::from_utf8_lossy(&tar);
        assert!(text.contains("vfs/ok.txt"));
        for forbidden in [
            "cloud.json",
            "mesh.json",
            ".pgpass",
            ".envrc",
            "id_ecdsa",
            "id_dsa",
            "node_modules",
            "venv",
            ".kube",
            ".docker",
            ".gnupg",
        ] {
            assert!(!text.contains(forbidden), "tar bundle must skip `{forbidden}`");
        }
    }

    #[cfg(unix)]
    #[test]
    fn r3_brg_02_collect_suite_artifacts_rejects_escaping_symlinks_and_sensitive_files() {
        let tmp = tempfile::tempdir().unwrap();
        let proj = tmp.path().join("proj");
        let spec_dir = proj.join("spec");
        fs::create_dir_all(&spec_dir).unwrap();
        fs::write(spec_dir.join("good.spock"), "struct S { x: Int }\n").unwrap();

        let outside = tmp.path().join("outside.spock");
        fs::write(&outside, "struct Secret { k: Int }\n").unwrap();

        // Escaping `.spock` symlink inside target dir must be rejected.
        let link = spec_dir.join("escape.spock");
        std::os::unix::fs::symlink(&outside, &link).unwrap();
        let err = collect_suite_artifacts(std::slice::from_ref(&spec_dir), None)
            .err()
            .expect("escaping symlink inside suite dir must be rejected");
        assert!(err.contains("out-of-root symlink"), "unexpected err: {err}");

        // Explicit symlink path escaping its parent must also be rejected.
        let err2 = collect_suite_artifacts(std::slice::from_ref(&link), None)
            .err()
            .expect("explicit escaping symlink must be rejected");
        assert!(err2.contains("out-of-root symlink"), "unexpected err: {err2}");

        fs::remove_file(&link).unwrap();

        // Sensitive `.spock` file inside suite dir must be rejected.
        let sens = spec_dir.join(".env.spock");
        fs::write(&sens, "struct E { x: Int }\n").unwrap();
        let err3 = collect_suite_artifacts(std::slice::from_ref(&spec_dir), None)
            .err()
            .expect("sensitive file inside suite dir must be rejected");
        assert!(err3.contains("sensitive"), "unexpected err: {err3}");
        fs::remove_file(&sens).unwrap();

        // In-root symlink to sibling `.spock` succeeds.
        std::os::unix::fs::symlink("good.spock", spec_dir.join("alias.spock")).unwrap();
        let ok = collect_suite_artifacts(std::slice::from_ref(&spec_dir), None)
            .expect("in-root symlink must succeed");
        assert!(!ok.artifacts.is_empty());
    }

    #[test]
    fn r3_brg_06_snapshot_validation_and_local_preparation() {
        assert!(is_valid_snapshot_id("snap_12345678"));
        assert!(is_valid_snapshot_id("ABCD-efgh_0123456789"));
        for bad in ["short", "", "has/slash123", "has..dots123", "bad space123", &"a".repeat(129)] {
            assert!(!is_valid_snapshot_id(bad), "expected invalid snapshot id: `{bad}`");
        }
        assert!(is_local_snapshot_path("foo.snap"));
        assert!(is_local_snapshot_path("dir/snap_12345678"));
        assert!(is_local_snapshot_path(r"dir\snap_12345678"));
        assert!(!is_local_snapshot_path("snap_12345678"));

        let tmp = tempfile::tempdir().unwrap();
        let snap = tmp.path().join("state.snap");
        fs::write(&snap, b"SPOCKSNAP\x01\x02").unwrap();
        let (bytes, label) = prepare_local_snapshot(&snap).expect("valid local snapshot");
        assert_eq!(bytes, b"SPOCKSNAP\x01\x02");
        assert_eq!(label.as_deref(), Some("state.snap"));

        let missing = tmp.path().join("missing.snap");
        let err = prepare_local_snapshot(&missing).unwrap_err();
        assert!(err.contains("does not exist"), "unexpected err: {err}");

        let sens = tmp.path().join("cloud.json");
        fs::write(&sens, b"{}").unwrap();
        let err = prepare_local_snapshot(&sens).unwrap_err();
        assert!(err.contains("sensitive"), "unexpected err: {err}");
    }

    #[test]
    fn r3_brg_08_entry_bin_errors_explicitly_when_missing() {
        let tmp = tempfile::tempdir().unwrap();
        let proj = tmp.path().join("proj");
        fs::create_dir_all(&proj).unwrap();
        let spec = proj.join("a.spock");
        fs::write(&spec, "struct S { x: Int }\n").unwrap();

        let err = collect_test_artifacts(
            &spec,
            &proj,
            "mybin",
            "exec",
            &[],
            &[],
            &HashMap::from([("mybin".to_owned(), "does_not_exist_bin".to_owned())]),
            None,
        )
        .err()
        .expect("missing --entry-bin must return explicit error");
        assert!(err.contains("does not exist"), "unexpected err: {err}");
    }

    #[test]
    fn r3_brg_11_synthetic_spock_toml_when_subdir_spec_has_no_spock_toml() {
        let tmp = tempfile::tempdir().unwrap();
        let proj = tmp.path().join("proj");
        let models = proj.join("models");
        fs::create_dir_all(&models).unwrap();
        fs::write(proj.join("Cargo.toml"), "[package]\nname = \"demo\"\n").unwrap();
        let spec = models.join("a.spock");
        fs::write(&spec, "struct S { x: Int }\n").unwrap();

        let collected =
            collect_test_artifacts(&spec, &proj, "sim", "exec", &[], &[], &HashMap::new(), None)
                .expect("collect_test_artifacts");
        let toml = collected
            .artifacts
            .iter()
            .find(|a| a.rel_path == "spock.toml")
            .expect("must synthesize empty spock.toml at project root");
        assert_eq!(toml.bytes.as_deref(), Some(&[][..]));

        // When spec sits directly in abs_project without spock.toml, do NOT synthesize one.
        let root_spec = proj.join("root.spock");
        fs::write(&root_spec, "struct S { x: Int }\n").unwrap();
        let root_collected = collect_test_artifacts(
            &root_spec,
            &proj,
            "sim",
            "exec",
            &[],
            &[],
            &HashMap::new(),
            None,
        )
        .expect("collect_test_artifacts at root");
        assert!(
            !root_collected.artifacts.iter().any(|a| a.rel_path == "spock.toml"),
            "must not synthesize spock.toml when spec is already in project root"
        );
    }

    #[test]
    fn r4_c_01_collect_test_artifacts_checks_spec_sensitive_and_symlink_escape() {
        let tmp = tempfile::tempdir().unwrap();
        let proj = tmp.path().join("proj");
        fs::create_dir_all(proj.join("spec")).unwrap();
        fs::create_dir_all(proj.join(".ssh")).unwrap();

        // 1. Sensitive component directly in `spec_path` must be rejected.
        let sens_spec = proj.join(".ssh/a.spock");
        fs::write(&sens_spec, "struct S { x: Int }\n").unwrap();
        let err = collect_test_artifacts(
            &sens_spec,
            &proj,
            "sim",
            "exec",
            &[],
            &[],
            &HashMap::new(),
            None,
        )
        .err()
        .expect("sensitive spec_path must be rejected");
        assert!(err.contains("sensitive path"), "unexpected err: {err}");

        // 2. Symlink `spec_path` escaping its canonical parent must be rejected with out-of-root symlink error.
        #[cfg(unix)]
        {
            let outside = tmp.path().join("outside");
            fs::create_dir_all(&outside).unwrap();
            let outside_spec = outside.join("real.spock");
            fs::write(&outside_spec, "struct S { x: Int }\n").unwrap();
            let link_spec = proj.join("spec/escape.spock");
            std::os::unix::fs::symlink(&outside_spec, &link_spec).unwrap();
            let err = collect_test_artifacts(
                &link_spec,
                &outside,
                "sim",
                "exec",
                &[],
                &[],
                &HashMap::new(),
                None,
            )
            .err()
            .expect("escaping spec symlink must be rejected");
            assert!(err.contains("out-of-root symlink"), "unexpected err: {err}");

            // 3. Symlink `spec_path` resolving to a sensitive file inside parent must also be rejected.
            let secret_in_spec = proj.join("spec/.env");
            fs::write(&secret_in_spec, "SECRET=1\n").unwrap();
            let link_sens = proj.join("spec/harmless.spock");
            std::os::unix::fs::symlink(&secret_in_spec, &link_sens).unwrap();
            let err2 = collect_test_artifacts(
                &link_sens,
                &proj,
                "sim",
                "exec",
                &[],
                &[],
                &HashMap::new(),
                None,
            )
            .err()
            .expect("symlink spec_path to sensitive file must be rejected");
            assert!(err2.contains("sensitive path"), "unexpected err: {err2}");
        }
    }

    #[test]
    fn r4_d_03_collect_test_artifacts_marks_exec_entry_kind() {
        let tmp = tempfile::tempdir().unwrap();
        let proj = tmp.path().join("proj");
        fs::create_dir_all(&proj).unwrap();
        let spec = proj.join("a.spock");
        fs::write(&spec, "struct S { x: Int }\n").unwrap();
        fs::write(proj.join("my_worker"), "#!/bin/sh\necho ok\n").unwrap();
        fs::write(proj.join("app.wasm"), b"\0asm").unwrap();
        fs::write(proj.join("app.js"), "export function run() {}\n").unwrap();

        let exec_col = collect_test_artifacts(
            &spec,
            &proj,
            "my_worker",
            "exec",
            &[],
            &[],
            &HashMap::new(),
            None,
        )
        .unwrap();
        let exec_art = exec_col.artifacts.iter().find(|a| a.rel_path == "my_worker").unwrap();
        assert_eq!(exec_art.kind, "exec");

        let wasm_col = collect_test_artifacts(
            &spec,
            &proj,
            "app.wasm",
            "wasm",
            &[],
            &[],
            &HashMap::new(),
            None,
        )
        .unwrap();
        let wasm_art = wasm_col.artifacts.iter().find(|a| a.rel_path == "app.wasm").unwrap();
        assert_eq!(wasm_art.kind, "wasm");

        let js_col =
            collect_test_artifacts(&spec, &proj, "app.js", "js", &[], &[], &HashMap::new(), None)
                .unwrap();
        let js_art = js_col.artifacts.iter().find(|a| a.rel_path == "app.js").unwrap();
        assert_eq!(js_art.kind, "file");
    }
}
