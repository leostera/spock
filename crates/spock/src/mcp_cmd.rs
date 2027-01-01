//! `spock mcp`: hardened stdio Model Context Protocol server built on the official `rmcp`
//! Rust SDK, backed by the long-lived `spock daemon` (auto-started on connect).
//!
//! Hardening:
//! - Workspace root containment (`--root DIR`, default current working directory): every file
//!   path is canonicalized and verified to remain within the workspace root unless
//!   `--allow-any-path` is explicitly enabled.
//! - Defensive bounds on NDJSON payloads (8 MiB), trace generation counts/steps, session IDs,
//!   and JSON event validation before hitting `spock daemon`.

use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, ExitCode, Stdio},
    sync::Arc,
};

use rmcp::{
    ErrorData as McpError, RoleServer, ServerHandler, ServiceExt as _,
    handler::server::{router::tool::ToolRouter, wrapper::Parameters},
    model::{
        Implementation, ListResourcesResult, PaginatedRequestParams, ReadResourceRequestParams,
        ReadResourceResponse, ReadResourceResult, Resource, ResourceContents, ServerCapabilities,
        ServerConfig,
    },
    schemars,
    service::RequestContext,
    tool, tool_handler, tool_router,
    transport::stdio,
};
use serde::Deserialize;
use serde_json::json;
use spock_cli::daemon::{
    client::Client,
    default_socket_path,
    protocol::{
        CheckParams, CheckResult, ProveParams, ProveResult, SessionChooseParams,
        SessionChooseResult, SessionEvalParams, SessionEvalResult, SessionFinishParams,
        SessionFinishResult, SessionOpenParams, SessionOpenResult, SessionPushParams,
        SessionPushResult, SessionRewindParams, SessionRewindResult, SessionStateParams,
        SessionStateResult, SessionStepParams, SessionStepResult, SessionStepsParams,
        SessionStepsResult, SessionSummary, StatusInfo, TraceCheckParams, TraceCheckResult,
        TraceGenParams, TraceGenResult, ViolationSummary, WatchParams, WatchResult,
    },
};

const SKILL_MD: &str = include_str!("../SKILL.md");

const MAX_INLINE_NDJSON_BYTES: usize = 8 * 1024 * 1024;
const MAX_MCP_GEN_COUNT: usize = 200;
const MAX_MCP_GEN_STEPS: usize = 500;
const MAX_MCP_STEP_LIMIT: usize = 256;

#[derive(clap::Args)]
pub struct McpArgs {
    /// Override the `spock daemon` Unix domain socket path.
    #[arg(long, value_name = "PATH")]
    socket: Option<PathBuf>,

    /// Restrict file access to paths inside DIR [default: current working directory].
    #[arg(long, value_name = "DIR")]
    root: Option<PathBuf>,

    /// Disable workspace root path containment (allow reading any path on disk).
    #[arg(long)]
    allow_any_path: bool,
}

#[derive(Clone)]
struct SpockMcpServer {
    socket: Arc<PathBuf>,
    workspace_root: Option<Arc<PathBuf>>,
    tool_router: ToolRouter<Self>,
}

impl SpockMcpServer {
    fn new(socket: PathBuf, workspace_root: Option<PathBuf>) -> Self {
        Self {
            socket: Arc::new(socket),
            workspace_root: workspace_root.map(Arc::new),
            tool_router: Self::tool_router(),
        }
    }

    fn client(&self) -> Result<Client, String> {
        Client::connect_or_start(Some(&self.socket))
    }

    /// Resolves `raw` relative to the workspace root (if relative) and verifies it stays
    /// contained inside `workspace_root` when containment is enabled.
    fn resolve_path(&self, raw: &str, label: &str) -> Result<PathBuf, String> {
        let trimmed = raw.trim();
        if trimmed.is_empty() {
            return Err(format!("{label} path must not be empty"));
        }
        let candidate = PathBuf::from(trimmed);
        let joined = if candidate.is_absolute() {
            candidate
        } else if let Some(root) = &self.workspace_root {
            root.join(candidate)
        } else {
            candidate
        };
        let canon = fs::canonicalize(&joined)
            .map_err(|e| format!("{label} `{trimmed}` could not be resolved: {e}"))?;
        if let Some(root) = &self.workspace_root
            && !canon.starts_with(root.as_ref())
        {
            return Err(format!(
                "{label} `{trimmed}` escapes workspace root `{}` (pass `--allow-any-path` or `--root` to allow)",
                root.display()
            ));
        }
        Ok(canon)
    }

    fn resolve_opt_path(&self, raw: Option<&str>, label: &str) -> Result<Option<String>, String> {
        match raw {
            None => Ok(None),
            Some(s) => Ok(Some(self.resolve_path(s, label)?.display().to_string())),
        }
    }

    fn reject_output_symlink(target: &Path, label: &str) -> Result<(), String> {
        if let Ok(meta) = fs::symlink_metadata(target)
            && meta.file_type().is_symlink()
        {
            return Err(format!(
                "{label} `{}` is a symlink; refusing to write through symlink",
                target.display()
            ));
        }
        Ok(())
    }

    /// Resolves a writable output file path (which may not exist yet) and verifies its parent
    /// directory remains contained within `workspace_root` when containment is enabled.
    fn resolve_output_path(&self, raw: &str, label: &str) -> Result<PathBuf, String> {
        let trimmed = raw.trim();
        if trimmed.is_empty() {
            return Err(format!("{label} path must not be empty"));
        }
        let candidate = PathBuf::from(trimmed);
        let joined = if candidate.is_absolute() {
            candidate
        } else if let Some(root) = &self.workspace_root {
            root.join(candidate)
        } else {
            candidate
        };
        let file_name = joined
            .file_name()
            .ok_or_else(|| format!("{label} `{trimmed}` must include a file name"))?
            .to_owned();
        let parent =
            joined.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or_else(|| Path::new("."));
        let canon_parent = fs::canonicalize(parent).map_err(|e| {
            format!("{label} parent `{}` could not be resolved: {e}", parent.display())
        })?;
        if let Some(root) = &self.workspace_root
            && !canon_parent.starts_with(root.as_ref())
        {
            return Err(format!(
                "{label} `{trimmed}` escapes workspace root `{}` (pass `--allow-any-path` or `--root` to allow)",
                root.display()
            ));
        }
        let target = canon_parent.join(file_name);
        Self::reject_output_symlink(&target, label)?;
        Ok(target)
    }

    /// Expands a resolved path into canonical `.spock` files using `specs::walk_dir_contained`
    /// and verifies every discovered file remains inside `workspace_root`.
    fn expand_contained_spock_files(
        &self,
        path: PathBuf,
        label: &str,
    ) -> Result<Vec<PathBuf>, String> {
        let Some(ws_root) = &self.workspace_root else {
            return Ok(vec![path]);
        };
        if !path.is_dir() {
            return Ok(vec![path]);
        }
        let mut found = Vec::new();
        crate::specs::walk_dir_contained(&path, &mut found)?;
        let mut verified = Vec::with_capacity(found.len());
        for f in found {
            let canon = fs::canonicalize(&f)
                .map_err(|e| format!("{label} `{}` could not be resolved: {e}", f.display()))?;
            if !canon.starts_with(ws_root.as_ref()) {
                return Err(format!(
                    "{label} `{}` escapes workspace root `{}` (pass `--allow-any-path` or `--root` to allow)",
                    f.display(),
                    ws_root.display()
                ));
            }
            verified.push(canon);
        }
        Ok(verified)
    }

    fn require_session_id(id: &str) -> Result<String, String> {
        let trimmed = id.trim();
        if trimmed.is_empty() || trimmed.len() > 128 {
            return Err(
                "session_id must be a non-empty identifier returned by `spock_session_open`".into(),
            );
        }
        Ok(trimmed.to_owned())
    }
}

#[derive(Debug, Deserialize, schemars::JsonSchema)]
struct EmptyArgs {}

#[derive(Debug, Deserialize, schemars::JsonSchema)]
struct WatchToolArgs {
    /// File or directory path of `.spock` specs to watch and pre-warm in `spock daemon`.
    path: String,
}

#[derive(Debug, Deserialize, schemars::JsonSchema)]
struct LintToolArgs {
    /// Path to a `.spock` file or directory to search recursively. If omitted, discovers
    /// `./spec` inside the workspace root (or `root` if provided).
    spec: Option<String>,
    /// Optional exact model name to lint across selected files.
    model: Option<String>,
    /// Optional substring filter matching `FILE MODEL`.
    filter: Option<String>,
    /// Optional source root directory for `use` imports.
    root: Option<String>,
    /// Optional distinct-state budget for measuring suggested symmetries with vs. without.
    measure: Option<u64>,
    /// Distinct-state budget for state-space lints (`dead-action`, `redundant-guard`,
    /// `dead-arm`). Defaults to 100000 (capped at 1000000).
    #[serde(default)]
    max_distinct: Option<u64>,
    /// If true, skip state-space exploration and report only static IR lints.
    #[serde(default)]
    no_search: bool,
}

#[derive(Debug, Deserialize, schemars::JsonSchema)]
struct CheckToolArgs {
    /// Path to the `.spock` specification file.
    spec: String,
    /// Optional model name (required only if the file declares multiple models).
    model: Option<String>,
    /// Optional source root directory for `use` imports.
    root: Option<String>,
    /// Disable COI/POR state reductions and explore exact unreduced state counts.
    #[serde(default)]
    exact: bool,
    /// Optional state exploration budget cap.
    max_states: Option<u64>,
}

#[derive(Debug, Deserialize, schemars::JsonSchema)]
struct ProveToolArgs {
    /// Path to the `.spock` specification file.
    spec: String,
    /// Optional model name.
    model: Option<String>,
    /// Optional source root directory for `use` imports.
    root: Option<String>,
    /// SMT solver: `"native"` (default), `"z3"`, or `"cvc5"`.
    solver: Option<String>,
    /// Per-obligation timeout in seconds (1..300, default 10).
    timeout_secs: Option<u64>,
}

#[derive(Debug, Deserialize, schemars::JsonSchema)]
struct FmtToolArgs {
    /// Path to the `.spock` specification file to format.
    spec: String,
    /// Write the formatted output back to disk (default false = dry-run returning formatted text).
    #[serde(default)]
    write: bool,
}

#[derive(Debug, Deserialize, schemars::JsonSchema)]
struct TraceCheckToolArgs {
    /// Path to the `.spock` specification file.
    spec: String,
    /// Optional model name.
    model: Option<String>,
    /// Optional source root directory for `use` imports.
    root: Option<String>,
    /// Inline NDJSON trace lines (one JSON object per line). Provide either `ndjson` or `trace_path`.
    ndjson: Option<String>,
    /// Path to a `.ndjson` trace file on disk. Provide either `ndjson` or `trace_path`.
    trace_path: Option<String>,
    /// Require every reachable leaf action to be exercised.
    #[serde(default)]
    require_all_actions: bool,
    /// Require specific action names to be exercised.
    #[serde(default)]
    require_actions: Vec<String>,
    /// Require every `State` field to be observed.
    #[serde(default)]
    require_all_fields: bool,
    /// Require specific `State` field names to be observed.
    #[serde(default)]
    require_fields: Vec<String>,
    /// Fail if pure-stutter steps exceed this limit.
    max_stutters: Option<usize>,
}

#[derive(Debug, Deserialize, schemars::JsonSchema)]
struct TraceGenToolArgs {
    /// Path to the `.spock` specification file.
    spec: String,
    /// Optional model name.
    model: Option<String>,
    /// Optional source root directory for `use` imports.
    root: Option<String>,
    /// Walk strategy: `"coverage"` (default), `"random"`, or `"bfs"`.
    strategy: Option<String>,
    /// Number of traces to generate (1..200, default 5).
    count: Option<usize>,
    /// Max action steps per trace (1..500, default 25).
    steps: Option<usize>,
    /// Deterministic PRNG seed (default 1).
    seed: Option<u64>,
    /// Include `#field` ghost state in generated NDJSON events (default false).
    #[serde(default)]
    include_ghost: bool,
}

#[derive(Debug, Deserialize, schemars::JsonSchema)]
struct SessionOpenToolArgs {
    /// Path to the `.spock` specification file.
    spec: String,
    /// Optional model name.
    model: Option<String>,
    /// Optional source root directory for `use` imports.
    root: Option<String>,
    /// Friendly label for this live session (e.g. `"order-sim-seed-7"`).
    name: Option<String>,
}

#[derive(Debug, Deserialize, schemars::JsonSchema)]
struct TestListToolArgs {
    /// Optional `.spock` file or directory to inspect (defaults to workspace `./spec`).
    path: Option<String>,
    /// Optional substring filter matching `name` or `spec::name`.
    filter: Option<String>,
    /// Optional runtime filter (e.g. `rust`, `js`, `bun`, `beam`, `python`, `exec`).
    runtime: Option<String>,
    /// Optional mode filter (`dst` or `drive`).
    mode: Option<String>,
}

#[derive(Debug, Deserialize, schemars::JsonSchema)]
struct SessionStepsToolArgs {
    /// Session ID returned by `spock_session_open`.
    session_id: String,
    /// Max enabled steps to return (1..256, default 64).
    limit: Option<usize>,
    /// Include the predicted post-step `next_state` for each enabled action (default false).
    #[serde(default)]
    include_next_state: bool,
}

#[derive(Debug, Deserialize, schemars::JsonSchema)]
struct SessionChooseToolArgs {
    /// Session ID returned by `spock_session_open`.
    session_id: String,
    /// Selection strategy: `"coverage"` (default) or `"random"`.
    strategy: Option<String>,
    /// Optional seed mix-in for deterministic choice.
    seed: Option<u64>,
    /// Include the predicted post-step `next_state` (default false).
    #[serde(default)]
    include_next_state: bool,
}

#[derive(Debug, Deserialize, schemars::JsonSchema)]
struct SessionPushToolArgs {
    /// Session ID returned by `spock_session_open`.
    session_id: String,
    /// Single JSON trace event object as a string (e.g. `{"action":"reserve","state":{"free":1,"held":1}}`).
    event_json: String,
}

#[derive(Debug, Deserialize, schemars::JsonSchema)]
struct SessionFinishToolArgs {
    /// Session ID returned by `spock_session_open`.
    session_id: String,
    /// Require every reachable leaf action to be exercised during the session.
    #[serde(default)]
    require_all_actions: bool,
    /// Require every `State` field to be observed during the session.
    #[serde(default)]
    require_all_fields: bool,
    /// Fail if pure-stutter observations exceed this limit.
    max_stutters: Option<usize>,
}

#[derive(Debug, Deserialize, schemars::JsonSchema)]
struct SessionStateToolArgs {
    /// Session ID returned by `spock_session_open`.
    session_id: String,
    /// Include the full step-by-step state history from step 1 to current (default false).
    #[serde(default)]
    include_history: bool,
    /// Include `#ghost` fields in state objects (default false).
    #[serde(default)]
    include_ghost: bool,
}

#[derive(Debug, Deserialize, schemars::JsonSchema)]
struct SessionStepToolArgs {
    /// Session ID returned by `spock_session_open`.
    session_id: String,
    /// Action name (full `State::foo` or suffix `foo`). Omit to initialize (at step 0) or take the first enabled step.
    action: Option<String>,
    /// Optional argument values (JSON) to match when calling a parameterized action.
    #[serde(default)]
    args: Vec<serde_json::Value>,
    /// Disambiguate nondeterministic choices (0-based index among matching enabled steps or initial states; default 0).
    choice: Option<usize>,
    /// Include `#ghost` fields in the returned state (default false).
    #[serde(default)]
    include_ghost: bool,
}

#[derive(Debug, Deserialize, schemars::JsonSchema)]
struct SessionRewindToolArgs {
    /// Session ID returned by `spock_session_open`.
    session_id: String,
    /// Absolute step count to rewind to (`0` = fresh session before init, `1` = back to initial state).
    to_step: Option<usize>,
    /// Relative number of steps to undo when `to_step` is omitted (default `1`).
    steps_back: Option<usize>,
    /// Include `#ghost` fields in the restored state (default false).
    #[serde(default)]
    include_ghost: bool,
}

#[derive(Debug, Deserialize, schemars::JsonSchema)]
struct SessionEvalToolArgs {
    /// Session ID returned by `spock_session_open`.
    session_id: String,
    /// Spock expression or predicate evaluated with `self` bound to the current state (e.g. `self.count > 0` or `self.big + self.small`).
    expr: String,
}

#[derive(Debug, Deserialize, schemars::JsonSchema)]
struct TestRunToolArgs {
    /// Path to a `.spock` file or directory containing `test name { .. }` blocks (defaults to `./spec` or workspace root).
    path: Option<String>,
    /// Filter tests by substring match on name.
    filter: Option<String>,
    /// Filter by runtime (`python`, `js`, `go`, `rust`, `wasm`, `elixir`, `gleam`, `ruby`, `swift`, `jvm`, `dotnet`, `c`, `cpp`, `zig`).
    runtime: Option<String>,
    /// Filter by mode (`dst` or `drive`).
    mode: Option<String>,
    /// Override number of simulation seeds to run.
    seeds: Option<u64>,
    /// Override max steps per seed.
    steps: Option<usize>,
    /// Stop on first failing test.
    #[serde(default)]
    fail_fast: bool,
}

#[derive(Debug, Deserialize, schemars::JsonSchema)]
struct MigrateToolArgs {
    /// Path to input specification (`.tla`, `.qnt`, or `.spock`).
    input: String,
    /// Target format: `"spock"` (from `.tla`/`.qnt`), `"tla"` (from `.spock`), or `"quint"` (from `.spock`). Auto-inferred when omitted.
    to: Option<String>,
    /// Optional `.cfg` file when migrating from `.tla` to `.spock`.
    cfg: Option<String>,
    /// Model name when exporting a multi-model `.spock` file to TLA+ or Quint.
    model: Option<String>,
    /// Optional output path to write the generated specification (dry-run returns source only when omitted).
    output: Option<String>,
    /// Optional `.cfg` output path when exporting `.spock` to TLA+ with `output` set.
    cfg_output: Option<String>,
}

#[derive(Debug, Deserialize, schemars::JsonSchema)]
struct DiffToolArgs {
    /// First spec path (`.spock` or `.tla`). Omit both `a` and `b` for git mode (diff changed specs vs `base`).
    a: Option<String>,
    /// Optional `.cfg` path for side `a` when `a` is a `.tla` file.
    a_cfg: Option<String>,
    /// Second spec path (`.spock` or `.tla`). Required when `a` is provided.
    b: Option<String>,
    /// Optional `.cfg` path for side `b` when `b` is a `.tla` file.
    b_cfg: Option<String>,
    /// Base git revision for git mode (default: `origin/main` if present, else `HEAD`).
    base: Option<String>,
    /// Optional model name filter.
    model: Option<String>,
    /// Maximum distinct states explored per side (default `100_000`).
    max_states: Option<u64>,
    /// Optional maximum BFS depth per side.
    depth: Option<u32>,
    /// Structural diff only (skip behavioural transition-system exploration).
    #[serde(default)]
    structural: bool,
    /// Worker thread budget for parallel exploration (`>= 1`; default: auto per-core).
    workers: Option<usize>,
    /// Bypass the on-disk TLA+/Quint migration cache.
    #[serde(default)]
    no_cache: bool,
}

#[tool_handler(router = self.tool_router)]
impl ServerHandler for SpockMcpServer {
    fn get_info(&self) -> ServerConfig {
        let mut info = ServerConfig::new(
            ServerCapabilities::builder().enable_tools().enable_resources().build(),
        );
        info.server_info = Implementation::new("spock-mcp", env!("CARGO_PKG_VERSION"));
        info.instructions = Some(
            "Spock formal verification, interactive model REPL, and trace-driving MCP server backed by `spock daemon`. \
             Use spock_check for bounded model checking, spock_prove for unbounded SMT proofs, \
             spock_lint for static and state-space model linting, spock_fmt for formatting, \
             spock_test_list / spock_test_run for simulation & drive tests, \
             spock_migrate for bidirectional TLA+/Quint <-> Spock conversion, \
             spock_diff for structural and behavioural semantic diff of specs (pair mode or git mode), \
             spock_trace_check / spock_trace_gen for NDJSON traces, and \
             spock_session_{open,state,step,rewind,eval,steps,choose,push,finish} for interactive \
             model exploration (REPL) and live trace driving. \
             Read `spock://skill` for Spock syntax and workflow guidance."
                .into(),
        );
        info
    }

    async fn list_resources(
        &self,
        _request: Option<PaginatedRequestParams>,
        _context: RequestContext<RoleServer>,
    ) -> Result<ListResourcesResult, McpError> {
        let mut skill = Resource::new("spock://skill", "spock-skill");
        skill.title = Some("Spock Language & Verification Skill Guide".into());
        skill.description = Some(
            "Concise guide to Spock syntax, modeling idioms, verification workflows, and CLI/MCP usage."
                .into(),
        );
        skill.mime_type = Some("text/markdown".into());

        let mut status = Resource::new("spock://daemon/status", "spock-daemon-status");
        status.title = Some("Spock Daemon Status".into());
        status.description = Some(
            "Live `spock daemon` warm JIT cache, watched directories, and active sessions.".into(),
        );
        status.mime_type = Some("application/json".into());

        let mut violations = Resource::new("spock://violations", "spock-violations");
        violations.title = Some("Recent Spock Violations".into());
        violations.description = Some(
            "Most recent check, proof, and trace violations recorded by `spock daemon`.".into(),
        );
        violations.mime_type = Some("application/json".into());

        Ok(ListResourcesResult::with_all_items(vec![skill, status, violations]))
    }

    async fn read_resource(
        &self,
        request: ReadResourceRequestParams,
        _context: RequestContext<RoleServer>,
    ) -> Result<ReadResourceResponse, McpError> {
        match request.uri.as_str() {
            "spock://skill" => Ok(ReadResourceResponse::Complete(ReadResourceResult::new(vec![
                ResourceContents::TextResourceContents {
                    uri: request.uri,
                    mime_type: Some("text/markdown".into()),
                    text: SKILL_MD.to_owned(),
                    meta: None,
                },
            ]))),
            "spock://daemon/status" => {
                let mut client = self.client().map_err(|e| McpError::internal_error(e, None))?;
                let info: StatusInfo = client
                    .call("status", &json!({}))
                    .map_err(|e| McpError::internal_error(e, None))?;
                let text = serde_json::to_string_pretty(&info)
                    .map_err(|e| McpError::internal_error(e.to_string(), None))?;
                Ok(ReadResourceResponse::Complete(ReadResourceResult::new(vec![
                    ResourceContents::TextResourceContents {
                        uri: request.uri,
                        mime_type: Some("application/json".into()),
                        text,
                        meta: None,
                    },
                ])))
            }
            "spock://violations" => {
                let mut client = self.client().map_err(|e| McpError::internal_error(e, None))?;
                let list: Vec<ViolationSummary> = client
                    .call("violations.list", &json!({}))
                    .map_err(|e| McpError::internal_error(e, None))?;
                let text = serde_json::to_string_pretty(&list)
                    .map_err(|e| McpError::internal_error(e.to_string(), None))?;
                Ok(ReadResourceResponse::Complete(ReadResourceResult::new(vec![
                    ResourceContents::TextResourceContents {
                        uri: request.uri,
                        mime_type: Some("application/json".into()),
                        text,
                        meta: None,
                    },
                ])))
            }
            other => Err(McpError::resource_not_found(
                format!("unknown spock MCP resource `{other}`"),
                None,
            )),
        }
    }
}

#[tool_router]
impl SpockMcpServer {
    #[tool(
        name = "spock_daemon_status",
        description = "Inspect the running `spock daemon`: warm JIT model cache, pre-warm count, watched directories, active sessions, and recent violations."
    )]
    fn spock_daemon_status(&self, Parameters(_): Parameters<EmptyArgs>) -> Result<String, String> {
        let mut client = self.client()?;
        let info: StatusInfo = client.call("status", &json!({}))?;
        serde_json::to_string_pretty(&info).map_err(|e| e.to_string())
    }

    #[tool(
        name = "spock_watch",
        description = "Register a `.spock` file or directory with `spock daemon` so specs are automatically pre-warmed in JIT cache whenever saved."
    )]
    fn spock_watch(&self, Parameters(args): Parameters<WatchToolArgs>) -> Result<String, String> {
        let path = self.resolve_path(&args.path, "watch")?;
        let mut client = self.client()?;
        let res: WatchResult =
            client.call("watch.add", &WatchParams { path: path.display().to_string() })?;
        serde_json::to_string_pretty(&res).map_err(|e| e.to_string())
    }

    #[tool(
        name = "spock_check",
        description = "Model-check a `.spock` specification via `spock daemon` and return distinct state count, depth, verdict, and any counterexample."
    )]
    fn spock_check(&self, Parameters(args): Parameters<CheckToolArgs>) -> Result<String, String> {
        let spec = self.resolve_path(&args.spec, "spec")?.display().to_string();
        let root = self.resolve_opt_path(args.root.as_deref(), "root")?;
        let mut client = self.client()?;
        let res: CheckResult = client.call(
            "check",
            &CheckParams {
                spec,
                model: args.model,
                root,
                exact: args.exact,
                max_states: args.max_states,
                max_memory_bytes: None,
            },
        )?;
        serde_json::to_string_pretty(&res).map_err(|e| e.to_string())
    }

    #[tool(
        name = "spock_prove",
        description = "Run an unbounded SMT inductive proof (Z3 or cvc5) on a `.spock` specification via `spock daemon`."
    )]
    fn spock_prove(&self, Parameters(args): Parameters<ProveToolArgs>) -> Result<String, String> {
        let spec = self.resolve_path(&args.spec, "spec")?.display().to_string();
        let root = self.resolve_opt_path(args.root.as_deref(), "root")?;
        let mut client = self.client()?;
        let res: ProveResult = client.call(
            "prove",
            &ProveParams {
                spec,
                model: args.model,
                root,
                solver: args.solver,
                timeout_secs: args.timeout_secs.map(|s| s.clamp(1, 300)),
            },
        )?;
        serde_json::to_string_pretty(&res).map_err(|e| e.to_string())
    }

    #[tool(
        name = "spock_lint",
        description = "Lint one or more `.spock` models (a file, a directory, or default `./spec`) for symmetry issues, dead actions, redundant guards, and unreachable decision arms, with structured fixes and optional measured reductions."
    )]
    fn spock_lint(&self, Parameters(args): Parameters<LintToolArgs>) -> Result<String, String> {
        let root_path = self.resolve_opt_path(args.root.as_deref(), "root")?.map(PathBuf::from);
        let mut was_dir = false;
        let paths = if let Some(ws) = &self.workspace_root {
            let initial = match args.spec.as_deref() {
                Some(raw) => self.resolve_path(raw, "spec")?,
                None => {
                    if let Some(root) = &root_path {
                        root.clone()
                    } else {
                        self.resolve_path(&ws.join("spec").display().to_string(), "spec")?
                    }
                }
            };
            was_dir = initial.is_dir();
            let verified = self.expand_contained_spock_files(initial.clone(), "spec")?;
            if verified.is_empty() {
                return Err(format!("no `.spock` files found in `{}`", initial.display()));
            }
            verified
        } else {
            match args.spec.as_deref() {
                Some(raw) => vec![self.resolve_path(raw, "spec")?],
                None => match &root_path {
                    Some(root) => vec![root.clone()],
                    None => Vec::new(),
                },
            }
        };
        let selection = crate::suite::select::Selection {
            paths,
            root: root_path.clone(),
            model: args.model,
            filter: args.filter,
        };
        let cases = crate::suite::select::select(&selection, false).map_err(|e| e.to_string())?;
        let options = spock_lint::LintOptions {
            measure: args.measure.map(|n| n.clamp(1, 1_000_000)),
            max_distinct: args.max_distinct.unwrap_or(100_000).clamp(1, 1_000_000),
            no_search: args.no_search,
            root: root_path.clone(),
        };
        let mut reports = Vec::with_capacity(cases.len());
        for case in &cases {
            match &case.subject {
                crate::suite::select::Subject::File(problem) => {
                    if was_dir && problem.message == "this file has no model" {
                        continue;
                    }
                    return Err(problem.detail.clone());
                }
                crate::suite::select::Subject::Model(model_name) => {
                    let (loaded, unbounded) = match crate::suite::load::load(
                        case,
                        model_name,
                        crate::suite::load::Binding::Concrete,
                        root_path.as_deref(),
                        false,
                    ) {
                        Ok(loaded) => (loaded, false),
                        Err(concrete_err) => match crate::suite::load::load(
                            case,
                            model_name,
                            crate::suite::load::Binding::AllowAbstract,
                            root_path.as_deref(),
                            false,
                        ) {
                            Ok(loaded) => (loaded, true),
                            Err(_) => return Err(concrete_err.detail),
                        },
                    };
                    let static_only =
                        unbounded || !loaded.check || loaded.expect != spock_types::Expect::Ok;
                    let model_opts = spock_lint::LintOptions {
                        measure: if static_only { None } else { options.measure },
                        max_distinct: options.max_distinct,
                        no_search: options.no_search || static_only,
                        root: options.root.clone(),
                    };
                    let mut report =
                        spock_lint::lint(&case.spec, &case.source, &loaded.program, &model_opts);
                    if static_only {
                        report.lints.retain(|l| l.code != "symmetry-undeclared");
                    }
                    reports.push(spock_lint::to_json(&report));
                }
            }
        }
        if reports.is_empty() {
            return Err("no models found".into());
        }
        let payload =
            if reports.len() == 1 { reports.swap_remove(0) } else { json!({ "reports": reports }) };
        serde_json::to_string_pretty(&payload).map_err(|e| e.to_string())
    }

    #[tool(
        name = "spock_fmt",
        description = "Format a `.spock` file using Spock's canonical comment-preserving formatter (dry-run by default; pass `write: true` to save in place)."
    )]
    fn spock_fmt(&self, Parameters(args): Parameters<FmtToolArgs>) -> Result<String, String> {
        let path = self.resolve_path(&args.spec, "spec")?;
        let source = fs::read_to_string(&path)
            .map_err(|e| format!("failed to read `{}`: {e}", path.display()))?;
        let formatted = spock_syntax::format(&source).map_err(|d| {
            spock_report::diagnostics(&[d], &path.display().to_string(), &source, false)
        })?;
        let changed = formatted != source;
        if args.write && changed {
            fs::write(&path, &formatted)
                .map_err(|e| format!("failed to write `{}`: {e}", path.display()))?;
        }
        serde_json::to_string_pretty(&json!({
            "spec": path.display().to_string(),
            "changed": changed,
            "written": args.write && changed,
            "formatted": formatted,
        }))
        .map_err(|e| e.to_string())
    }

    #[tool(
        name = "spock_trace_check",
        description = "Validate an NDJSON execution trace (inline `ndjson` or `trace_path` file) against a `.spock` model using `spock daemon`'s warm JIT cache with optional coverage gates."
    )]
    fn spock_trace_check(
        &self,
        Parameters(args): Parameters<TraceCheckToolArgs>,
    ) -> Result<String, String> {
        let spec = self.resolve_path(&args.spec, "spec")?.display().to_string();
        let root = self.resolve_opt_path(args.root.as_deref(), "root")?;
        let (ndjson, trace_path) = match (args.ndjson, args.trace_path) {
            (Some(inline), None) => {
                if inline.len() > MAX_INLINE_NDJSON_BYTES {
                    return Err(format!(
                        "inline `ndjson` exceeds max size ({MAX_INLINE_NDJSON_BYTES} bytes)"
                    ));
                }
                (inline, None)
            }
            (None, Some(path_str)) => {
                let p = self.resolve_path(&path_str, "trace_path")?;
                let meta = fs::metadata(&p)
                    .map_err(|e| format!("cannot stat trace `{}`: {e}", p.display()))?;
                if meta.len() > MAX_INLINE_NDJSON_BYTES as u64 {
                    return Err(format!(
                        "trace file exceeds max size ({MAX_INLINE_NDJSON_BYTES} bytes)"
                    ));
                }
                let text = fs::read_to_string(&p)
                    .map_err(|e| format!("cannot read trace `{}`: {e}", p.display()))?;
                (text, Some(p.display().to_string()))
            }
            (Some(_), Some(_)) => {
                return Err("provide either `ndjson` or `trace_path`, not both".into());
            }
            (None, None) => {
                return Err("provide either `ndjson` or `trace_path`".into());
            }
        };
        let mut client = self.client()?;
        let res: TraceCheckResult = client.call(
            "trace.check",
            &TraceCheckParams {
                spec,
                model: args.model,
                root,
                trace_path,
                ndjson,
                require_all_actions: args.require_all_actions,
                require_actions: args.require_actions,
                require_all_fields: args.require_all_fields,
                require_fields: args.require_fields,
                max_stutters: args.max_stutters,
                max_states: None,
                want_json_report: false,
            },
        )?;
        serde_json::to_string_pretty(&res).map_err(|e| e.to_string())
    }

    #[tool(
        name = "spock_trace_gen",
        description = "Generate concrete valid NDJSON execution traces from a `.spock` model using `coverage`, `random`, or `bfs` strategies."
    )]
    fn spock_trace_gen(
        &self,
        Parameters(args): Parameters<TraceGenToolArgs>,
    ) -> Result<String, String> {
        let spec = self.resolve_path(&args.spec, "spec")?.display().to_string();
        let root = self.resolve_opt_path(args.root.as_deref(), "root")?;
        let mut client = self.client()?;
        let res: TraceGenResult = client.call(
            "trace.gen",
            &TraceGenParams {
                spec,
                model: args.model,
                root,
                strategy: args.strategy,
                count: args.count.map(|c| c.clamp(1, MAX_MCP_GEN_COUNT)),
                steps: args.steps.map(|s| s.clamp(1, MAX_MCP_GEN_STEPS)),
                seed: args.seed,
                max_states: None,
                include_ghost: args.include_ghost,
            },
        )?;
        serde_json::to_string_pretty(&res).map_err(|e| e.to_string())
    }

    #[tool(
        name = "spock_session_open",
        description = "Open a live incremental trace/drive/REPL session in `spock daemon` against a `.spock` model."
    )]
    fn spock_session_open(
        &self,
        Parameters(args): Parameters<SessionOpenToolArgs>,
    ) -> Result<String, String> {
        let spec = self.resolve_path(&args.spec, "spec")?.display().to_string();
        let root = self.resolve_opt_path(args.root.as_deref(), "root")?;
        let mut client = self.client()?;
        let res: SessionOpenResult = client.call(
            "session.open",
            &SessionOpenParams { spec, model: args.model, root, name: args.name },
        )?;
        serde_json::to_string_pretty(&res).map_err(|e| e.to_string())
    }

    #[tool(
        name = "spock_session_steps",
        description = "Enumerate enabled `(action, args)` transitions from the current state of an open live session (useful for model-driven exploration and test driving)."
    )]
    fn spock_session_steps(
        &self,
        Parameters(args): Parameters<SessionStepsToolArgs>,
    ) -> Result<String, String> {
        let session_id = Self::require_session_id(&args.session_id)?;
        let mut client = self.client()?;
        let res: SessionStepsResult = client.call(
            "session.steps",
            &SessionStepsParams {
                session_id,
                limit: args.limit.map(|l| l.clamp(1, MAX_MCP_STEP_LIMIT)),
                include_next_state: args.include_next_state,
                include_ghost: false,
            },
        )?;
        serde_json::to_string_pretty(&res).map_err(|e| e.to_string())
    }

    #[tool(
        name = "spock_session_choose",
        description = "Ask `spock daemon` to select the next enabled `(action, args)` step for an open live session using `coverage` (least-visited action first) or `random` strategy."
    )]
    fn spock_session_choose(
        &self,
        Parameters(args): Parameters<SessionChooseToolArgs>,
    ) -> Result<String, String> {
        let session_id = Self::require_session_id(&args.session_id)?;
        let mut client = self.client()?;
        let res: SessionChooseResult = client.call(
            "session.choose",
            &SessionChooseParams {
                session_id,
                strategy: args.strategy,
                seed: args.seed,
                include_next_state: args.include_next_state,
            },
        )?;
        serde_json::to_string_pretty(&res).map_err(|e| e.to_string())
    }

    #[tool(
        name = "spock_session_push",
        description = "Push a single observed JSON trace event into an open live session and validate conformance immediately."
    )]
    fn spock_session_push(
        &self,
        Parameters(args): Parameters<SessionPushToolArgs>,
    ) -> Result<String, String> {
        let session_id = Self::require_session_id(&args.session_id)?;
        let trimmed = args.event_json.trim();
        if trimmed.is_empty() || trimmed.len() > 1024 * 1024 {
            return Err("event_json must be a non-empty JSON object under 1 MiB".into());
        }
        let parsed: serde_json::Value = serde_json::from_str(trimmed)
            .map_err(|e| format!("event_json is not valid JSON: {e}"))?;
        if !parsed.is_object() {
            return Err("event_json must be a JSON object".into());
        }
        let mut client = self.client()?;
        let res: SessionPushResult = client.call(
            "session.push",
            &SessionPushParams { session_id, event_json: trimmed.to_owned() },
        )?;
        serde_json::to_string_pretty(&res).map_err(|e| e.to_string())
    }

    #[tool(
        name = "spock_session_finish",
        description = "Close a live session in `spock daemon`, enforce optional coverage gates, and return its final verdict and coverage summary."
    )]
    fn spock_session_finish(
        &self,
        Parameters(args): Parameters<SessionFinishToolArgs>,
    ) -> Result<String, String> {
        let session_id = Self::require_session_id(&args.session_id)?;
        let mut client = self.client()?;
        let res: SessionFinishResult = client.call(
            "session.finish",
            &SessionFinishParams {
                session_id,
                require_all_actions: args.require_all_actions,
                require_actions: Vec::new(),
                require_all_fields: args.require_all_fields,
                require_fields: Vec::new(),
                max_stutters: args.max_stutters,
            },
        )?;
        serde_json::to_string_pretty(&res).map_err(|e| e.to_string())
    }

    #[tool(
        name = "spock_session_list",
        description = "List all currently active live trace/drive/REPL sessions in `spock daemon`."
    )]
    fn spock_session_list(&self, Parameters(_): Parameters<EmptyArgs>) -> Result<String, String> {
        let mut client = self.client()?;
        let list: Vec<SessionSummary> = client.call("session.list", &json!({}))?;
        serde_json::to_string_pretty(&list).map_err(|e| e.to_string())
    }

    #[tool(
        name = "spock_violations",
        description = "Return the most recent check, proof, and trace violations recorded by `spock daemon`."
    )]
    fn spock_violations(&self, Parameters(_): Parameters<EmptyArgs>) -> Result<String, String> {
        let mut client = self.client()?;
        let list: Vec<ViolationSummary> = client.call("violations.list", &json!({}))?;
        serde_json::to_string_pretty(&list).map_err(|e| e.to_string())
    }

    #[tool(
        name = "spock_test_list",
        description = "Discover all `test name { .. }` simulation and model-driven test blocks in `.spock` specs."
    )]
    fn spock_test_list(
        &self,
        Parameters(args): Parameters<TestListToolArgs>,
    ) -> Result<String, String> {
        let paths = match args.path {
            Some(p) => vec![self.resolve_path(&p, "path")?],
            None => match &self.workspace_root {
                Some(root) => {
                    let spec_dir = root.join("spec");
                    if fs::symlink_metadata(&spec_dir).is_ok() {
                        vec![self.resolve_path("spec", "path")?]
                    } else {
                        vec![root.as_ref().clone()]
                    }
                }
                None => Vec::new(),
            },
        };
        let discovered = crate::test_cmd::discover_tests_with_containment(
            &paths,
            args.filter.as_deref(),
            args.runtime.as_deref(),
            args.mode.as_deref(),
            false,
            false,
            self.workspace_root.is_some(),
        )?;
        if let Some(ws_root) = &self.workspace_root {
            for item in &discovered {
                let canon = fs::canonicalize(&item.spec).map_err(|e| {
                    format!("path `{}` could not be resolved: {e}", item.spec.display())
                })?;
                if !canon.starts_with(ws_root.as_ref()) {
                    return Err(format!(
                        "path `{}` escapes workspace root `{}` (pass `--allow-any-path` or `--root` to allow)",
                        item.spec.display(),
                        ws_root.display()
                    ));
                }
            }
        }
        let listed: Vec<crate::test_cmd::ListedTest> =
            discovered.iter().map(crate::test_cmd::ListedTest::from).collect();
        serde_json::to_string_pretty(&listed).map_err(|e| e.to_string())
    }

    #[tool(
        name = "spock_session_state",
        description = "Inspect the current state (or initial states before step 1), optional step-by-step history, and action hit counts of an open live session."
    )]
    fn spock_session_state(
        &self,
        Parameters(args): Parameters<SessionStateToolArgs>,
    ) -> Result<String, String> {
        let session_id = Self::require_session_id(&args.session_id)?;
        let mut client = self.client()?;
        let res: SessionStateResult = client.call(
            "session.state",
            &SessionStateParams {
                session_id,
                include_history: args.include_history,
                include_ghost: args.include_ghost,
            },
        )?;
        serde_json::to_string_pretty(&res).map_err(|e| e.to_string())
    }

    #[tool(
        name = "spock_session_step",
        description = "Execute an enabled action (or initialize at step 0) directly inside an open live model session (interactive REPL), checking invariants immediately and returning the next state."
    )]
    fn spock_session_step(
        &self,
        Parameters(args): Parameters<SessionStepToolArgs>,
    ) -> Result<String, String> {
        let session_id = Self::require_session_id(&args.session_id)?;
        let mut client = self.client()?;
        let res: SessionStepResult = client.call(
            "session.step",
            &SessionStepParams {
                session_id,
                action: args.action,
                args: args.args,
                choice: args.choice,
                include_ghost: args.include_ghost,
            },
        )?;
        serde_json::to_string_pretty(&res).map_err(|e| e.to_string())
    }

    #[tool(
        name = "spock_session_rewind",
        description = "Rewind an open live session back to an earlier step (`to_step` or `steps_back`, default 1) in O(1) so you can undo mistakes or explore alternative branches."
    )]
    fn spock_session_rewind(
        &self,
        Parameters(args): Parameters<SessionRewindToolArgs>,
    ) -> Result<String, String> {
        let session_id = Self::require_session_id(&args.session_id)?;
        let mut client = self.client()?;
        let res: SessionRewindResult = client.call(
            "session.rewind",
            &SessionRewindParams {
                session_id,
                to_step: args.to_step,
                steps_back: args.steps_back,
                include_ghost: args.include_ghost,
            },
        )?;
        serde_json::to_string_pretty(&res).map_err(|e| e.to_string())
    }

    #[tool(
        name = "spock_session_eval",
        description = "Evaluate an arbitrary Spock expression or predicate (with `self` bound to the session's current state) using the compiled engine and return its type, JSON value, and formatted Spock rendering."
    )]
    fn spock_session_eval(
        &self,
        Parameters(args): Parameters<SessionEvalToolArgs>,
    ) -> Result<String, String> {
        let session_id = Self::require_session_id(&args.session_id)?;
        let expr = args.expr.trim();
        if expr.is_empty() {
            return Err("expr must not be empty".into());
        }
        let mut client = self.client()?;
        let res: SessionEvalResult = client
            .call("session.eval", &SessionEvalParams { session_id, expr: expr.to_owned() })?;
        serde_json::to_string_pretty(&res).map_err(|e| e.to_string())
    }

    #[tool(
        name = "spock_test_run",
        description = "Execute `test name { .. }` simulation, drive, trace, check, and proof blocks in `.spock` specs and return structured JSON results."
    )]
    fn spock_test_run(
        &self,
        Parameters(args): Parameters<TestRunToolArgs>,
    ) -> Result<String, String> {
        let exe = std::env::current_exe()
            .map_err(|e| format!("failed to locate spock executable: {e}"))?;
        let mut cmd = Command::new(exe);
        cmd.arg("test").arg("--json");
        if let Some(root) = &self.workspace_root {
            let target = if let Some(p) = &args.path {
                self.resolve_path(p, "path")?
            } else {
                let spec_dir = root.join("spec");
                if fs::symlink_metadata(&spec_dir).is_ok() {
                    self.resolve_path("spec", "path")?
                } else {
                    root.as_ref().clone()
                }
            };
            let verified_files = self.expand_contained_spock_files(target, "path")?;
            if verified_files.is_empty() {
                return serde_json::to_string_pretty(&json!({
                    "ok": true,
                    "exit_code": 0,
                    "report": [],
                    "stderr": serde_json::Value::Null,
                }))
                .map_err(|e| e.to_string());
            }
            for f in verified_files {
                cmd.arg(f);
            }
        } else if let Some(p) = &args.path {
            let resolved = self.resolve_path(p, "path")?;
            cmd.arg(resolved);
        }
        if let Some(f) = &args.filter {
            cmd.arg("--filter").arg(f);
        }
        if let Some(r) = &args.runtime {
            cmd.arg("--runtime").arg(r);
        }
        if let Some(m) = &args.mode {
            cmd.arg("--mode").arg(m);
        }
        if let Some(seeds) = args.seeds {
            cmd.arg("--seeds").arg(seeds.clamp(1, 10_000).to_string());
        }
        if let Some(steps) = args.steps {
            cmd.arg("--steps").arg(steps.clamp(1, 50_000).to_string());
        }
        if args.fail_fast {
            cmd.arg("--fail-fast");
        }
        cmd.stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::piped());
        let output = cmd.output().map_err(|e| format!("failed to run `spock test`: {e}"))?;
        let stdout = String::from_utf8_lossy(&output.stdout).trim().to_owned();
        let stderr = String::from_utf8_lossy(&output.stderr).trim().to_owned();
        let exit_code = output.status.code().unwrap_or(-1);
        if !stdout.is_empty()
            && let Ok(parsed) = serde_json::from_str::<serde_json::Value>(&stdout)
        {
            return serde_json::to_string_pretty(&json!({
                "ok": output.status.success(),
                "exit_code": exit_code,
                "report": parsed,
                "stderr": if stderr.is_empty() { serde_json::Value::Null } else { json!(stderr) },
            }))
            .map_err(|e| e.to_string());
        }
        // `spock test --json` may emit NDJSON lines; parse each line if possible.
        let events: Vec<serde_json::Value> = stdout
            .lines()
            .filter_map(|l| serde_json::from_str::<serde_json::Value>(l).ok())
            .collect();
        serde_json::to_string_pretty(&json!({
            "ok": output.status.success(),
            "exit_code": exit_code,
            "events": events,
            "stdout": if events.is_empty() { json!(stdout) } else { serde_json::Value::Null },
            "stderr": if stderr.is_empty() { serde_json::Value::Null } else { json!(stderr) },
        }))
        .map_err(|e| e.to_string())
    }

    #[tool(
        name = "spock_migrate",
        description = "Bidirectional specification migration: convert TLA+ (`.tla`) or Quint (`.qnt`) into `.spock`, or export `.spock` back to TLA+ (`.tla` + `.cfg`) or Quint (`.qnt`). Dry-run by default; pass `output` to write to disk."
    )]
    fn spock_migrate(
        &self,
        Parameters(args): Parameters<MigrateToolArgs>,
    ) -> Result<String, String> {
        let input_path = self.resolve_path(&args.input, "input")?;
        let ext =
            input_path.extension().and_then(|e| e.to_str()).unwrap_or("").to_ascii_lowercase();

        let target = match args.to.as_deref().map(str::to_ascii_lowercase).as_deref() {
            Some("spock") => "spock",
            Some("tla") | Some("tlaplus") => "tla",
            Some("quint") | Some("qnt") => "quint",
            Some(other) => {
                return Err(format!(
                    "unsupported migration target `{other}` (expected `spock`, `tla`, or `quint`)"
                ));
            }
            None => {
                if ext == "spock" {
                    match args
                        .output
                        .as_deref()
                        .and_then(|o| Path::new(o).extension())
                        .and_then(|e| e.to_str())
                        .map(str::to_ascii_lowercase)
                        .as_deref()
                    {
                        Some("qnt") => "quint",
                        _ => "tla",
                    }
                } else {
                    "spock"
                }
            }
        };

        if target == "spock" {
            if ext == "spock" {
                return Err(
                    "input is already `.spock`; pass `to: \"tla\"` or `to: \"quint\"` to export"
                        .into(),
                );
            }
            let opts = spock_migrate::MigrateOptions::default();
            let result = if ext == "qnt" {
                spock_migrate::migrate_quint_file(&input_path, &opts)
                    .map_err(|e| format!("quint migration failed: {e}"))?
            } else {
                let cfg_path = match &args.cfg {
                    Some(c) => Some(self.resolve_path(c, "cfg")?),
                    None => None,
                };
                spock_migrate::migrate_file(&input_path, cfg_path.as_deref(), &opts)
                    .map_err(|e| format!("tla migration failed: {e}"))?
            };
            let written_path = if let Some(out) = &args.output {
                let out_path = self.resolve_output_path(out, "output")?;
                fs::write(&out_path, &result.code)
                    .map_err(|e| format!("write `{}`: {e}", out_path.display()))?;
                Some(out_path.display().to_string())
            } else {
                None
            };
            let diagnostics: Vec<String> =
                result.diagnostics.iter().map(|d| d.message.clone()).collect();
            return serde_json::to_string_pretty(&json!({
                "direction": "import",
                "target": "spock",
                "input": input_path.display().to_string(),
                "written": written_path,
                "optimizations": result.optimizations_applied,
                "diagnostics": diagnostics,
                "typecheck_errors": result.typecheck_errors,
                "source": result.code,
            }))
            .map_err(|e| e.to_string());
        }

        if ext != "spock" {
            return Err(format!(
                "exporting to `{target}` requires a `.spock` input (got `{}`)",
                input_path.display()
            ));
        }
        let export_target = match target {
            "tla" => spock_migrate::ExportTarget::Tla,
            "quint" => spock_migrate::ExportTarget::Quint,
            _ => unreachable!(),
        };
        let opts = spock_migrate::ExportOptions { model: args.model.clone(), module_name: None };
        let exported = spock_migrate::export_spock_file(&input_path, export_target, &opts)?;
        let mut written_path = None;
        let mut written_cfg = None;
        if let Some(out) = &args.output {
            let out_path = self.resolve_output_path(out, "output")?;
            fs::write(&out_path, &exported.code)
                .map_err(|e| format!("write `{}`: {e}", out_path.display()))?;
            written_path = Some(out_path.display().to_string());
            if let Some(cfg_src) = &exported.cfg {
                let cfg_path = match &args.cfg_output {
                    Some(c) => self.resolve_output_path(c, "cfg_output")?,
                    None => {
                        let derived = out_path.with_extension("cfg");
                        Self::reject_output_symlink(&derived, "cfg_output")?;
                        derived
                    }
                };
                fs::write(&cfg_path, cfg_src)
                    .map_err(|e| format!("write `{}`: {e}", cfg_path.display()))?;
                written_cfg = Some(cfg_path.display().to_string());
            }
        }
        serde_json::to_string_pretty(&json!({
            "direction": "export",
            "target": target,
            "input": input_path.display().to_string(),
            "module": exported.module_name,
            "model": exported.model_name,
            "written": written_path,
            "written_cfg": written_cfg,
            "warnings": exported.warnings,
            "source": exported.code,
            "cfg_source": exported.cfg,
        }))
        .map_err(|e| e.to_string())
    }

    #[tool(
        name = "spock_diff",
        description = "Structurally and behaviourally diff two specs (`.spock` or `.tla` + `.cfg`) in pair mode, or diff specs changed in git vs `base` when `a` and `b` are omitted. Uses exact exploration (COI+POR disabled), proves isomorphism/bisimulation/refinement, and produces verified trace or formula witnesses."
    )]
    fn spock_diff(&self, Parameters(args): Parameters<DiffToolArgs>) -> Result<String, String> {
        if let Some(0) = args.workers {
            return Err("`workers` must be a positive integer (>= 1)".into());
        }
        let mut opts = crate::diff::DiffOptions {
            depth: args.depth,
            structural_only: args.structural,
            model: args.model.clone(),
            workers: args.workers,
            no_cache: args.no_cache,
            ..Default::default()
        };
        if let Some(max_states) = args.max_states {
            opts.max_states = max_states;
        }

        let reports = match (&args.a, &args.b) {
            (None, None) => {
                let dir = match &self.workspace_root {
                    Some(root) => root.as_ref().clone(),
                    None => std::env::current_dir()
                        .map_err(|e| format!("failed to determine current directory: {e}"))?,
                };
                crate::diff::diff_git(&dir, args.base.as_deref(), &opts)?
            }
            (Some(a_raw), Some(b_raw)) => {
                if args.base.is_some() {
                    return Err(
                        "`base` is only valid in git mode (when `a` and `b` are omitted)".into()
                    );
                }
                let a_path = self.resolve_path(a_raw, "a")?;
                let a_cfg = match &args.a_cfg {
                    Some(p) => Some(self.resolve_path(p, "a_cfg")?),
                    None => None,
                };
                let b_path = self.resolve_path(b_raw, "b")?;
                let b_cfg = match &args.b_cfg {
                    Some(p) => Some(self.resolve_path(p, "b_cfg")?),
                    None => None,
                };
                crate::diff::diff_pair_paths(
                    &a_path,
                    a_cfg.as_deref(),
                    &b_path,
                    b_cfg.as_deref(),
                    &opts,
                )
            }
            _ => {
                return Err(
                    "provide both `a` and `b` for pair mode, or omit both for git mode".into()
                );
            }
        };

        let exit_code = crate::diff::worst_exit_code(&reports);
        let verdict = reports
            .iter()
            .map(|r| r.verdict)
            .max_by_key(|v| v.severity())
            .map_or("identical", crate::diff::Verdict::as_str);

        serde_json::to_string_pretty(&json!({
            "verdict": verdict,
            "exit_code": exit_code,
            "reports": reports,
        }))
        .map_err(|e| e.to_string())
    }
}

pub fn run(args: McpArgs) -> ExitCode {
    let socket = args.socket.unwrap_or_else(default_socket_path);
    let workspace_root = if args.allow_any_path {
        None
    } else {
        let base = match args.root {
            Some(dir) => dir,
            None => match std::env::current_dir() {
                Ok(cwd) => cwd,
                Err(err) => {
                    eprintln!("spock mcp: failed to determine current working directory: {err}");
                    return ExitCode::FAILURE;
                }
            },
        };
        match fs::canonicalize(&base) {
            Ok(canon) => Some(canon),
            Err(err) => {
                eprintln!("spock mcp: invalid --root `{}`: {err}", Path::new(&base).display());
                return ExitCode::FAILURE;
            }
        }
    };

    let rt = match tokio::runtime::Builder::new_multi_thread().enable_all().build() {
        Ok(rt) => rt,
        Err(err) => {
            eprintln!("spock mcp: failed to start runtime: {err}");
            return ExitCode::FAILURE;
        }
    };

    let res: Result<(), String> = rt.block_on(async move {
        let server = SpockMcpServer::new(socket, workspace_root);
        let running = server.serve(stdio()).await.map_err(|e| format!("MCP serve failed: {e}"))?;
        running.waiting().await.map_err(|e| format!("MCP wait failed: {e}"))?;
        Ok(())
    });

    match res {
        Ok(()) => ExitCode::SUCCESS,
        Err(err) => {
            eprintln!("spock mcp: {err}");
            ExitCode::FAILURE
        }
    }
}
