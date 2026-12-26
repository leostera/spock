//! `spock test`: discover and run `test name { .. }` blocks in `.spock` files.
//!
//! Supports two first-class execution modes:
//! - `mode = dst` (default): deterministic simulation testing. Spawns a persistent DST runtime
//!   worker (Rust `spock_dst`, QuickJS `spock-dst-js`, Midgard `spock-dst-beam`, any
//!   `spock-dst-<runtime>` plugin, or built-in runtime fallbacks), sweeps deterministic seeds with
//!   fault injection, and validates every run against a warm Cranelift-compiled `Session`.
//! - `mode = drive`: closed-loop model-driven testing. Speaks the JSON stdio driver protocol
//!   (`reset` / `step` / `quit`) to any implementation process, checks every transition live,
//!   enforces aggregate coverage, and automatically shrinks failing step sequences via delta
//!   debugging (`ddmin`).

use std::{
    collections::{BTreeMap, BTreeSet, HashMap},
    io::{BufRead as _, BufReader, Write as _},
    path::{Path, PathBuf},
    process::{Child, ChildStdin, ChildStdout, Command, ExitCode, Stdio},
    time::Instant,
};

use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use spock_engine::trace::{Enablement, Options, Outcome, Session};
use spock_ir::Program;
use spock_report::{Sources, TraceFile, json::TraceCoverage};
use spock_types::{CoverageMode, DriveStrategy, ResolvedTest, TestExpect, TestMode};

use crate::{SPEC_ERROR, in_color, load_with_root, specs};

#[derive(clap::Args)]
pub struct TestArgs {
    /// `.spock` files or directories to search (defaults to `./spec`).
    paths: Vec<PathBuf>,
    /// Only run or list tests with this exact name.
    #[arg(long, value_name = "NAME")]
    test: Option<String>,
    /// Only run or list tests whose name or `spec::name` contains PATTERN.
    #[arg(long, value_name = "PATTERN")]
    filter: Option<String>,
    /// Only run or list tests targeting this runtime (e.g. `rust`, `js`, `bun`, `beam`, `python`).
    #[arg(long, value_name = "RUNTIME")]
    runtime: Option<String>,
    /// Only run or list tests with this mode (`dst` or `drive`).
    #[arg(long, value_name = "MODE")]
    mode: Option<String>,
    /// Replay a single deterministic seed (overrides `seeds = N`).
    #[arg(long, value_name = "N")]
    seed: Option<u64>,
    /// Starting seed index when sweeping multiple seeds (default: 0).
    #[arg(long, value_name = "N", default_value_t = 0, conflicts_with = "seed")]
    seed_start: u64,
    /// Override the number of seeds per test (`seed_start..seed_start+N`).
    #[arg(long, value_name = "N", conflicts_with = "seed")]
    seeds: Option<u64>,
    /// Override the step budget per seed.
    #[arg(long, value_name = "N")]
    steps: Option<u64>,
    /// Number of parallel cloud container shards when running on `spock cloud`.
    #[arg(long, hide = true, value_name = "N", value_parser = clap::value_parser!(u64).range(1..))]
    shards: Option<u64>,
    /// Local `.snap` file path or cloud snapshot ID to branch WASI DST search from.
    #[arg(long, value_name = "PATH_OR_ID")]
    snapshot: Option<String>,
    /// Override Cloudflare Container instance type on `spock cloud` (`lite`, `basic`, `standard-1`..`standard-4`).
    #[arg(long, hide = true, value_name = "TYPE")]
    instance_type: Option<String>,
    /// Optional container isolation pool tag on `spock cloud` for concurrent campaigns.
    #[arg(long, hide = true, value_name = "TAG")]
    pool: Option<String>,
    /// Target a specific peer node ID in a P2P `spock daemon` mesh.
    #[arg(long, hide = true, value_name = "NODE_ID")]
    node: Option<String>,
    /// Require peer capability tag(s) in a P2P `spock daemon` mesh (repeatable, e.g. `--tag gpu`).
    #[arg(long = "tag", hide = true, value_name = "TAG")]
    tags: Vec<String>,
    /// Require at least this Spock version on mesh peers (e.g. `0.17.0`).
    #[arg(long, hide = true, value_name = "SEMVER")]
    min_spock_version: Option<String>,
    /// Extra local file or directory to upload into the cloud job workspace (repeatable).
    #[arg(long = "bundle", hide = true, value_name = "PATH")]
    bundles: Vec<PathBuf>,
    #[command(flatten)]
    cloud: crate::cloud_cmd::CloudTargetArgs,
    /// List discovered `test` blocks without executing them.
    #[arg(long)]
    list: bool,
    /// Stop running remaining tests after the first failure.
    #[arg(long)]
    pub fail_fast: bool,
    /// Emit machine-readable JSON (used by IDE/test-runner plugins and CI).
    #[arg(long)]
    json: bool,
    /// Map a test `entry` name to a prebuilt executable (`ENTRY=PATH`), repeatable.
    #[arg(long = "entry-bin", value_name = "ENTRY=PATH")]
    entry_bins: Vec<String>,
    /// Map a `runtime` name to a driver executable (`RUNTIME=CMD`), repeatable.
    #[arg(long = "runtime-cmd", value_name = "RUNTIME=CMD")]
    runtime_cmds: Vec<String>,
    /// Resolve every `use` from DIR instead of the entry's inferred source root.
    #[arg(long, value_name = "DIR")]
    root: Option<PathBuf>,
}

pub(crate) struct DiscoveredTest {
    pub spec: PathBuf,
    pub line: usize,
    pub test: ResolvedTest,
}

#[derive(Serialize)]
pub(crate) struct ListedTest {
    pub spec: String,
    pub name: String,
    pub line: usize,
    pub model: String,
    pub runtime: String,
    pub entry: String,
    pub args: Vec<String>,
    pub mode: &'static str,
    pub strategy: &'static str,
    pub shrink: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub disabled_every: Option<u64>,
    pub seeds: u64,
    pub steps: u64,
    pub faults: BTreeMap<&'static str, u8>,
    pub coverage: &'static str,
    pub expect: String,
}

impl From<&DiscoveredTest> for ListedTest {
    fn from(d: &DiscoveredTest) -> Self {
        Self {
            spec: d.spec.to_string_lossy().into_owned(),
            name: d.test.name.clone(),
            line: d.line,
            model: d.test.model.clone(),
            runtime: d.test.runtime.clone(),
            entry: d.test.entry.clone(),
            args: d.test.args.clone(),
            mode: d.test.mode.as_str(),
            strategy: d.test.strategy.as_str(),
            shrink: d.test.shrink,
            disabled_every: d.test.disabled_every,
            seeds: d.test.seeds,
            steps: d.test.steps,
            faults: d.test.faults.as_map(),
            coverage: d.test.coverage.as_str(),
            expect: d.test.expect.as_str(),
        }
    }
}

#[derive(Serialize, Deserialize)]
struct TestResultJson {
    spec: String,
    name: String,
    model: String,
    runtime: String,
    entry: String,
    mode: String,
    passed: bool,
    expected: String,
    actual: String,
    seeds_run: u64,
    failed_seed: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    original_steps: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    shrunk_steps: Option<usize>,
    seconds: f64,
    seeds_per_sec: f64,
    actions_covered: usize,
    actions_total: usize,
    fields_covered: usize,
    fields_total: usize,
    missing_actions: Vec<String>,
    missing_fields: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    replay: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    detail: Option<String>,
}

pub fn run(args: TestArgs) -> ExitCode {
    let color = !args.json && in_color(&std::io::stderr());

    let target = if args.list {
        crate::cloud_cmd::Target::Local
    } else {
        match crate::cloud_cmd::resolve_target(args.cloud) {
            Ok(t) => t,
            Err(e) => {
                if args.json {
                    eprintln!("{}", crate::json_stderr_error(&e));
                } else {
                    eprintln!("error: {e}");
                }
                return ExitCode::from(SPEC_ERROR);
            }
        }
    };

    let mut cloud_client = match &target {
        crate::cloud_cmd::Target::Cloud(cfg) => {
            Some(crate::cloud_cmd::CloudClient::new(cfg).with_quiet_json(args.json))
        }
        crate::cloud_cmd::Target::Local => None,
    };

    let mut discovered = match discover_tests_inner(
        &args.paths,
        args.filter.as_deref(),
        args.runtime.as_deref(),
        args.mode.as_deref(),
        color,
        args.json,
        cloud_client.is_some(),
    ) {
        Ok(items) => items,
        Err(msg) => {
            if !msg.is_empty() {
                if args.json {
                    eprintln!("{}", crate::json_stderr_error(&msg));
                } else {
                    eprintln!("{msg}");
                }
            }
            return ExitCode::from(SPEC_ERROR);
        }
    };
    if let Some(exact) = args.test.as_deref() {
        discovered.retain(|item| item.test.name == exact);
    }

    if args.list {
        return print_list(&discovered, args.json);
    }

    if discovered.is_empty() {
        if args.json {
            println!("[]");
        } else {
            eprintln!("spock test: no matching `test` blocks found");
        }
        return ExitCode::SUCCESS;
    }

    let entry_bins = match parse_kv_flags(&args.entry_bins, "--entry-bin") {
        Ok(m) => m,
        Err(e) => {
            if args.json {
                eprintln!("{}", crate::json_stderr_error(&e));
            } else {
                eprintln!("{e}");
            }
            return ExitCode::from(2);
        }
    };
    let runtime_cmds = match parse_kv_flags(&args.runtime_cmds, "--runtime-cmd") {
        Ok(m) => m,
        Err(e) => {
            if args.json {
                eprintln!("{}", crate::json_stderr_error(&e));
            } else {
                eprintln!("{e}");
            }
            return ExitCode::from(2);
        }
    };

    if cloud_client.is_none() && args.snapshot.is_some() {
        let msg = "`--snapshot` is only supported on `spock cloud` (local snapshot loading is not yet implemented)";
        if args.json {
            eprintln!("{}", crate::json_stderr_error(msg));
        } else {
            eprintln!("error: {msg}");
        }
        return ExitCode::from(2);
    }

    let mut results = Vec::with_capacity(discovered.len());
    let mut all_passed = true;
    let total_start = Instant::now();

    for item in &discovered {
        let is_local = cloud_client.is_none();
        let mut res = if let Some(client) = cloud_client.as_mut() {
            run_one_cloud(item, &args, &entry_bins, client)
        } else {
            run_one(item, &args, &entry_bins, &runtime_cmds, color)
        };
        if !res.passed
            && let Some(seed) = res.failed_seed
        {
            let steps = args.steps.unwrap_or(item.test.steps);
            let spec_str = item.spec.to_string_lossy();
            res.replay =
                Some(format_replay(&spec_str, &item.test.name, seed, steps, is_local, &args));
        } else {
            res.replay = None;
        }
        let failed = !res.passed;
        if failed {
            all_passed = false;
        }
        if !args.json {
            print_human_result(&res);
        }
        results.push(res);
        if args.fail_fast && failed {
            break;
        }
    }

    if args.json {
        println!(
            "{}",
            serde_json::to_string_pretty(&results).expect("serialize test results JSON")
        );
    } else {
        let passed = results.iter().filter(|r| r.passed).count();
        let failed = results.len() - passed;
        println!(
            "\nspock test: {passed} passed, {failed} failed in {:.2}s",
            total_start.elapsed().as_secs_f64()
        );
    }

    if all_passed { ExitCode::SUCCESS } else { ExitCode::from(1) }
}

#[allow(dead_code)]
pub(crate) fn discover_tests(
    paths: &[PathBuf],
    filter: Option<&str>,
    runtime: Option<&str>,
    mode: Option<&str>,
    color: bool,
    as_json: bool,
) -> Result<Vec<DiscoveredTest>, String> {
    discover_tests_with_containment(paths, filter, runtime, mode, color, as_json, false)
}

pub(crate) fn discover_tests_with_containment(
    paths: &[PathBuf],
    filter: Option<&str>,
    runtime: Option<&str>,
    mode: Option<&str>,
    color: bool,
    as_json: bool,
    contained: bool,
) -> Result<Vec<DiscoveredTest>, String> {
    discover_tests_inner(paths, filter, runtime, mode, color, as_json, contained)
}

fn discover_files_contained(paths: &[PathBuf]) -> Result<Vec<PathBuf>, String> {
    let mut out = Vec::new();
    let mut seen = Vec::new();
    let mut push_unique = |p: PathBuf| {
        let id = std::fs::canonicalize(&p).unwrap_or_else(|_| p.clone());
        if !seen.contains(&id) {
            seen.push(id);
            out.push(p);
        }
    };
    if paths.is_empty() {
        specs::check_default_dir()?;
        let default_dir = Path::new(specs::DEFAULT_DIR);
        crate::cloud_cmd::check_symlink_components_contained(default_dir)?;
        let mut found = Vec::new();
        specs::walk_dir_contained(default_dir, &mut found)?;
        for p in found {
            push_unique(p);
        }
        return Ok(out);
    }
    for root in paths {
        crate::cloud_cmd::check_symlink_components_contained(root)?;
        if !root.exists() {
            if root.extension().and_then(|e| e.to_str()) == Some("spock") {
                push_unique(root.clone());
                continue;
            }
            return Err(format!("{}: no such file or directory", root.display()));
        }
        if root.is_file() {
            push_unique(root.clone());
        } else if root.is_dir() {
            let mut found = Vec::new();
            specs::walk_dir_contained(root, &mut found)?;
            for p in found {
                push_unique(p);
            }
        }
    }
    Ok(out)
}

fn discover_tests_inner(
    paths: &[PathBuf],
    filter: Option<&str>,
    runtime: Option<&str>,
    mode: Option<&str>,
    color: bool,
    as_json: bool,
    contained: bool,
) -> Result<Vec<DiscoveredTest>, String> {
    if let Some(m) = mode
        && !matches!(m, "dst" | "drive")
    {
        return Err(format!("unknown --mode `{m}`; expected `dst` or `drive`"));
    }
    let files: Vec<PathBuf> = if contained {
        discover_files_contained(paths)?
    } else if paths.is_empty() {
        specs::default_files()?.into_iter().map(|f| f.path().to_path_buf()).collect()
    } else {
        specs::discover_files(paths)?.into_iter().map(|f| f.path().to_path_buf()).collect()
    };
    let mut out = Vec::new();
    for path in files {
        let spec_str = path.to_string_lossy();
        let source = std::fs::read_to_string(&path).map_err(|e| format!("{spec_str}: {e}"))?;
        let parsed = match spock_syntax::parse(&source) {
            Ok(file) => file,
            Err(diag) => {
                let message = diag.message.clone();
                let rendered = spock_report::diagnostics(&[diag], &spec_str, &source, color);
                if as_json {
                    eprintln!(
                        "{}",
                        crate::json_stderr_diagnostic(&spec_str, None, &message, &rendered)
                    );
                } else {
                    eprint!("{rendered}");
                }
                return Err(String::new());
            }
        };
        let resolved = match spock_types::resolve_tests(&parsed) {
            Ok(tests) => tests,
            Err(diags) => {
                let message = diags
                    .first()
                    .map(|d| d.message.clone())
                    .unwrap_or_else(|| "test resolution failed".to_owned());
                let rendered = spock_report::diagnostics(&diags, &spec_str, &source, color);
                if as_json {
                    eprintln!(
                        "{}",
                        crate::json_stderr_diagnostic(&spec_str, None, &message, &rendered)
                    );
                } else {
                    eprint!("{rendered}");
                }
                return Err(String::new());
            }
        };
        for test in resolved {
            if let Some(rt) = runtime
                && test.runtime != rt
            {
                continue;
            }
            if let Some(m) = mode
                && test.mode.as_str() != m
            {
                continue;
            }
            if let Some(pat) = filter {
                let full = format!("{spec_str}::{}", test.name);
                if !test.name.contains(pat) && !full.contains(pat) {
                    continue;
                }
            }
            let line = line_of(&source, test.span.lo as usize);
            out.push(DiscoveredTest { spec: path.to_path_buf(), line, test });
        }
    }
    Ok(out)
}

fn print_list(items: &[DiscoveredTest], as_json: bool) -> ExitCode {
    if as_json {
        let listed: Vec<ListedTest> = items.iter().map(ListedTest::from).collect();
        println!("{}", serde_json::to_string_pretty(&listed).expect("serialize test list"));
    } else {
        for d in items {
            println!(
                "{}:{}  {}  (model={}, mode={}, runtime={}, entry={}, seeds={}, steps={})",
                d.spec.display(),
                d.line,
                d.test.name,
                d.test.model,
                d.test.mode.as_str(),
                d.test.runtime,
                d.test.entry,
                d.test.seeds,
                d.test.steps
            );
        }
    }
    ExitCode::SUCCESS
}

fn parse_kv_flags(raw: &[String], flag: &str) -> Result<HashMap<String, String>, String> {
    let mut map = HashMap::new();
    for item in raw {
        let Some((k, v)) = item.split_once('=') else {
            return Err(format!("{flag} expects KEY=VALUE, got `{item}`"));
        };
        map.insert(k.to_owned(), v.to_owned());
    }
    Ok(map)
}

fn line_of(source: &str, byte_offset: usize) -> usize {
    let clamped = byte_offset.min(source.len());
    source[..clamped].bytes().filter(|&b| b == b'\n').count() + 1
}

// ---------------------------------------------------------------------------
// Persistent worker for `mode = trace`
// ---------------------------------------------------------------------------

enum DstRunner {
    Process(Worker),
    Bunkerd(spock_cli::dst_bunkerd::BunkerdSeedRunner),
}

impl DstRunner {
    fn run_seed(
        &mut self,
        entry: &str,
        seed: u64,
        steps: u64,
        faults: &BTreeMap<&'static str, u8>,
    ) -> Result<String, String> {
        match self {
            DstRunner::Process(w) => w.run_seed(entry, seed, steps, faults),
            DstRunner::Bunkerd(b) => b.run_seed(seed, steps, faults),
        }
    }
}

struct Worker {
    spec: LaunchSpec,
    child: Option<RunningChild>,
}

struct RunningChild {
    child: Child,
    stdin: ChildStdin,
    stdout: BufReader<ChildStdout>,
}

#[derive(Clone)]
struct LaunchSpec {
    program: String,
    args: Vec<String>,
    cwd: Option<PathBuf>,
}

impl Worker {
    fn new(spec: LaunchSpec) -> Self {
        Self { spec, child: None }
    }

    fn ensure_started(&mut self) -> Result<&mut RunningChild, String> {
        if self.child.is_none() {
            let mut cmd = Command::new(&self.spec.program);
            cmd.args(&self.spec.args)
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::inherit());
            if let Some(cwd) = &self.spec.cwd {
                cmd.current_dir(cwd);
            }
            let mut child = cmd
                .spawn()
                .map_err(|e| format!("failed to launch `{}`: {e}", self.spec.program))?;
            let stdin = child.stdin.take().ok_or("worker stdin unavailable")?;
            let stdout = BufReader::new(child.stdout.take().ok_or("worker stdout unavailable")?);
            self.child = Some(RunningChild { child, stdin, stdout });
        }
        Ok(self.child.as_mut().expect("started"))
    }

    fn run_seed(
        &mut self,
        entry: &str,
        seed: u64,
        steps: u64,
        faults: &BTreeMap<&'static str, u8>,
    ) -> Result<String, String> {
        let req = json!({
            "cmd": "run",
            "entry": entry,
            "seed": seed,
            "steps": steps,
            "faults": faults,
        });
        let running = self.ensure_started()?;
        writeln!(running.stdin, "{req}")
            .and_then(|()| running.stdin.flush())
            .map_err(|e| format!("failed writing seed request to worker: {e}"))?;

        let mut trace_ndjson = String::new();
        let mut line = String::new();
        let mut saw_done = false;
        loop {
            line.clear();
            let n = running
                .stdout
                .read_line(&mut line)
                .map_err(|e| format!("failed reading worker stdout: {e}"))?;
            if n == 0 {
                break;
            }
            let trimmed = line.trim();
            if trimmed.is_empty() || !trimmed.starts_with('{') {
                continue;
            }
            if trimmed.contains("__spock_done")
                && let Ok(val) = serde_json::from_str::<Value>(trimmed)
                && val.get("__spock_done").and_then(Value::as_bool) == Some(true)
            {
                saw_done = true;
                break;
            }
            if trimmed.contains("__spock_error")
                && let Ok(val) = serde_json::from_str::<Value>(trimmed)
                && let Some(err) = val.get("__spock_error").and_then(Value::as_str)
            {
                return Err(format!("worker error on seed {seed}: {err}"));
            }
            trace_ndjson.push_str(trimmed);
            trace_ndjson.push('\n');
        }

        if !saw_done && let Some(mut rc) = self.child.take() {
            let status = rc.child.wait().map_err(|e| format!("wait failed: {e}"))?;
            if !status.success() {
                return Err(format!("worker exited with {status} on seed {seed}"));
            }
        }
        Ok(trace_ndjson)
    }
}

impl Drop for Worker {
    fn drop(&mut self) {
        if let Some(mut rc) = self.child.take() {
            drop(rc.stdin);
            let _ = rc.child.kill();
            let _ = rc.child.wait();
        }
    }
}

// ---------------------------------------------------------------------------
// Interactive driver for `mode = drive` (matches `spock trace drive` protocol)
// ---------------------------------------------------------------------------

struct DriveProc {
    child: Child,
    stdin: ChildStdin,
    stdout: BufReader<ChildStdout>,
}

impl DriveProc {
    fn spawn(spec: &LaunchSpec) -> Result<Self, String> {
        let mut cmd = Command::new(&spec.program);
        cmd.args(&spec.args).stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::inherit());
        if let Some(cwd) = &spec.cwd {
            cmd.current_dir(cwd);
        }
        let mut child =
            cmd.spawn().map_err(|e| format!("failed to spawn driver `{}`: {e}", spec.program))?;
        let stdin = child.stdin.take().ok_or("driver stdin unavailable")?;
        let stdout = BufReader::new(child.stdout.take().ok_or("driver stdout unavailable")?);
        Ok(Self { child, stdin, stdout })
    }

    fn exchange(&mut self, msg: &Value) -> Result<Value, String> {
        let line = serde_json::to_string(msg).map_err(|e| format!("serialize driver msg: {e}"))?;
        writeln!(self.stdin, "{line}").map_err(|e| format!("write to driver: {e}"))?;
        self.stdin.flush().map_err(|e| format!("flush driver stdin: {e}"))?;
        let mut resp = String::new();
        let n = self.stdout.read_line(&mut resp).map_err(|e| format!("read from driver: {e}"))?;
        if n == 0 {
            return Err("driver exited before responding".into());
        }
        serde_json::from_str(resp.trim())
            .map_err(|e| format!("driver returned invalid JSON `{}`: {e}", resp.trim()))
    }

    fn quit(mut self) {
        let _ = writeln!(self.stdin, "{{\"op\":\"quit\"}}");
        let _ = self.stdin.flush();
        drop(self.stdin);
        let _ = self.child.wait();
    }
}

#[derive(Clone)]
struct DrivenStep {
    action: String,
    args: Vec<Value>,
}

// ---------------------------------------------------------------------------
// Single test execution (dispatches `trace` or `drive`, locally or on cloud)
// ---------------------------------------------------------------------------

fn run_one_cloud(
    item: &DiscoveredTest,
    args: &TestArgs,
    entry_bins: &HashMap<String, String>,
    client: &mut crate::cloud_cmd::CloudClient,
) -> TestResultJson {
    let spec_str = item.spec.to_string_lossy().into_owned();
    let started = Instant::now();

    let seed_range = match resolve_seed_range(args, item.test.seeds) {
        Ok(r) => r,
        Err(e) => return make_err(&spec_str, &item.test, "error", e, None, 0, started),
    };
    let seed_start = *seed_range.start();
    let seed_last = *seed_range.end();
    if seed_last > crate::cloud_cmd::MAX_CLOUD_SEED {
        return make_err(
            &spec_str,
            &item.test,
            "error",
            format!(
                "cloud seed {seed_last} exceeds maximum safe JS integer seed {} ((2^53) - 2); pass `--local` for 64-bit seeds",
                crate::cloud_cmd::MAX_CLOUD_SEED
            ),
            None,
            0,
            started,
        );
    }
    let seed_end = seed_last + 1;

    enum PreparedSnapshot {
        None,
        RemoteId(String),
        LocalFile { bytes: Vec<u8>, label: Option<String> },
    }

    let prepared_snapshot = match args.snapshot.as_deref() {
        None => PreparedSnapshot::None,
        Some(raw) if crate::cloud_cmd::is_local_snapshot_path(raw) => {
            match crate::cloud_cmd::prepare_local_snapshot(Path::new(raw)) {
                Ok((bytes, label)) => PreparedSnapshot::LocalFile { bytes, label },
                Err(e) => return make_err(&spec_str, &item.test, "error", e, None, 0, started),
            }
        }
        Some(raw) => {
            if !crate::cloud_cmd::is_valid_snapshot_id(raw) {
                return make_err(
                    &spec_str,
                    &item.test,
                    "error",
                    format!(
                        "invalid --snapshot value `{raw}`: expected an existing `.snap` file path or a cloud snapshot ID matching `[A-Za-z0-9_-]{{8,128}}`"
                    ),
                    None,
                    0,
                    started,
                );
            }
            PreparedSnapshot::RemoteId(raw.to_owned())
        }
    };

    let project_dir = project_root_for(&item.spec);

    let crate::cloud_cmd::CollectedTestArtifacts {
        artifacts,
        remote_spec,
        remote_root,
        remote_entry_bins,
    } = match crate::cloud_cmd::collect_test_artifacts(
        &item.spec,
        &project_dir,
        &item.test.entry,
        &item.test.runtime,
        &item.test.args,
        &args.bundles,
        entry_bins,
        args.root.as_deref(),
    ) {
        Ok(v) => v,
        Err(e) => return make_err(&spec_str, &item.test, "error", e, None, 0, started),
    };

    let files = match client.sync_artifacts(&artifacts) {
        Ok(f) => f,
        Err(e) => return make_err(&spec_str, &item.test, "error", e, None, 0, started),
    };

    let snapshot_id = match prepared_snapshot {
        PreparedSnapshot::None => None,
        PreparedSnapshot::RemoteId(id) => Some(id),
        PreparedSnapshot::LocalFile { bytes, label } => {
            match client.upload_snapshot(&bytes, label.as_deref()) {
                Ok(id) => Some(id),
                Err(e) => return make_err(&spec_str, &item.test, "error", e, None, 0, started),
            }
        }
    };

    let single_seed = args.seed.is_some();
    let steps = args.steps.unwrap_or(item.test.steps);

    let req = crate::cloud_cmd::CloudTestRequest {
        files,
        spec: remote_spec,
        test_name: item.test.name.clone(),
        runtime: item.test.runtime.clone(),
        mode: item.test.mode.as_str().to_owned(),
        seed_start,
        seed_end,
        steps,
        root: remote_root,
        shards: args.shards,
        stop_on_fail: true,
        expect: item.test.expect.as_str(),
        coverage: item.test.coverage.as_str().to_owned(),
        single_seed,
        snapshot_id,
        instance_type: args.instance_type.clone(),
        pool: args.pool.clone(),
        entry_bins: remote_entry_bins,
        runtime_cmds: args.runtime_cmds.clone(),
        node: args.node.clone(),
        tags: args.tags.clone(),
        min_spock_version: args.min_spock_version.clone(),
        r#async: true,
    };

    let resp = match client.run_test(&req) {
        Ok(r) => r,
        Err(e) => return make_err(&spec_str, &item.test, "error", e, None, 0, started),
    };

    let mut result: TestResultJson = match serde_json::from_value(resp.result) {
        Ok(r) => r,
        Err(e) => {
            return make_err(
                &spec_str,
                &item.test,
                "error",
                format!("invalid cloud test result payload: {e}"),
                None,
                0,
                started,
            );
        }
    };

    // Preserve local spec path so copy-pasted replay commands work from the user's cwd.
    result.spec = spec_str;
    result
}

fn run_one(
    item: &DiscoveredTest,
    args: &TestArgs,
    entry_bins: &HashMap<String, String>,
    runtime_cmds: &HashMap<String, String>,
    color: bool,
) -> TestResultJson {
    let spec_str = item.spec.to_string_lossy().into_owned();
    let started = Instant::now();

    let (source, program) =
        match load_with_root(&spec_str, Some(&item.test.model), args.root.as_deref(), color) {
            Ok(loaded) => loaded,
            Err(not) => {
                return make_err(&spec_str, &item.test, "error", not.text, None, 0, started);
            }
        };

    let mut session = match Session::open(&program, &Options::default()) {
        Ok(s) => s,
        Err(e) => {
            return make_err(&spec_str, &item.test, "error", format!("{e:?}"), None, 0, started);
        }
    };

    let seed_range = match resolve_seed_range(args, item.test.seeds) {
        Ok(r) => r,
        Err(e) => return make_err(&spec_str, &item.test, "error", e, None, 0, started),
    };
    let steps = args.steps.unwrap_or(item.test.steps);

    let entry_env_override = std::env::var(format!(
        "SPOCK_ENTRY_BIN_{}",
        item.test
            .entry
            .chars()
            .map(|c| if c.is_ascii_alphanumeric() { c.to_ascii_uppercase() } else { '_' })
            .collect::<String>()
    ))
    .ok()
    .is_some_and(|v| !v.is_empty());

    let use_in_process_bunkerd = item.test.mode == TestMode::Dst
        && item.test.runtime == "bunkerd"
        && !entry_env_override
        && !entry_bins.contains_key(&item.test.entry)
        && !runtime_cmds.contains_key(&item.test.runtime);

    if use_in_process_bunkerd {
        let project_dir = project_root_for(&item.spec);
        let base_dir = item
            .spec
            .parent()
            .filter(|dir| {
                let entry_path = std::path::Path::new(&item.test.entry);
                !entry_path.is_absolute() && dir.join(entry_path).is_file()
            })
            .map(std::path::Path::to_path_buf)
            .unwrap_or(project_dir);
        let runner = match spock_cli::dst_bunkerd::BunkerdSeedRunner::new(
            &base_dir,
            &item.test.entry,
            item.test.driver.as_deref(),
        ) {
            Ok(b) => DstRunner::Bunkerd(b),
            Err(e) => return make_err(&spec_str, &item.test, "error", e, None, 0, started),
        };
        return run_dst_mode(
            &spec_str,
            &source,
            &program,
            &mut session,
            &item.test,
            runner,
            seed_range,
            steps,
            args.seed.is_some(),
            color,
            started,
        );
    }

    let launch = match resolve_launch(&item.spec, &item.test, entry_bins, runtime_cmds) {
        Ok(l) => l,
        Err(e) => return make_err(&spec_str, &item.test, "error", e, None, 0, started),
    };

    match item.test.mode {
        TestMode::Dst => run_dst_mode(
            &spec_str,
            &source,
            &program,
            &mut session,
            &item.test,
            DstRunner::Process(Worker::new(launch)),
            seed_range,
            steps,
            args.seed.is_some(),
            color,
            started,
        ),
        TestMode::Drive => run_drive_mode(
            &spec_str,
            &source,
            &program,
            &mut session,
            &item.test,
            &launch,
            seed_range,
            steps,
            args.seed.is_some(),
            color,
            started,
        ),
    }
}

fn resolve_seed_range(
    args: &TestArgs,
    default_seeds: u64,
) -> Result<std::ops::RangeInclusive<u64>, String> {
    if let Some(s) = args.seed {
        return Ok(s..=s);
    }
    let count = args.seeds.unwrap_or(default_seeds);
    if count == 0 {
        return Err("`--seeds` must be at least 1".to_owned());
    }
    let start = args.seed_start;
    let end = start.checked_add(count - 1).ok_or_else(|| {
        format!("seed range overflow: `--seed-start {start}` + `--seeds {count}` exceeds u64::MAX")
    })?;
    Ok(start..=end)
}

#[allow(clippy::too_many_arguments)]
fn run_dst_mode(
    spec_str: &str,
    source: &str,
    program: &Program,
    session: &mut Session,
    test: &ResolvedTest,
    mut worker: DstRunner,
    seed_range: std::ops::RangeInclusive<u64>,
    steps: u64,
    single_seed: bool,
    color: bool,
    started: Instant,
) -> TestResultJson {
    let faults = test.faults.as_map();
    let leaf_actions = spock_engine::trace::step_actions(program);
    let spec_fields = spock_report::json::state_field_paths(program);
    let mut seen_actions: BTreeSet<String> = BTreeSet::new();
    let mut seen_fields: BTreeSet<String> = BTreeSet::new();
    let mut coverage_complete = leaf_actions.is_empty() && spec_fields.is_empty();
    let mut seeds_run = 0u64;

    let sources = Sources { spec: spec_str, source, program, files: &spock_report::Disk, color };

    for seed in seed_range {
        seeds_run += 1;
        let ndjson = match worker.run_seed(&test.entry, seed, steps, &faults) {
            Ok(t) => t,
            Err(err) => {
                return make_err(spec_str, test, "error", err, Some(seed), seeds_run, started);
            }
        };
        let trace_name = format!("{}#seed={seed}", test.name);
        let trace = match spock_types::trace(program, &trace_name, &ndjson) {
            Ok(t) => t,
            Err(diags) => {
                let rendered = spock_report::diagnostics(&diags, &trace_name, &ndjson, color);
                return make_err(spec_str, test, "error", rendered, Some(seed), seeds_run, started);
            }
        };

        let report = session.validate(&trace);
        match &report.outcome {
            Outcome::Matches { behavior } => {
                if !coverage_complete {
                    let cov = TraceCoverage::of(program, &trace, behavior);
                    seen_actions.extend(cov.actions);
                    seen_fields.extend(cov.observed_fields);
                    coverage_complete = leaf_actions.iter().all(|a| seen_actions.contains(a))
                        && spec_fields.iter().all(|f| seen_fields.contains(f));
                }
            }
            Outcome::InvariantViolated { name: inv_name, .. } => {
                record_outcome_coverage(
                    program,
                    &trace,
                    &report.outcome,
                    &mut seen_actions,
                    &mut seen_fields,
                );
                let actual = format!("invariant({inv_name})");
                let passed = matches_expect(&test.expect, &actual, Some(inv_name), None);
                let detail = if passed {
                    None
                } else {
                    let tf = TraceFile { path: &trace_name, text: &ndjson, trace: &trace };
                    Some(spock_report::trace(&sources, &tf, &report))
                };
                return finish_result(
                    spec_str.to_owned(),
                    test,
                    passed,
                    actual,
                    seeds_run,
                    Some(seed),
                    None,
                    None,
                    started,
                    &seen_actions,
                    &leaf_actions,
                    &seen_fields,
                    &spec_fields,
                    detail,
                );
            }
            Outcome::PropertyViolated { name: prop_name, .. } => {
                record_outcome_coverage(
                    program,
                    &trace,
                    &report.outcome,
                    &mut seen_actions,
                    &mut seen_fields,
                );
                let actual = format!("property({prop_name})");
                let passed = matches_expect(&test.expect, &actual, None, Some(prop_name));
                let detail = if passed {
                    None
                } else {
                    let tf = TraceFile { path: &trace_name, text: &ndjson, trace: &trace };
                    Some(spock_report::trace(&sources, &tf, &report))
                };
                return finish_result(
                    spec_str.to_owned(),
                    test,
                    passed,
                    actual,
                    seeds_run,
                    Some(seed),
                    None,
                    None,
                    started,
                    &seen_actions,
                    &leaf_actions,
                    &seen_fields,
                    &spec_fields,
                    detail,
                );
            }
            Outcome::Diverges { .. } => {
                record_outcome_coverage(
                    program,
                    &trace,
                    &report.outcome,
                    &mut seen_actions,
                    &mut seen_fields,
                );
                let actual = "diverges".to_owned();
                let passed = matches!(test.expect, TestExpect::Diverges);
                let detail = if passed {
                    None
                } else {
                    let tf = TraceFile { path: &trace_name, text: &ndjson, trace: &trace };
                    Some(spock_report::trace(&sources, &tf, &report))
                };
                return finish_result(
                    spec_str.to_owned(),
                    test,
                    passed,
                    actual,
                    seeds_run,
                    Some(seed),
                    None,
                    None,
                    started,
                    &seen_actions,
                    &leaf_actions,
                    &seen_fields,
                    &spec_fields,
                    detail,
                );
            }
            Outcome::Error { message, .. } => {
                return make_err(
                    spec_str,
                    test,
                    "error",
                    message.clone(),
                    Some(seed),
                    seeds_run,
                    started,
                );
            }
        }
    }

    finish_after_sweep(
        spec_str,
        test,
        seeds_run,
        single_seed,
        started,
        &seen_actions,
        &leaf_actions,
        &seen_fields,
        &spec_fields,
    )
}

#[allow(clippy::too_many_arguments)]
fn run_drive_mode(
    spec_str: &str,
    source: &str,
    program: &Program,
    session: &mut Session,
    test: &ResolvedTest,
    launch: &LaunchSpec,
    seed_range: std::ops::RangeInclusive<u64>,
    steps: u64,
    single_seed: bool,
    color: bool,
    started: Instant,
) -> TestResultJson {
    let mut driver = match DriveProc::spawn(launch) {
        Ok(d) => d,
        Err(e) => return make_err(spec_str, test, "error", e, None, 0, started),
    };

    let faults = test.faults.as_map();
    let leaf_actions = spock_engine::trace::step_actions(program);
    let spec_fields = spock_report::json::state_field_paths(program);
    let mut seen_actions: BTreeSet<String> = BTreeSet::new();
    let mut seen_fields: BTreeSet<String> = BTreeSet::new();
    let mut seeds_run = 0u64;
    // The model's inputs and their wire representation are the same for every
    // seed. Preserve catalog order so sampling consumes exactly the same RNG stream.
    let mut input_catalog = Vec::new();
    if test.disabled_every.is_some_and(|every| every > 0) {
        for input in session.input_catalog(512).unwrap_or_default() {
            let args: Vec<_> =
                input.args.iter().map(|v| spock_report::json::value_json(program, v)).collect();
            let key = (input.action_name, serde_json::to_string(&args).unwrap_or_default());
            input_catalog.push((key, args));
        }
    }

    let sources = Sources { spec: spec_str, source, program, files: &spock_report::Disk, color };

    for seed in seed_range {
        seeds_run += 1;
        let mut rng = seed ^ 0x9e37_79b9_7f4a_7c15;
        session.reset();
        let mut ndjson_lines: Vec<String> = Vec::new();
        let mut taken_steps: Vec<DrivenStep> = Vec::new();
        // Coverage totals span the sweep. Decisions must depend only on this
        // seed so the printed single-seed replay follows the same trajectory.
        let mut action_hits: HashMap<String, usize> = HashMap::new();
        let mut state_action_hits: HashMap<(u64, String), usize> = HashMap::new();
        let mut unsupported: BTreeSet<(String, String)> = BTreeSet::new();

        let init_resp = match driver.exchange(&json!({
            "op": "reset",
            "run": seeds_run - 1,
            "seed": seed,
            "faults": faults,
        })) {
            Ok(v) => v,
            Err(err) => {
                driver.quit();
                return make_err(spec_str, test, "error", err, Some(seed), seeds_run, started);
            }
        };
        if let Some(err_msg) = driver_error(&init_resp) {
            driver.quit();
            return make_err(
                spec_str,
                test,
                "error",
                format!("driver reset error: {err_msg}"),
                Some(seed),
                seeds_run,
                started,
            );
        }

        let mut cur_state_hash = state_json_hash(&init_resp);
        let init_event_json = build_drive_event(program, None, None, &init_resp);
        ndjson_lines.push(init_event_json.clone());
        let init_event =
            match spock_types::trace_json_event(program, "<drive>", &init_event_json, 1, true) {
                Ok(ev) => ev,
                Err(diag) => {
                    driver.quit();
                    let rendered =
                        spock_report::diagnostics(&[diag], "drive", &init_event_json, color);
                    return make_err(
                        spec_str,
                        test,
                        "error",
                        rendered,
                        Some(seed),
                        seeds_run,
                        started,
                    );
                }
            };
        if let Err(init_rep) = session.push(&init_event) {
            driver.quit();
            let ndjson = ndjson_lines.join("\n");
            let trace_name = format!("{}#seed={seed}", test.name);
            return handle_drive_failure(
                &sources,
                spec_str,
                test,
                &trace_name,
                &ndjson,
                &init_rep,
                seeds_run,
                seed,
                None,
                None,
                started,
                &seen_actions,
                &leaf_actions,
                &seen_fields,
                &spec_fields,
            );
        }

        let mut failed_outcome: Option<(Vec<DrivenStep>, String, spock_engine::trace::Report)> =
            None;

        for _ in 0..steps {
            let all_candidates = match session.enabled_steps_classified(128) {
                Ok(c) => c,
                Err(err) => {
                    driver.quit();
                    return make_err(
                        spec_str,
                        test,
                        "error",
                        format!("{err:?}"),
                        Some(seed),
                        seeds_run,
                        started,
                    );
                }
            };

            // F0022 refusal probe: roughly every `disabled_every` steps, send a strictly-disabled
            // (`Enablement::None`) input and verify the driver refuses it without mutating state.
            if let Some(every) = test.disabled_every
                && every > 0
                && splitmix64(&mut rng).is_multiple_of(every)
                && !input_catalog.is_empty()
            {
                let enabled_keys: BTreeSet<(String, String)> = all_candidates
                    .iter()
                    .map(|c| {
                        let wire: Vec<Value> = c
                            .args
                            .iter()
                            .map(|v| spock_report::json::value_json(program, v))
                            .collect();
                        (c.action_name.clone(), serde_json::to_string(&wire).unwrap_or_default())
                    })
                    .collect();
                let disabled_cands: Vec<_> = input_catalog
                    .iter()
                    .filter(|(key, _)| !enabled_keys.contains(key) && !unsupported.contains(key))
                    .collect();
                if !disabled_cands.is_empty() {
                    let pick = (splitmix64(&mut rng) as usize) % disabled_cands.len();
                    let (probe_key, probe_args) = disabled_cands[pick];
                    let probe_action = probe_key.0.as_str();
                    let probe_resp = match driver.exchange(&json!({
                        "op": "step",
                        "action": probe_action,
                        "args": probe_args,
                    })) {
                        Ok(v) => v,
                        Err(err) => {
                            driver.quit();
                            return make_err(
                                spec_str,
                                test,
                                "error",
                                err,
                                Some(seed),
                                seeds_run,
                                started,
                            );
                        }
                    };
                    let outcome = match step_outcome(&probe_resp, probe_action) {
                        Ok(outcome) => outcome,
                        Err(err) => {
                            driver.quit();
                            return make_err(
                                spec_str,
                                test,
                                "error",
                                err,
                                Some(seed),
                                seeds_run,
                                started,
                            );
                        }
                    };
                    if outcome == StepOutcome::Unsupported {
                        unsupported.insert(probe_key.clone());
                        continue;
                    }
                    if outcome == StepOutcome::Refused {
                        // Refusal accepted: if driver returned state, verify refusal changed
                        // nothing and retain the observation to constrain future steps.
                        if let Some(st) = probe_resp.get("state") {
                            let mark = session.mark();
                            let stutter_line = json!({ "state": st }).to_string();
                            match spock_types::trace_json_event(
                                program,
                                "<drive>",
                                &stutter_line,
                                (ndjson_lines.len() + 1) as u32,
                                false,
                            ) {
                                Ok(ev) => match session.push_stutter(&ev) {
                                    Ok(_) => {
                                        ndjson_lines.push(stutter_line);
                                        cur_state_hash = state_json_hash(&probe_resp);
                                    }
                                    Err(rep) => {
                                        session.rewind(mark);
                                        let mut fail_lines = ndjson_lines.clone();
                                        fail_lines.push(stutter_line);
                                        failed_outcome =
                                            Some((taken_steps.clone(), fail_lines.join("\n"), rep));
                                        break;
                                    }
                                },
                                Err(diag) => {
                                    session.rewind(mark);
                                    driver.quit();
                                    let rendered = spock_report::diagnostics(
                                        &[diag],
                                        "drive",
                                        &stutter_line,
                                        color,
                                    );
                                    return make_err(
                                        spec_str,
                                        test,
                                        "error",
                                        rendered,
                                        Some(seed),
                                        seeds_run,
                                        started,
                                    );
                                }
                            }
                        }
                        continue;
                    }
                    // Driver accepted (`took`) a strictly-disabled action! Push to fail with diverges.
                    let event_json = build_drive_event(
                        program,
                        Some(probe_action),
                        Some(probe_args),
                        &probe_resp,
                    );
                    let event = match spock_types::trace_json_event(
                        program,
                        "<drive>",
                        &event_json,
                        (ndjson_lines.len() + 1) as u32,
                        false,
                    ) {
                        Ok(event) => event,
                        Err(diag) => {
                            driver.quit();
                            let rendered =
                                spock_report::diagnostics(&[diag], "drive", &event_json, color);
                            return make_err(
                                spec_str,
                                test,
                                "error",
                                rendered,
                                Some(seed),
                                seeds_run,
                                started,
                            );
                        }
                    };
                    ndjson_lines.push(event_json);
                    taken_steps.push(DrivenStep {
                        action: probe_action.to_owned(),
                        args: probe_args.clone(),
                    });
                    if let Err(rep) = session.push(&event) {
                        failed_outcome = Some((taken_steps.clone(), ndjson_lines.join("\n"), rep));
                        break;
                    }
                    continue;
                }
            }

            let mut candidates = all_candidates;
            if !unsupported.is_empty() {
                candidates.retain(|c| {
                    let wire: Vec<Value> =
                        c.args.iter().map(|v| spock_report::json::value_json(program, v)).collect();
                    let key =
                        (c.action_name.clone(), serde_json::to_string(&wire).unwrap_or_default());
                    !unsupported.contains(&key)
                });
            }
            if candidates.is_empty() {
                break;
            }
            let chosen = match test.strategy {
                DriveStrategy::Random => {
                    let pick = (splitmix64(&mut rng) as usize) % candidates.len();
                    &candidates[pick]
                }
                DriveStrategy::Coverage => {
                    // 20% epsilon-random exploration so seeds diverge into deeper states,
                    // while prioritizing unseen actions first, then least-tried (state, action).
                    if splitmix64(&mut rng).is_multiple_of(5) {
                        let pick = (splitmix64(&mut rng) as usize) % candidates.len();
                        &candidates[pick]
                    } else {
                        let unseen: Vec<usize> = candidates
                            .iter()
                            .enumerate()
                            .filter(|(_, c)| *action_hits.get(&c.action_name).unwrap_or(&0) == 0)
                            .map(|(i, _)| i)
                            .collect();
                        if !unseen.is_empty() {
                            let pick = unseen[(splitmix64(&mut rng) as usize) % unseen.len()];
                            &candidates[pick]
                        } else {
                            let mut best_score = (usize::MAX, usize::MAX);
                            let mut best: Vec<usize> = Vec::new();
                            for (i, c) in candidates.iter().enumerate() {
                                let sa_hits = *state_action_hits
                                    .get(&(cur_state_hash, c.action_name.clone()))
                                    .unwrap_or(&0);
                                let g_hits = *action_hits.get(&c.action_name).unwrap_or(&0);
                                let score = (sa_hits, g_hits);
                                if score < best_score {
                                    best_score = score;
                                    best.clear();
                                    best.push(i);
                                } else if score == best_score {
                                    best.push(i);
                                }
                            }
                            let pick = best[(splitmix64(&mut rng) as usize) % best.len()];
                            &candidates[pick]
                        }
                    }
                }
            };
            *state_action_hits.entry((cur_state_hash, chosen.action_name.clone())).or_insert(0) +=
                1;

            let step_args: Vec<Value> =
                chosen.args.iter().map(|v| spock_report::json::value_json(program, v)).collect();
            let step_args_key = || serde_json::to_string(&step_args).unwrap_or_default();
            let driver_resp = match driver.exchange(&json!({
                "op": "step",
                "action": chosen.action_name,
                "args": step_args,
            })) {
                Ok(v) => v,
                Err(err) => {
                    driver.quit();
                    return make_err(spec_str, test, "error", err, Some(seed), seeds_run, started);
                }
            };
            let outcome = match step_outcome(&driver_resp, &chosen.action_name) {
                Ok(outcome) => outcome,
                Err(err) => {
                    driver.quit();
                    return make_err(spec_str, test, "error", err, Some(seed), seeds_run, started);
                }
            };
            if outcome == StepOutcome::Unsupported {
                unsupported.insert((chosen.action_name.clone(), step_args_key()));
                continue;
            }
            if outcome == StepOutcome::Refused {
                if !session.has_hidden() && chosen.enablement == Enablement::All {
                    let prefix_ndjson = ndjson_lines.join("\n");
                    if let Ok(trace) = spock_types::trace(program, "<prefix>", &prefix_ndjson)
                        && let Ok(behavior) = session.behavior()
                    {
                        let cov = TraceCoverage::of(program, &trace, &behavior);
                        seen_actions.extend(cov.actions);
                        seen_fields.extend(cov.observed_fields);
                    }
                    driver.quit();
                    let actual = "refused_enabled".to_owned();
                    let passed = matches_expect(&test.expect, &actual, None, None);
                    let detail = if passed {
                        None
                    } else {
                        Some(format!(
                            "driver refused `{}`({}) which is enabled in every candidate model state",
                            chosen.action_name,
                            step_args_key()
                        ))
                    };
                    return finish_result(
                        spec_str.to_owned(),
                        test,
                        passed,
                        actual,
                        seeds_run,
                        Some(seed),
                        None,
                        None,
                        started,
                        &seen_actions,
                        &leaf_actions,
                        &seen_fields,
                        &spec_fields,
                        detail,
                    );
                }
                if let Some(st) = driver_resp.get("state") {
                    let mark = session.mark();
                    let stutter_line = json!({ "state": st }).to_string();
                    match spock_types::trace_json_event(
                        program,
                        "<drive>",
                        &stutter_line,
                        (ndjson_lines.len() + 1) as u32,
                        false,
                    ) {
                        Ok(ev) => match session.push_stutter(&ev) {
                            Ok(_) => {
                                ndjson_lines.push(stutter_line);
                                cur_state_hash = state_json_hash(&driver_resp);
                            }
                            Err(rep) => {
                                session.rewind(mark);
                                let mut fail_lines = ndjson_lines.clone();
                                fail_lines.push(stutter_line);
                                failed_outcome =
                                    Some((taken_steps.clone(), fail_lines.join("\n"), rep));
                                break;
                            }
                        },
                        Err(diag) => {
                            session.rewind(mark);
                            driver.quit();
                            let rendered =
                                spock_report::diagnostics(&[diag], "drive", &stutter_line, color);
                            return make_err(
                                spec_str,
                                test,
                                "error",
                                rendered,
                                Some(seed),
                                seeds_run,
                                started,
                            );
                        }
                    }
                }
                continue;
            }
            cur_state_hash = state_json_hash(&driver_resp);

            // F0022 mid-call `saw` check: verify every intermediate state observed mid-call and
            // that the final post-call state follows from the last intermediate state.
            if let Some(saw_states) = driver_resp.get("saw").and_then(Value::as_array)
                && !saw_states.is_empty()
            {
                let mark = session.mark();
                // Append observations speculatively alongside the session checkpoint.
                // Copy the prefix only if we need it for a failure report.
                let prefix_len = ndjson_lines.len();
                let mut saw_rep = None;
                for state in saw_states.iter().chain(driver_resp.get("state")) {
                    let line = json!({ "state": state }).to_string();
                    let line_no = (ndjson_lines.len() + 1) as u32;
                    let event = match spock_types::trace_json_event(
                        program, "<drive>", &line, line_no, false,
                    ) {
                        Ok(ev) => ev,
                        Err(diag) => {
                            session.rewind(mark);
                            driver.quit();
                            let rendered =
                                spock_report::diagnostics(&[diag], "drive", &line, color);
                            return make_err(
                                spec_str,
                                test,
                                "error",
                                rendered,
                                Some(seed),
                                seeds_run,
                                started,
                            );
                        }
                    };
                    ndjson_lines.push(line);
                    if let Err(rep) = session.push(&event) {
                        saw_rep = Some((ndjson_lines.join("\n"), rep));
                        break;
                    }
                }
                session.rewind(mark);
                ndjson_lines.truncate(prefix_len);
                if let Some((saw_ndjson, rep)) = saw_rep {
                    taken_steps
                        .push(DrivenStep { action: chosen.action_name.clone(), args: step_args });
                    failed_outcome = Some((taken_steps.clone(), saw_ndjson, rep));
                    break;
                }
            }

            let event_json = build_drive_event(
                program,
                Some(&chosen.action_name),
                Some(&step_args),
                &driver_resp,
            );
            taken_steps.push(DrivenStep { action: chosen.action_name.clone(), args: step_args });
            *action_hits.entry(chosen.action_name.clone()).or_insert(0) += 1;

            let ev = match spock_types::trace_json_event(
                program,
                "<drive>",
                &event_json,
                (ndjson_lines.len() + 1) as u32,
                false,
            ) {
                Ok(ev) => ev,
                Err(diag) => {
                    driver.quit();
                    let rendered = spock_report::diagnostics(&[diag], "drive", &event_json, color);
                    return make_err(
                        spec_str,
                        test,
                        "error",
                        rendered,
                        Some(seed),
                        seeds_run,
                        started,
                    );
                }
            };
            ndjson_lines.push(event_json);
            if let Err(rep) = session.push(&ev) {
                failed_outcome = Some((taken_steps.clone(), ndjson_lines.join("\n"), rep));
                break;
            }
        }

        if let Some((steps_before_shrink, mut ndjson, mut rep)) = failed_outcome {
            // Record coverage observed along the valid prefix before failing.
            if let Ok(trace) = spock_types::trace(program, "<drive>", &ndjson) {
                record_outcome_coverage(
                    program,
                    &trace,
                    &rep.outcome,
                    &mut seen_actions,
                    &mut seen_fields,
                );
            }
            let orig_len = steps_before_shrink.len();
            let mut shrunk_len = None;
            if test.shrink
                && orig_len > 1
                && let Some((shrunk, shrunk_ndjson, shrunk_rep)) = shrink_driven(
                    program,
                    session,
                    &mut driver,
                    launch,
                    seed,
                    &faults,
                    &steps_before_shrink,
                    &rep.outcome,
                )
            {
                shrunk_len = Some(shrunk.len());
                ndjson = shrunk_ndjson;
                rep = shrunk_rep;
            }
            driver.quit();
            let trace_name = format!("{}#seed={seed}", test.name);
            return handle_drive_failure(
                &sources,
                spec_str,
                test,
                &trace_name,
                &ndjson,
                &rep,
                seeds_run,
                seed,
                shrunk_len.map(|_| orig_len),
                shrunk_len,
                started,
                &seen_actions,
                &leaf_actions,
                &seen_fields,
                &spec_fields,
            );
        }

        // Use the actual session witness. Revalidating unnamed refusal observations
        // as ordinary trace events could credit a step the driver never took.
        let ndjson = ndjson_lines.join("\n");
        let trace_name = format!("{}#seed={seed}", test.name);
        if let Ok(trace) = spock_types::trace(program, &trace_name, &ndjson) {
            let behavior = match session.behavior() {
                Ok(behavior) => behavior,
                Err(err) => {
                    driver.quit();
                    return make_err(
                        spec_str,
                        test,
                        "error",
                        format!("{err:?}"),
                        Some(seed),
                        seeds_run,
                        started,
                    );
                }
            };
            let cov = TraceCoverage::of(program, &trace, &behavior);
            seen_actions.extend(cov.actions);
            seen_fields.extend(cov.observed_fields);
        }
    }

    driver.quit();
    finish_after_sweep(
        spec_str,
        test,
        seeds_run,
        single_seed,
        started,
        &seen_actions,
        &leaf_actions,
        &seen_fields,
        &spec_fields,
    )
}

/// Accumulate coverage from the valid matched prefix of an already-validated trace outcome.
///
/// - On `Diverges`, reuses the matched `behavior` directly (never drops/revalidates NDJSON,
///   so trailing bad events after divergence do not zero out coverage).
/// - On `InvariantViolated` / `PropertyViolated`, excludes the violating final step so
///   violating transitions do not count as covered.
fn record_outcome_coverage(
    program: &Program,
    trace: &spock_ir::Trace,
    outcome: &Outcome,
    seen_actions: &mut BTreeSet<String>,
    seen_fields: &mut BTreeSet<String>,
) {
    let valid_behavior = match outcome {
        Outcome::Matches { behavior } => behavior.as_slice(),
        Outcome::Diverges { behavior, .. } | Outcome::Error { behavior, .. } => behavior.as_slice(),
        Outcome::InvariantViolated { behavior, .. }
        | Outcome::PropertyViolated { behavior, .. } => {
            &behavior[..behavior.len().saturating_sub(1)]
        }
    };
    if valid_behavior.is_empty() {
        return;
    }
    let cov = TraceCoverage::of_matched(program, trace, valid_behavior);
    seen_actions.extend(cov.actions);
    seen_fields.extend(cov.observed_fields);
}

fn shell_quote(s: &str) -> String {
    if !s.is_empty()
        && s.bytes().all(|b| {
            b.is_ascii_alphanumeric() || matches!(b, b'/' | b'.' | b'_' | b'-' | b':' | b'=')
        })
    {
        s.to_owned()
    } else {
        format!("'{}'", s.replace('\'', "'\\''"))
    }
}

fn format_replay(
    spec_str: &str,
    test_name: &str,
    seed: u64,
    steps: u64,
    local: bool,
    args: &TestArgs,
) -> String {
    let mut parts = vec![
        "spock".to_owned(),
        "test".to_owned(),
        shell_quote(spec_str),
        "--test".to_owned(),
        shell_quote(test_name),
    ];
    if local || args.cloud.local {
        parts.push("--local".to_owned());
    } else if args.cloud.cloud {
        parts.push("--cloud".to_owned());
    }
    parts.push("--seed".to_owned());
    parts.push(seed.to_string());
    parts.push("--steps".to_owned());
    parts.push(steps.to_string());
    if let Some(snapshot) = &args.snapshot {
        parts.push("--snapshot".to_owned());
        parts.push(shell_quote(snapshot));
    }
    for bundle in &args.bundles {
        parts.push("--bundle".to_owned());
        parts.push(shell_quote(&bundle.to_string_lossy()));
    }
    for kv in &args.entry_bins {
        parts.push("--entry-bin".to_owned());
        parts.push(shell_quote(kv));
    }
    for kv in &args.runtime_cmds {
        parts.push("--runtime-cmd".to_owned());
        parts.push(shell_quote(kv));
    }
    if let Some(root) = &args.root {
        parts.push("--root".to_owned());
        parts.push(shell_quote(&root.to_string_lossy()));
    }
    parts.join(" ")
}

fn driver_error(resp: &Value) -> Option<&str> {
    match resp.get("error")? {
        Value::String(message) => Some(message),
        _ if resp.get("state").is_some() => Some("expected a string for `error`"),
        _ => None, // A bare state may have a non-string field called error.
    }
}

#[derive(PartialEq, Eq)]
enum StepOutcome {
    Took,
    Refused,
    Unsupported,
}

fn step_outcome(resp: &Value, action: &str) -> Result<StepOutcome, String> {
    if let Some(err) = driver_error(resp) {
        return Err(format!("driver step error on `{action}`: {err}"));
    }
    // Only interpret response metadata strictly on the wrapped form. A bare
    // state object can have model fields named "outcome" or "saw".
    let wrapped = resp.get("state").is_some();
    if wrapped && resp.get("saw").is_some_and(|saw| !saw.is_array()) {
        return Err(format!("driver step `{action}`: expected an array for `saw`"));
    }
    match resp.get("outcome") {
        None => Ok(StepOutcome::Took),
        Some(v) if v == "took" => Ok(StepOutcome::Took),
        Some(v) if v == "refused" => Ok(StepOutcome::Refused),
        Some(v) if v == "unsupported" => Ok(StepOutcome::Unsupported),
        Some(v) if wrapped => Err(format!("driver step `{action}`: invalid `outcome` {v}")),
        Some(_) => Ok(StepOutcome::Took),
    }
}

fn state_json_hash(resp: &Value) -> u64 {
    let state = resp.get("state").unwrap_or(resp);
    let bytes = serde_json::to_vec(state).unwrap_or_default();
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for b in bytes {
        h ^= u64::from(b);
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

fn same_outcome_class(expected: &Outcome, got: &Outcome) -> bool {
    match (expected, got) {
        (Outcome::Diverges { .. }, Outcome::Diverges { .. }) => true,
        (
            Outcome::InvariantViolated { name: a, .. },
            Outcome::InvariantViolated { name: b, .. },
        ) => a == b,
        (Outcome::PropertyViolated { name: a, .. }, Outcome::PropertyViolated { name: b, .. }) => {
            a == b
        }
        _ => false,
    }
}

fn step_is_enabled(program: &Program, session: &mut Session, action: &str, args: &[Value]) -> bool {
    let Ok(enabled) = session.enabled_steps(256) else {
        return false;
    };
    enabled.iter().any(|cand| {
        cand.action_name == action
            && cand.args.len() == args.len()
            && cand
                .args
                .iter()
                .zip(args.iter())
                .all(|(v, expected)| spock_report::json::value_json(program, v) == *expected)
    })
}

/// Delta-debugging (`ddmin`) shrinker over a failing sequence of driven steps.
/// Pre-validates every step against model preconditions, truncates to the exact failing prefix,
/// preserves the original failure class, and respawns the driver if a probe crashes it.
/// Uses the shared `spock_cli::ddmin` engine verified by `specs/ddmin.spock`.
#[allow(clippy::too_many_arguments)]
fn shrink_driven(
    program: &Program,
    session: &mut Session,
    driver: &mut DriveProc,
    launch: &LaunchSpec,
    seed: u64,
    faults: &BTreeMap<&'static str, u8>,
    failing: &[DrivenStep],
    target_outcome: &Outcome,
) -> Option<(Vec<DrivenStep>, String, spock_engine::trace::Report)> {
    let outcome =
        spock_cli::ddmin::shrink(failing, spock_cli::ddmin::DEFAULT_MAX_ATTEMPTS, |candidate| {
            replay_driven(program, session, driver, launch, seed, faults, candidate, target_outcome)
                .map(|(prefix_len, ndjson, rep)| (prefix_len, (ndjson, rep)))
        });
    outcome.witness.map(|(ndjson, rep)| (outcome.best, ndjson, rep))
}

fn build_drive_event(
    program: &Program,
    action: Option<&str>,
    args: Option<&[Value]>,
    driver_resp: &Value,
) -> String {
    let mut obj = serde_json::Map::new();
    let act_name = match action {
        Some(a) => a.to_owned(),
        None => program
            .actions
            .get(program.model.init.index())
            .map(|a| a.name.clone())
            .unwrap_or_else(|| "init".into()),
    };
    obj.insert("action".into(), Value::String(act_name));
    if let Some(a) = args
        && !a.is_empty()
    {
        obj.insert("args".into(), Value::Array(a.to_vec()));
    }
    let state = driver_resp.get("state").cloned().unwrap_or_else(|| driver_resp.clone());
    obj.insert("state".into(), state);
    serde_json::to_string(&Value::Object(obj)).expect("event JSON")
}

#[allow(clippy::too_many_arguments)]
fn replay_driven(
    program: &Program,
    session: &mut Session,
    driver: &mut DriveProc,
    launch: &LaunchSpec,
    seed: u64,
    faults: &BTreeMap<&'static str, u8>,
    steps: &[DrivenStep],
    target_outcome: &Outcome,
) -> Option<(usize, String, spock_engine::trace::Report)> {
    session.reset();
    let reset_msg = json!({ "op": "reset", "run": 0, "seed": seed, "faults": faults });
    let init_resp = match driver.exchange(&reset_msg) {
        Ok(v) => v,
        Err(_) => {
            // Driver may have exited unexpectedly; respawn once and retry.
            *driver = DriveProc::spawn(launch).ok()?;
            driver.exchange(&reset_msg).ok()?
        }
    };
    if driver_error(&init_resp).is_some() {
        return None;
    }
    let mut lines = vec![build_drive_event(program, None, None, &init_resp)];
    let init_ev = spock_types::trace_json_event(program, "<drive>", &lines[0], 1, true).ok()?;
    if let Err(init_rep) = session.push(&init_ev) {
        return same_outcome_class(target_outcome, &init_rep.outcome)
            .then(|| (0, lines.join("\n"), init_rep));
    }
    for (idx, step) in steps.iter().enumerate() {
        // Never send a spec-disabled action to the driver during shrinking.
        if !step_is_enabled(program, session, &step.action, &step.args) {
            return None;
        }
        let resp = match driver
            .exchange(&json!({ "op": "step", "action": step.action, "args": step.args }))
        {
            Ok(v) => v,
            Err(_) => {
                // Respawn so future shrink probes can still run cleanly.
                if let Ok(fresh) = DriveProc::spawn(launch) {
                    *driver = fresh;
                }
                return None;
            }
        };
        // Only taken actions belong to a replay candidate. A refusal or
        // unsupported input can include the unchanged state, which would look
        // like a divergent transition if attached to the requested action.
        if step_outcome(&resp, &step.action).ok()? != StepOutcome::Took {
            return None;
        }
        let line = build_drive_event(program, Some(&step.action), Some(&step.args), &resp);
        lines.push(line.clone());
        let ev = spock_types::trace_json_event(program, "<drive>", &line, (idx + 2) as u32, false)
            .ok()?;
        if let Err(rep) = session.push(&ev) {
            return same_outcome_class(target_outcome, &rep.outcome)
                .then(|| (idx + 1, lines.join("\n"), rep));
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn handle_drive_failure(
    sources: &Sources<'_>,
    spec_str: &str,
    test: &ResolvedTest,
    trace_name: &str,
    ndjson: &str,
    report: &spock_engine::trace::Report,
    seeds_run: u64,
    seed: u64,
    original_steps: Option<usize>,
    shrunk_steps: Option<usize>,
    started: Instant,
    seen_actions: &BTreeSet<String>,
    leaf_actions: &[String],
    seen_fields: &BTreeSet<String>,
    spec_fields: &[String],
) -> TestResultJson {
    let (actual, passed) = match &report.outcome {
        Outcome::InvariantViolated { name, .. } => {
            let actual = format!("invariant({name})");
            let passed = matches_expect(&test.expect, &actual, Some(name), None);
            (actual, passed)
        }
        Outcome::PropertyViolated { name, .. } => {
            let actual = format!("property({name})");
            let passed = matches_expect(&test.expect, &actual, None, Some(name));
            (actual, passed)
        }
        Outcome::Diverges { .. } => {
            ("diverges".to_owned(), matches!(test.expect, TestExpect::Diverges))
        }
        Outcome::Error { message, .. } => {
            return make_err(
                spec_str,
                test,
                "error",
                message.clone(),
                Some(seed),
                seeds_run,
                started,
            );
        }
        Outcome::Matches { .. } => ("ok".to_owned(), matches!(test.expect, TestExpect::Ok)),
    };

    let detail = if passed {
        None
    } else if let Ok(trace) = spock_types::trace(sources.program, trace_name, ndjson) {
        let tf = TraceFile { path: trace_name, text: ndjson, trace: &trace };
        Some(spock_report::trace(sources, &tf, report))
    } else {
        Some(format!("failed with `{actual}` on seed {seed}"))
    };

    finish_result(
        spec_str.to_owned(),
        test,
        passed,
        actual,
        seeds_run,
        Some(seed),
        original_steps,
        shrunk_steps,
        started,
        seen_actions,
        leaf_actions,
        seen_fields,
        spec_fields,
        detail,
    )
}

#[allow(clippy::too_many_arguments)]
fn finish_after_sweep(
    spec_str: &str,
    test: &ResolvedTest,
    seeds_run: u64,
    single_seed: bool,
    started: Instant,
    seen_actions: &BTreeSet<String>,
    leaf_actions: &[String],
    seen_fields: &BTreeSet<String>,
    spec_fields: &[String],
) -> TestResultJson {
    let missing_actions: Vec<String> =
        leaf_actions.iter().filter(|a| !seen_actions.contains(*a)).cloned().collect();
    let missing_fields: Vec<String> =
        spec_fields.iter().filter(|f| !seen_fields.contains(*f)).cloned().collect();

    let strict_failed = !single_seed
        && test.coverage == CoverageMode::Strict
        && (!missing_actions.is_empty() || !missing_fields.is_empty());

    let actual = if strict_failed { "coverage".to_owned() } else { "ok".to_owned() };
    let passed = matches_expect(&test.expect, &actual, None, None);
    let detail = if !passed && strict_failed {
        let mut parts = Vec::new();
        if !missing_actions.is_empty() {
            parts.push(format!("missing actions: [{}]", missing_actions.join(", ")));
        }
        if !missing_fields.is_empty() {
            parts.push(format!("missing fields: [{}]", missing_fields.join(", ")));
        }
        Some(format!(
            "coverage gate failed ({}); use `coverage = partial;` to opt out",
            parts.join("; ")
        ))
    } else if !passed {
        Some(format!(
            "expected `{}`, but all {seeds_run} seeds matched (`{actual}`)",
            test.expect.as_str()
        ))
    } else {
        None
    };

    finish_result(
        spec_str.to_owned(),
        test,
        passed,
        actual,
        seeds_run,
        None,
        None,
        None,
        started,
        seen_actions,
        leaf_actions,
        seen_fields,
        spec_fields,
        detail,
    )
}

fn splitmix64(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

fn make_err(
    spec_str: &str,
    test: &ResolvedTest,
    actual: &str,
    detail: String,
    failed_seed: Option<u64>,
    seeds_run: u64,
    started: Instant,
) -> TestResultJson {
    let secs = started.elapsed().as_secs_f64();
    let replay = None;
    TestResultJson {
        spec: spec_str.to_owned(),
        name: test.name.clone(),
        model: test.model.clone(),
        runtime: test.runtime.clone(),
        entry: test.entry.clone(),
        mode: test.mode.as_str().to_owned(),
        passed: false,
        expected: test.expect.as_str(),
        actual: actual.to_owned(),
        seeds_run,
        failed_seed,
        original_steps: None,
        shrunk_steps: None,
        seconds: secs,
        seeds_per_sec: if secs > 0.0 { seeds_run as f64 / secs } else { 0.0 },
        actions_covered: 0,
        actions_total: 0,
        fields_covered: 0,
        fields_total: 0,
        missing_actions: Vec::new(),
        missing_fields: Vec::new(),
        replay,
        detail: Some(detail),
    }
}

fn matches_expect(
    expect: &TestExpect,
    actual: &str,
    invariant_name: Option<&str>,
    property_name: Option<&str>,
) -> bool {
    match expect {
        TestExpect::Ok => actual == "ok",
        TestExpect::Diverges => actual == "diverges",
        TestExpect::RefusedEnabled => actual == "refused_enabled",
        TestExpect::Coverage => actual == "coverage",
        TestExpect::Invariant(None) => actual.starts_with("invariant("),
        TestExpect::Invariant(Some(want)) => {
            invariant_name.is_some_and(|got| got == want || got.ends_with(&format!("::{want}")))
        }
        TestExpect::Property(None) => actual.starts_with("property("),
        TestExpect::Property(Some(want)) => {
            property_name.is_some_and(|got| got == want || got.ends_with(&format!("::{want}")))
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn finish_result(
    spec: String,
    test: &ResolvedTest,
    passed: bool,
    actual: String,
    seeds_run: u64,
    failed_seed: Option<u64>,
    original_steps: Option<usize>,
    shrunk_steps: Option<usize>,
    started: Instant,
    seen_actions: &BTreeSet<String>,
    leaf_actions: &[String],
    seen_fields: &BTreeSet<String>,
    spec_fields: &[String],
    detail: Option<String>,
) -> TestResultJson {
    let secs = started.elapsed().as_secs_f64();
    let missing_actions: Vec<String> =
        leaf_actions.iter().filter(|a| !seen_actions.contains(*a)).cloned().collect();
    let missing_fields: Vec<String> =
        spec_fields.iter().filter(|f| !seen_fields.contains(*f)).cloned().collect();
    let replay = None;
    TestResultJson {
        spec,
        name: test.name.clone(),
        model: test.model.clone(),
        runtime: test.runtime.clone(),
        entry: test.entry.clone(),
        mode: test.mode.as_str().to_owned(),
        passed,
        expected: test.expect.as_str(),
        actual,
        seeds_run,
        failed_seed,
        original_steps,
        shrunk_steps,
        seconds: secs,
        seeds_per_sec: if secs > 0.0 { seeds_run as f64 / secs } else { 0.0 },
        actions_covered: seen_actions.len(),
        actions_total: leaf_actions.len(),
        fields_covered: seen_fields.len(),
        fields_total: spec_fields.len(),
        missing_actions,
        missing_fields,
        replay,
        detail,
    }
}

fn print_human_result(r: &TestResultJson) {
    let badge = if r.passed { "PASS" } else { "FAIL" };
    let shrunk = match (r.original_steps, r.shrunk_steps) {
        (Some(orig), Some(n)) => format!(", shrunk {orig} -> {n} step(s)"),
        (None, Some(n)) => format!(", shrunk to {n} step(s)"),
        _ => String::new(),
    };
    let extra = if r.expected != "ok" {
        format!(" [expected {} -> {}{shrunk}]", r.expected, r.actual)
    } else if !r.passed {
        format!(" [{}{shrunk}]", r.actual)
    } else {
        String::new()
    };
    let unit = match (r.mode.as_str(), r.seeds_run) {
        ("drive", 1) => "run",
        ("drive", _) => "runs",
        (_, 1) => "seed",
        (_, _) => "seeds",
    };
    println!(
        "{badge}  {}::{}  ({} {unit}, {:.0}/s, actions {}/{}, fields {}/{}){extra}",
        r.spec,
        r.name,
        r.seeds_run,
        r.seeds_per_sec,
        r.actions_covered,
        r.actions_total,
        r.fields_covered,
        r.fields_total,
    );
    if !r.passed {
        if let Some(detail) = &r.detail {
            for line in detail.lines() {
                println!("  {line}");
            }
        }
        if let Some(replay) = &r.replay {
            println!("  replay: {replay}");
        }
    }
}

// ---------------------------------------------------------------------------
// Runtime resolution
// ---------------------------------------------------------------------------

fn resolve_entry_bin_path(bin: &str, project_dir: &Path) -> String {
    let p = Path::new(bin);
    if p.is_absolute() {
        return bin.to_owned();
    }
    if let Ok(cwd) = std::env::current_dir() {
        let from_cwd = cwd.join(p);
        if from_cwd.exists() {
            return from_cwd.to_string_lossy().into_owned();
        }
    }
    let from_project = project_dir.join(p);
    if from_project.exists() {
        return from_project.to_string_lossy().into_owned();
    }
    if !bin.contains('/') && !bin.contains('\\') {
        return format!("./{bin}");
    }
    bin.to_owned()
}

fn dst_host_flags_disabled() -> bool {
    std::env::var("SPOCK_DST_DISABLE_HOST_FLAGS")
        .ok()
        .is_some_and(|v| matches!(v.trim().to_ascii_lowercase().as_str(), "1" | "true"))
}

fn resolve_launch(
    spec_path: &Path,
    test: &ResolvedTest,
    entry_bins: &HashMap<String, String>,
    runtime_cmds: &HashMap<String, String>,
) -> Result<LaunchSpec, String> {
    let project_dir = project_root_for(spec_path);

    if let Some(bin) = entry_bins.get(&test.entry) {
        return Ok(LaunchSpec {
            program: resolve_entry_bin_path(bin, &project_dir),
            args: test.args.clone(),
            cwd: None,
        });
    }
    let env_key = format!(
        "SPOCK_ENTRY_BIN_{}",
        test.entry
            .chars()
            .map(|c| if c.is_ascii_alphanumeric() { c.to_ascii_uppercase() } else { '_' })
            .collect::<String>()
    );
    if let Ok(bin) = std::env::var(&env_key)
        && !bin.is_empty()
    {
        return Ok(LaunchSpec {
            program: resolve_entry_bin_path(&bin, &project_dir),
            args: test.args.clone(),
            cwd: None,
        });
    }

    if let Some(cmd) = runtime_cmds.get(&test.runtime) {
        let parts: Vec<String> = cmd.split_whitespace().map(str::to_owned).collect();
        let Some((program, rest)) = parts.split_first() else {
            return Err(format!("--runtime-cmd for `{}` cannot be empty", test.runtime));
        };
        let mut args: Vec<String> = rest.to_vec();
        args.push(resolve_entry_path(&project_dir, &test.entry));
        args.extend(test.args.iter().cloned());
        return Ok(LaunchSpec { program: program.clone(), args, cwd: Some(project_dir) });
    }

    match test.runtime.as_str() {
        "exec" => {
            let p = resolve_entry_path(&project_dir, &test.entry);
            Ok(LaunchSpec { program: p, args: test.args.clone(), cwd: Some(project_dir) })
        }
        "rust" => {
            let mut spec = build_rust_entry(&project_dir, &test.entry)?;
            spec.args.extend(test.args.iter().cloned());
            Ok(spec)
        }
        "js" | "bun" | "node" => {
            let entry_abs = resolve_entry_path(&project_dir, &test.entry);
            if test.mode == TestMode::Drive {
                let is_ts = entry_abs.ends_with(".ts") || entry_abs.ends_with(".mts");
                let program = if test.runtime == "node" {
                    "node"
                } else if (test.runtime == "bun" || is_ts) && command_exists("bun") {
                    "bun"
                } else {
                    "node"
                };
                let mut args = vec![entry_abs];
                args.extend(test.args.iter().cloned());
                return Ok(LaunchSpec { program: program.into(), args, cwd: Some(project_dir) });
            }
            if test.runtime == "js"
                && let Some(plugin) = find_dst_plugin("js")
            {
                let mut args = vec![entry_abs];
                args.extend(test.args.iter().cloned());
                return Ok(LaunchSpec { program: plugin, args, cwd: Some(project_dir) });
            }
            let is_ts = entry_abs.ends_with(".ts") || entry_abs.ends_with(".mts");
            if test.runtime != "node" && (test.runtime == "bun" || is_ts) && command_exists("bun") {
                let mut args = vec!["-e".into(), EMBEDDED_JS_DRIVER.into(), "--".into(), entry_abs];
                args.extend(test.args.iter().cloned());
                return Ok(LaunchSpec { program: "bun".into(), args, cwd: Some(project_dir) });
            }
            let mut args = vec![
                "--input-type=module".into(),
                "-e".into(),
                EMBEDDED_JS_DRIVER.into(),
                "--".into(),
                entry_abs,
            ];
            args.extend(test.args.iter().cloned());
            Ok(LaunchSpec { program: "node".into(), args, cwd: Some(project_dir) })
        }
        "python" => {
            let entry_abs = resolve_entry_path(&project_dir, &test.entry);
            let py = find_python(&project_dir);
            if test.mode == TestMode::Drive {
                let mut args = vec!["-u".into(), entry_abs];
                args.extend(test.args.iter().cloned());
                return Ok(LaunchSpec { program: py, args, cwd: Some(project_dir) });
            }
            if let Some(plugin) = find_dst_plugin("python") {
                let mut args = vec![entry_abs];
                args.extend(test.args.iter().cloned());
                return Ok(LaunchSpec { program: plugin, args, cwd: Some(project_dir) });
            }
            let mut args = vec!["-u".into(), "-c".into(), EMBEDDED_PYTHON_DRIVER.into(), entry_abs];
            args.extend(test.args.iter().cloned());
            Ok(LaunchSpec { program: py, args, cwd: Some(project_dir) })
        }
        "ruby" => {
            let entry_abs = resolve_entry_path(&project_dir, &test.entry);
            if test.mode == TestMode::Drive {
                let mut args = vec![entry_abs];
                args.extend(test.args.iter().cloned());
                return Ok(LaunchSpec { program: "ruby".into(), args, cwd: Some(project_dir) });
            }
            let plugin = find_dst_plugin("ruby").unwrap_or_else(|| "spock-dst-ruby".into());
            let mut args = vec![entry_abs];
            args.extend(test.args.iter().cloned());
            Ok(LaunchSpec { program: plugin, args, cwd: Some(project_dir) })
        }
        "go" => {
            if let Some(plugin) = find_dst_plugin("go") {
                let mut args = vec![test.entry.clone()];
                args.extend(test.args.iter().cloned());
                return Ok(LaunchSpec { program: plugin, args, cwd: Some(project_dir) });
            }
            let entry_abs = resolve_entry_path(&project_dir, &test.entry);
            let mut args = vec!["run".into(), entry_abs];
            args.extend(test.args.iter().cloned());
            Ok(LaunchSpec { program: "go".into(), args, cwd: Some(project_dir) })
        }
        "beam" => {
            if let Some(plugin) = find_dst_plugin("beam") {
                let mut args = vec![test.entry.clone()];
                args.extend(test.args.iter().cloned());
                return Ok(LaunchSpec { program: plugin, args, cwd: Some(project_dir) });
            }
            let mut args = vec![
                "run".into(),
                "--no-start".into(),
                "-e".into(),
                EMBEDDED_ELIXIR_DRIVER.into(),
                "--".into(),
                test.entry.clone(),
            ];
            args.extend(test.args.iter().cloned());
            Ok(LaunchSpec { program: "mix".into(), args, cwd: Some(project_dir) })
        }
        "wasm" => {
            let disable_host_flags = dst_host_flags_disabled();
            let entry_arg = resolve_entry_path(&project_dir, &test.entry);
            if disable_host_flags && (test.entry.starts_with('-') || entry_arg.starts_with('-')) {
                return Err(format!(
                    "wasm test entry `{}` must not start with `-` when SPOCK_DST_DISABLE_HOST_FLAGS is enabled",
                    test.entry
                ));
            }
            if let Some(plugin) = find_dst_plugin("wasm") {
                let mut args = vec![entry_arg];
                if disable_host_flags {
                    args.push("--".into());
                }
                args.extend(test.args.iter().cloned());
                return Ok(LaunchSpec { program: plugin, args, cwd: Some(project_dir) });
            }
            // Built-in deterministic WASI DST host embedded in the `spock` binary.
            let exe = find_self_spock_binary();
            let mut args = vec!["x".into(), "dst-wasm".into(), entry_arg];
            if disable_host_flags {
                args.push("--".into());
            }
            args.extend(test.args.iter().cloned());
            Ok(LaunchSpec { program: exe, args, cwd: Some(project_dir) })
        }
        other => {
            let plugin = find_dst_plugin(other).unwrap_or_else(|| format!("spock-dst-{other}"));
            let entry_arg = resolve_entry_path(&project_dir, &test.entry);
            let mut args = vec![entry_arg];
            args.extend(test.args.iter().cloned());
            Ok(LaunchSpec { program: plugin, args, cwd: Some(project_dir) })
        }
    }
}

fn find_self_spock_binary() -> String {
    if let Ok(exe) = std::env::current_exe() {
        let stem = exe.file_stem().and_then(|s| s.to_str()).unwrap_or("");
        if stem == "spock" {
            return exe.display().to_string();
        }
        if let Some(dir) = exe.parent() {
            for d in [Some(dir), dir.parent()].into_iter().flatten() {
                let candidate = d.join(if cfg!(windows) { "spock.exe" } else { "spock" });
                if candidate.is_file() {
                    return candidate.display().to_string();
                }
            }
        }
    }
    "spock".into()
}

fn project_root_for(spec_path: &Path) -> PathBuf {
    let abs = std::fs::canonicalize(spec_path).unwrap_or_else(|_| spec_path.to_path_buf());
    let dir = abs.parent().unwrap_or_else(|| Path::new("."));
    for anc in dir.ancestors() {
        if anc.join("spock.toml").exists()
            || anc.join("Cargo.toml").exists()
            || anc.join("package.json").exists()
            || anc.join("mix.exs").exists()
            || anc.join("pyproject.toml").exists()
            || anc.join("go.mod").exists()
        {
            return anc.to_path_buf();
        }
    }
    // If the spec lives inside `<project>/spec/...` with no manifest file yet,
    // treat `<project>` as the project root.
    for anc in dir.ancestors() {
        if anc.file_name().is_some_and(|n| n == "spec")
            && let Some(parent) = anc.parent()
        {
            return parent.to_path_buf();
        }
    }
    dir.to_path_buf()
}

fn resolve_entry_path(project_dir: &Path, entry: &str) -> String {
    let p = Path::new(entry);
    if p.is_absolute() {
        return entry.to_owned();
    }
    let joined = project_dir.join(p);
    if joined.exists() {
        return joined.to_string_lossy().into_owned();
    }
    entry.to_owned()
}

fn find_dst_plugin(runtime: &str) -> Option<String> {
    let bin_name = if cfg!(windows) {
        format!("spock-dst-{runtime}.exe")
    } else {
        format!("spock-dst-{runtime}")
    };
    if let Ok(exe) = std::env::current_exe()
        && let Some(dir) = exe.parent()
    {
        for candidate_dir in [Some(dir), dir.parent()].into_iter().flatten() {
            let path = candidate_dir.join(&bin_name);
            if path.is_file() {
                return Some(path.to_string_lossy().into_owned());
            }
        }
    }
    if command_exists(&bin_name) {
        return Some(bin_name);
    }
    None
}

fn find_python(project_dir: &Path) -> String {
    let venv_rel = if cfg!(windows) {
        Path::new("Scripts").join("python.exe")
    } else {
        Path::new("bin").join("python")
    };
    if let Some(venv) = std::env::var_os("VIRTUAL_ENV") {
        let p = PathBuf::from(venv).join(&venv_rel);
        if p.is_file() {
            return p.to_string_lossy().into_owned();
        }
    }
    for dir_name in [".venv", "venv"] {
        let p = project_dir.join(dir_name).join(&venv_rel);
        if p.is_file() {
            return p.to_string_lossy().into_owned();
        }
    }
    if command_exists("python3") { "python3".into() } else { "python".into() }
}

fn command_exists(name: &str) -> bool {
    let Some(path_var) = std::env::var_os("PATH") else { return false };
    std::env::split_paths(&path_var).any(|dir| dir.join(name).is_file())
}

fn build_rust_entry(project_dir: &Path, entry: &str) -> Result<LaunchSpec, String> {
    for flag in ["--bin", "--example"] {
        let output = Command::new("cargo")
            .current_dir(project_dir)
            .args(["build", "--message-format=json", flag, entry])
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .output()
            .map_err(|e| format!("failed to run `cargo build`: {e}"))?;
        if !output.status.success() {
            continue;
        }
        let stdout = String::from_utf8_lossy(&output.stdout);
        for line in stdout.lines() {
            let Ok(val) = serde_json::from_str::<Value>(line) else { continue };
            if val.get("reason").and_then(Value::as_str) != Some("compiler-artifact") {
                continue;
            }
            let target_name = val.get("target").and_then(|t| t.get("name")).and_then(Value::as_str);
            if target_name == Some(entry)
                && let Some(exe) = val.get("executable").and_then(Value::as_str)
            {
                return Ok(LaunchSpec {
                    program: exe.to_owned(),
                    args: Vec::new(),
                    cwd: Some(project_dir.to_path_buf()),
                });
            }
        }
    }
    Err(format!(
        "could not build Rust entry `{entry}` via `cargo build --bin/--example {entry}` in {}",
        project_dir.display()
    ))
}

/// Built-in deterministic JS worker loop (used when `spock-dst-js` is not on PATH).
const EMBEDDED_JS_DRIVER: &str = r#"
import { createInterface } from 'node:readline';
import { pathToFileURL } from 'node:url';

const entryPath = process.argv[1];
const extraArgs = process.argv.slice(2);
const mod = await import(pathToFileURL(entryPath).href);
const runFn = mod.run ?? mod.default;
if (typeof runFn !== 'function') {
  console.error(`spock js driver: ${entryPath} must export a run(ctx) or default(ctx) function`);
  process.exit(1);
}

function mulberry32(seed) {
  // Note: preserves distinct streams for seed 0 vs seed 1 (seed 0 replay differs from prior `|| 1`).
  let a = seed >>> 0;
  return () => {
    a |= 0;
    a = (a + 0x6d2b79f5) | 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

const rl = createInterface({ input: process.stdin, crlfDelay: Infinity });
for await (const line of rl) {
  if (!line.trim()) continue;
  const req = JSON.parse(line);
  const rng = mulberry32(req.seed);
  let now = 0;
  Math.random = rng;
  Date.now = () => now;
  const ctx = {
    seed: req.seed,
    steps: req.steps,
    faults: req.faults ?? {},
    args: extraArgs,
    rng,
    int(max) { return Math.floor(rng() * max); },
    chance(pct) { return rng() * 100 < pct; },
    advance(ms) { now += ms; },
    now() { return now; },
    init(state) { process.stdout.write(JSON.stringify({ action: 'init', state }) + '\n'); },
    step(action, state, args) {
      const ev = args !== undefined ? { action, args, state } : { action, state };
      process.stdout.write(JSON.stringify(ev) + '\n');
    },
    observe(state) { process.stdout.write(JSON.stringify({ state }) + '\n'); },
  };
  try {
    await runFn(ctx);
    process.stdout.write('{"__spock_done":true}\n');
  } catch (err) {
    process.stdout.write(JSON.stringify({ __spock_error: String(err?.stack ?? err) }) + '\n');
  }
}
"#;

/// Built-in deterministic Python 3 worker loop (used when `spock-dst-python` is not on PATH).
/// Expects the target `.py` module to define `def run(ctx): ...`.
const EMBEDDED_PYTHON_DRIVER: &str = r#"
import importlib.util, json, random, sys

entry_path = sys.argv[1]
spec = importlib.util.spec_from_file_location("spock_user_entry", entry_path)
mod = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)
run_fn = getattr(mod, "run", None)
if not callable(run_fn):
    sys.stderr.write(f"spock python driver: {entry_path} must define a run(ctx) function\n")
    sys.exit(1)

class Ctx:
    def __init__(self, seed, steps, faults):
        self.seed = seed
        self.steps = steps
        self.faults = faults
        self.args = sys.argv[2:]
        self.rng = random.Random(seed)
        self._now = 0
    def int(self, bound):
        return self.rng.randrange(bound)
    def chance(self, pct):
        return self.rng.random() * 100.0 < pct
    def advance(self, ms):
        self._now += ms
    def now(self):
        return self._now
    def init(self, state):
        sys.stdout.write(json.dumps({"action": "init", "state": state}) + "\n")
    def step(self, action, state, args=None):
        ev = {"action": action, "state": state}
        if args is not None:
            ev["args"] = args
        sys.stdout.write(json.dumps(ev) + "\n")
    def observe(self, state):
        sys.stdout.write(json.dumps({"state": state}) + "\n")

for raw in sys.stdin:
    raw = raw.strip()
    if not raw:
        continue
    req = json.loads(raw)
    ctx = Ctx(req.get("seed", 0), req.get("steps", 100), req.get("faults", {}))
    try:
        run_fn(ctx)
        sys.stdout.write('{"__spock_done":true}\n')
        sys.stdout.flush()
    except Exception as e:
        sys.stdout.write(json.dumps({"__spock_error": repr(e)}) + "\n")
        sys.stdout.flush()
"#;

/// Built-in deterministic Elixir/BEAM worker loop (used when `spock-dst-beam` is not on PATH).
const EMBEDDED_ELIXIR_DRIVER: &str = r#"
[entry | extra_args] = System.argv()
{mod_str, fun_str} =
  case String.split(entry, ":") do
    [m, f] -> {m, f}
    _ ->
      parts = String.split(entry, ".")
      {Enum.slice(parts, 0..-2//1) |> Enum.join("."), List.last(parts)}
  end

mod = Module.concat([mod_str])
fun = String.to_atom(fun_str)

defmodule SpockBeamWorker do
  def loop(mod, fun, extra_args) do
    case IO.read(:stdio, :line) do
      :eof -> :ok
      {:error, _} -> :ok
      line ->
        trimmed = String.trim(line)
        if trimmed != "" do
          req = :json.decode(trimmed)
          seed = req["seed"] || 0
          steps = req["steps"] || 100
          faults = req["faults"] || %{}
          :rand.seed(:exsss, {seed + 1, seed * 31 + 7, seed * 131 + 17})
          ctx = %{
            seed: seed,
            steps: steps,
            faults: faults,
            args: extra_args,
            init: fn state ->
              IO.puts(IO.iodata_to_binary(:json.encode(%{action: "init", state: state})))
            end,
            step: fn action, state ->
              IO.puts(IO.iodata_to_binary(:json.encode(%{action: to_string(action), state: state})))
            end,
            observe: fn state ->
              IO.puts(IO.iodata_to_binary(:json.encode(%{state: state})))
            end
          }
          try do
            apply(mod, fun, [ctx])
            IO.puts("{\"__spock_done\":true}")
          rescue
            e ->
              IO.puts(IO.iodata_to_binary(:json.encode(%{__spock_error: Exception.message(e)})))
          end
        end
        loop(mod, fun, extra_args)
    end
  end
end

SpockBeamWorker.loop(mod, fun, extra_args)
"#;

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_args(cloud: bool, local: bool) -> TestArgs {
        TestArgs {
            paths: Vec::new(),
            test: None,
            filter: None,
            runtime: None,
            mode: None,
            seed: None,
            seed_start: 0,
            seeds: None,
            steps: None,
            shards: None,
            snapshot: Some("snap_12345678".to_owned()),
            instance_type: None,
            pool: None,
            node: None,
            tags: Vec::new(),
            min_spock_version: None,
            bundles: vec![PathBuf::from("fixtures"), PathBuf::from("extra dir")],
            cloud: crate::cloud_cmd::CloudTargetArgs { cloud, local },
            list: false,
            json: false,
            fail_fast: false,
            entry_bins: Vec::new(),
            runtime_cmds: Vec::new(),
            root: None,
        }
    }

    #[test]
    fn r3_brg_12_format_replay_emits_cloud_snapshot_and_bundle_flags() {
        let args = sample_args(true, false);
        let replay = format_replay("spec/counter.spock", "sim", 42, 100, false, &args);
        assert!(replay.contains(" --cloud "), "expected --cloud in replay: {replay}");
        assert!(!replay.contains(" --local "), "unexpected --local in replay: {replay}");
        assert!(
            replay.contains("--snapshot snap_12345678"),
            "expected --snapshot in replay: {replay}"
        );
        assert!(replay.contains("--bundle fixtures"), "expected first --bundle: {replay}");
        assert!(replay.contains("--bundle 'extra dir'"), "expected quoted --bundle: {replay}");

        // Auto-cloud (neither --cloud nor --local) should omit both --cloud and --local.
        let auto_args = sample_args(false, false);
        let auto_replay = format_replay("spec/counter.spock", "sim", 7, 10, false, &auto_args);
        assert!(
            !auto_replay.contains("--cloud"),
            "auto-cloud should not force --cloud: {auto_replay}"
        );
        assert!(
            !auto_replay.contains("--local"),
            "auto-cloud should not force --local: {auto_replay}"
        );
        assert!(auto_replay.contains("--snapshot snap_12345678"));
    }

    #[test]
    fn r3_brg_12_embedded_dst_drivers_forward_test_args() {
        let tmp = tempfile::tempdir().unwrap();
        let spec_path = tmp.path().join("a.spock");
        std::fs::write(tmp.path().join("sim.mjs"), "export function run() {}\n").unwrap();
        std::fs::write(tmp.path().join("sim.py"), "def run(ctx): pass\n").unwrap();

        let src = r#"
struct S { x: Int }
impl S {
    action init() -> S { S { x: 0 } }
    action next(self) -> S { self }
}
model m { init = S::init; next = S::next; deadlock = false; }
test t_node {
    model = m;
    mode = dst;
    runtime = node;
    entry = "sim.mjs";
    args = ["--mode", "fast", "--flag=1"];
}
test t_py {
    model = m;
    mode = dst;
    runtime = python;
    entry = "sim.py";
    args = ["--py-arg", "42"];
}
test t_beam {
    model = m;
    mode = dst;
    runtime = beam;
    entry = "MyApp.Sim:run";
    args = ["--beam-arg", "ok"];
}
"#;
        let parsed = spock_syntax::parse(src).expect("parse");
        let resolved = spock_types::resolve_tests(&parsed).expect("resolve");
        let empty = HashMap::new();

        for test in &resolved {
            let launch = resolve_launch(&spec_path, test, &empty, &empty).expect("resolve_launch");
            let tail = &launch.args[launch.args.len().saturating_sub(test.args.len())..];
            assert_eq!(
                tail,
                test.args.as_slice(),
                "runtime `{}` did not forward test.args: launch.args={:?}",
                test.runtime,
                launch.args
            );
        }
    }

    #[test]
    fn r4_c_03_resolve_entry_bin_path_never_returns_bare_path_lookup() {
        let tmp = tempfile::tempdir().unwrap();
        let proj = tmp.path().join("proj");
        std::fs::create_dir_all(&proj).unwrap();
        let local_bin = proj.join("my_entry_bin");
        std::fs::write(&local_bin, "#!/bin/sh\n").unwrap();

        // Existing relative file in project_dir resolves to explicit path containing project_dir.
        let resolved_existing = resolve_entry_bin_path("my_entry_bin", &proj);
        assert_eq!(PathBuf::from(&resolved_existing), local_bin);

        // Non-existent bare name gets `./` prefix so Command::new never searches $PATH.
        let resolved_missing = resolve_entry_bin_path("definitely_nonexistent_spock_bin", &proj);
        assert_eq!(resolved_missing, "./definitely_nonexistent_spock_bin");

        // Absolute path stays untouched.
        let abs = local_bin.to_string_lossy().into_owned();
        assert_eq!(resolve_entry_bin_path(&abs, &proj), abs);
    }
}
