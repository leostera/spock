//! End-to-end integration tests for `spockd`, `spock daemon`, `spock trace {check,gen,drive}`,
//! and hardened `spock mcp`.

use std::{
    fs,
    io::{BufRead as _, BufReader, Write as _},
    path::Path,
    process::{Command, Stdio},
};

use serde_json::{Value, json};
use spock_cli::daemon::{
    client::Client,
    protocol::{
        SessionChooseParams, SessionChooseResult, SessionFinishParams, SessionFinishResult,
        SessionOpenParams, SessionOpenResult, SessionPushParams, SessionPushResult,
        SessionStepsParams, SessionStepsResult, StatusInfo, TraceCheckParams, TraceCheckResult,
        TraceGenParams, TraceGenResult,
    },
};

// The daemon refuses a group-writable socket parent. Give each fixture
// a private directory even when the caller's umask is 0002.
fn socket_dir() -> tempfile::TempDir {
    let mut builder = tempfile::Builder::new();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        builder.permissions(fs::Permissions::from_mode(0o700));
    }
    builder.tempdir().expect("private socket directory")
}

const LEDGER_SPEC: &str = r#"
struct State {
    free: Int,
    held: Int,
    #ever_reserved: Bool,
}

impl State {
    action init() -> State {
        State { free: 2, held: 0, #ever_reserved: false }
    }

    action reserve(self) -> State {
        require self.free > 0;
        State {
            free: self.free - 1,
            held: self.held + 1,
            #ever_reserved: true,
        }
    }

    action release(self) -> State {
        require self.held > 0;
        State {
            ..self,
            free: self.free + 1,
            held: self.held - 1,
        }
    }

    action next(self) -> State {
        any {
            self.reserve(),
            self.release(),
        }
    }

    fn conserved(self) -> Bool {
        self.free >= 0
            && self.held >= 0
            && self.free + self.held == 2
            && (self.held > 0 ==> self.#ever_reserved)
    }
}

spec main {
    init = State::init;
    next = State::next;
}

model small {
    spec = main;
    invariants = [State::conserved];
}
"#;

fn spock_bin() -> &'static str {
    env!("CARGO_BIN_EXE_spock")
}

fn write_spec(dir: &Path) -> std::path::PathBuf {
    let p = dir.join("ledger.spock");
    fs::write(&p, LEDGER_SPEC).expect("write spec");
    p
}

#[test]
fn trace_gen_and_check_roundtrip_all_strategies() {
    let tmp = tempfile::tempdir().expect("tempdir");
    let spec = write_spec(tmp.path());

    for strategy in ["coverage", "random", "bfs"] {
        let out = Command::new(spock_bin())
            .args([
                "trace",
                "gen",
                spec.to_str().unwrap(),
                "--strategy",
                strategy,
                "--count",
                "1",
                "--steps",
                "10",
                "--seed",
                "42",
                "--no-daemon",
            ])
            .output()
            .expect("run spock trace gen");
        assert!(
            out.status.success(),
            "trace gen ({strategy}) failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let ndjson = String::from_utf8(out.stdout).expect("utf8");
        assert!(ndjson.lines().count() >= 2, "expected >=2 events for {strategy}, got:\n{ndjson}");
        // Ghost `#ever_reserved` must be omitted by default so traces match real implementations.
        assert!(!ndjson.contains("#ever_reserved"), "ghost field leaked into trace:\n{ndjson}");

        // Pipe generated NDJSON into `spock trace check <spec> -` and verify 100% conformance!
        let mut child = Command::new(spock_bin())
            .args(["trace", "check", spec.to_str().unwrap(), "-", "--no-daemon"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn spock trace check");
        child.stdin.as_mut().unwrap().write_all(ndjson.as_bytes()).unwrap();
        let check_out = child.wait_with_output().expect("wait check");
        assert!(
            check_out.status.success(),
            "generated trace ({strategy}) did not conform!\nndjson:\n{ndjson}\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&check_out.stdout),
            String::from_utf8_lossy(&check_out.stderr),
        );
    }

    // Legacy `spock trace <spec> <trace>` (without `check` subcommand) must keep working.
    let trace_file = tmp.path().join("legacy.ndjson");
    fs::write(
        &trace_file,
        "{\"action\":\"State::init\",\"state\":{\"free\":2,\"held\":0}}\n\
         {\"action\":\"State::reserve\",\"state\":{\"free\":1,\"held\":1}}\n\
         {\"action\":\"State::release\",\"state\":{\"free\":2,\"held\":0}}\n",
    )
    .unwrap();
    let legacy = Command::new(spock_bin())
        .args([
            "trace",
            spec.to_str().unwrap(),
            trace_file.to_str().unwrap(),
            "--require-all-actions",
            "--no-daemon",
        ])
        .output()
        .expect("legacy spock trace");
    assert!(
        legacy.status.success(),
        "legacy `spock trace` failed: {}",
        String::from_utf8_lossy(&legacy.stderr)
    );
}

#[cfg(unix)]
#[test]
fn spockd_warm_cache_live_drive_session_and_permissions() {
    use std::os::unix::fs::PermissionsExt as _;

    let tmp = socket_dir();
    let spec = write_spec(tmp.path());
    let sock = tmp.path().join("spockd-test.sock");

    // Start daemon via `spock daemon start`.
    let start = Command::new(spock_bin())
        .args(["daemon", "start", "--socket", sock.to_str().unwrap(), "--json"])
        .output()
        .expect("spock daemon start");
    assert!(start.status.success(), "start failed: {}", String::from_utf8_lossy(&start.stderr));

    // Verify hardened 0o600 socket permissions.
    let mode = fs::metadata(&sock).expect("stat socket").permissions().mode() & 0o777;
    assert_eq!(mode, 0o600, "spockd socket must be 0o600, got {:o}", mode);

    let mut client = Client::connect(Some(&sock)).expect("connect spockd");

    // 1. trace.check miss -> hit on warm JIT cache.
    let ndjson = "{\"action\":\"State::init\",\"state\":{\"free\":2,\"held\":0}}\n\
                  {\"action\":\"State::reserve\",\"state\":{\"free\":1,\"held\":1}}\n";
    let params = TraceCheckParams {
        spec: spec.to_str().unwrap().into(),
        model: None,
        root: None,
        trace_path: None,
        ndjson: ndjson.into(),
        require_all_actions: false,
        require_actions: Vec::new(),
        require_all_fields: false,
        require_fields: Vec::new(),
        max_stutters: None,
        max_states: None,
        want_json_report: false,
    };
    let r1: TraceCheckResult = client.call("trace.check", &params).expect("trace.check 1");
    assert!(r1.passed && !r1.cache_hit);
    let r2: TraceCheckResult = client.call("trace.check", &params).expect("trace.check 2");
    assert!(r2.passed && r2.cache_hit);

    // 2. trace.gen reuses warm cache.
    let gen_res: TraceGenResult = client
        .call(
            "trace.gen",
            &TraceGenParams {
                spec: spec.to_str().unwrap().into(),
                model: None,
                root: None,
                strategy: Some("coverage".into()),
                count: Some(2),
                steps: Some(8),
                seed: Some(11),
                max_states: None,
                include_ghost: false,
            },
        )
        .expect("trace.gen");
    assert!(gen_res.cache_hit);
    assert_eq!(gen_res.traces.len(), 2);
    assert_eq!(gen_res.covered_actions.len(), 2);

    // 3. Full interactive drive session: open -> push init -> steps -> choose -> push -> finish.
    let opened: SessionOpenResult = client
        .call(
            "session.open",
            &SessionOpenParams {
                spec: spec.to_str().unwrap().into(),
                model: None,
                root: None,
                name: Some("drive-test".into()),
            },
        )
        .expect("session.open");
    assert!(opened.cache_hit);

    let p0: SessionPushResult = client
        .call(
            "session.push",
            &SessionPushParams {
                session_id: opened.session_id.clone(),
                event_json: "{\"action\":\"State::init\",\"state\":{\"free\":2,\"held\":0}}".into(),
            },
        )
        .expect("push init");
    assert!(p0.accepted && p0.matched == 1);

    let steps: SessionStepsResult = client
        .call(
            "session.steps",
            &SessionStepsParams {
                session_id: opened.session_id.clone(),
                limit: Some(16),
                include_next_state: true,
                include_ghost: false,
            },
        )
        .expect("session.steps");
    assert!(!steps.deadlock);
    assert_eq!(steps.steps.len(), 1);
    assert_eq!(steps.steps[0].action, "State::reserve");

    let chosen: SessionChooseResult = client
        .call(
            "session.choose",
            &SessionChooseParams {
                session_id: opened.session_id.clone(),
                strategy: Some("coverage".into()),
                seed: Some(1),
                include_next_state: true,
            },
        )
        .expect("session.choose");
    let next = chosen.step.expect("chosen step");
    assert_eq!(next.action, "State::reserve");
    let p1: SessionPushResult = client
        .call(
            "session.push",
            &SessionPushParams {
                session_id: opened.session_id.clone(),
                event_json: json!({
                    "action": next.action,
                    "state": next.next_state.unwrap(),
                })
                .to_string(),
            },
        )
        .expect("push reserve");
    assert!(p1.accepted && p1.matched == 2);

    let fin: SessionFinishResult = client
        .call(
            "session.finish",
            &SessionFinishParams {
                session_id: opened.session_id,
                require_all_actions: false,
                require_actions: Vec::new(),
                require_all_fields: true,
                require_fields: Vec::new(),
                max_stutters: None,
            },
        )
        .expect("session.finish");
    assert!(fin.passed && fin.matched == 2, "unexpected finish result: {fin:?}");

    let status: StatusInfo = client.call("status", &json!({})).expect("status");
    assert_eq!(status.active_sessions, 0);
    assert_eq!(status.cached_models.len(), 1);

    // Stop daemon cleanly.
    let stop = Command::new(spock_bin())
        .args(["daemon", "stop", "--socket", sock.to_str().unwrap()])
        .output()
        .expect("spock daemon stop");
    assert!(stop.status.success());
}

#[cfg(unix)]
#[test]
fn spock_mcp_hardened_stdio_protocol_and_root_containment() {
    let tmp = socket_dir();
    let workspace = tmp.path().join("ws");
    let outside = tmp.path().join("outside");
    fs::create_dir_all(&workspace).unwrap();
    fs::create_dir_all(&outside).unwrap();
    let spec = write_spec(&workspace);
    let outside_spec = write_spec(&outside);
    let sock = tmp.path().join("mcp-spockd.sock");

    let mut child = Command::new(spock_bin())
        .args(["mcp", "--socket", sock.to_str().unwrap(), "--root", workspace.to_str().unwrap()])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn spock mcp");

    let mut stdin = child.stdin.take().unwrap();
    let mut stdout = BufReader::new(child.stdout.take().unwrap());

    fn rpc(
        stdin: &mut std::process::ChildStdin,
        stdout: &mut BufReader<std::process::ChildStdout>,
        msg: Value,
    ) -> Value {
        writeln!(stdin, "{}", serde_json::to_string(&msg).unwrap()).unwrap();
        stdin.flush().unwrap();
        let mut line = String::new();
        let n = stdout.read_line(&mut line).expect("read MCP response");
        assert!(n > 0, "MCP server closed stdout unexpectedly");
        serde_json::from_str(&line).expect("valid MCP JSON")
    }

    // 1. Initialize handshake.
    let init = rpc(
        &mut stdin,
        &mut stdout,
        json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "initialize",
            "params": {
                "protocolVersion": "2024-11-05",
                "capabilities": {},
                "clientInfo": { "name": "test-client", "version": "0.1.0" }
            }
        }),
    );
    assert_eq!(init["result"]["serverInfo"]["name"], "spock-mcp");
    assert!(init["result"]["instructions"].as_str().unwrap().contains("spock daemon"));

    // Send initialized notification (no response expected).
    writeln!(stdin, "{}", json!({ "jsonrpc": "2.0", "method": "notifications/initialized" }))
        .unwrap();
    stdin.flush().unwrap();

    // 2. Verify all 14 tools are listed.
    let list = rpc(
        &mut stdin,
        &mut stdout,
        json!({ "jsonrpc": "2.0", "id": 2, "method": "tools/list", "params": {} }),
    );
    let tools = list["result"]["tools"].as_array().expect("tools array");
    let names: Vec<&str> = tools.iter().map(|t| t["name"].as_str().unwrap()).collect();
    for expected in [
        "spock_daemon_status",
        "spock_watch",
        "spock_check",
        "spock_prove",
        "spock_lint",
        "spock_fmt",
        "spock_trace_check",
        "spock_trace_gen",
        "spock_session_open",
        "spock_session_steps",
        "spock_session_choose",
        "spock_session_push",
        "spock_session_finish",
        "spock_session_list",
        "spock_violations",
    ] {
        assert!(names.contains(&expected), "missing MCP tool `{expected}` in {names:?}");
    }

    // 3. Call `spock_check` inside workspace root -> succeeds.
    let check = rpc(
        &mut stdin,
        &mut stdout,
        json!({
            "jsonrpc": "2.0",
            "id": 3,
            "method": "tools/call",
            "params": {
                "name": "spock_check",
                "arguments": { "spec": spec.to_str().unwrap() }
            }
        }),
    );
    assert_ne!(check["result"]["isError"], json!(true), "spock_check errored: {check}");
    let check_text = check["result"]["content"][0]["text"].as_str().unwrap();
    let check_val: Value = serde_json::from_str(check_text).unwrap();
    assert_eq!(check_val["passed"], true);

    // 4. Security: path outside `--root` must be refused cleanly.
    let escape = rpc(
        &mut stdin,
        &mut stdout,
        json!({
            "jsonrpc": "2.0",
            "id": 4,
            "method": "tools/call",
            "params": {
                "name": "spock_check",
                "arguments": { "spec": outside_spec.to_str().unwrap() }
            }
        }),
    );
    let escape_is_err = escape.get("error").is_some() || escape["result"]["isError"] == json!(true);
    assert!(escape_is_err, "expected root containment error, got: {escape}");
    let escape_msg = escape.to_string();
    assert!(
        escape_msg.contains("escapes workspace root"),
        "expected workspace root message, got: {escape_msg}"
    );

    // 5. Call `spock_trace_gen` -> `spock_trace_check` over MCP.
    let gen_resp = rpc(
        &mut stdin,
        &mut stdout,
        json!({
            "jsonrpc": "2.0",
            "id": 5,
            "method": "tools/call",
            "params": {
                "name": "spock_trace_gen",
                "arguments": { "spec": "ledger.spock", "count": 1, "steps": 6 }
            }
        }),
    );
    assert_ne!(gen_resp["result"]["isError"], json!(true), "spock_trace_gen errored: {gen_resp}");
    let gen_val: Value =
        serde_json::from_str(gen_resp["result"]["content"][0]["text"].as_str().unwrap()).unwrap();
    let ndjson = gen_val["traces"][0]["ndjson"].as_str().unwrap();

    let tc_resp = rpc(
        &mut stdin,
        &mut stdout,
        json!({
            "jsonrpc": "2.0",
            "id": 6,
            "method": "tools/call",
            "params": {
                "name": "spock_trace_check",
                "arguments": { "spec": "ledger.spock", "ndjson": ndjson }
            }
        }),
    );
    assert_ne!(tc_resp["result"]["isError"], json!(true), "spock_trace_check errored: {tc_resp}");
    let tc_val: Value =
        serde_json::from_str(tc_resp["result"]["content"][0]["text"].as_str().unwrap()).unwrap();
    assert_eq!(tc_val["passed"], true);
    assert_eq!(tc_val["cache_hit"], true);

    // 6. Call `spock_lint` over MCP on a spec with a dead action.
    let lint_spec = workspace.join("lint_dead.spock");
    std::fs::write(
        &lint_spec,
        r#"
struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action inc(self) -> State {
        require self.n < 2;
        Self { n: self.n + 1 }
    }
    action never_runs(self) -> State {
        require self.n > 5;
        Self { n: 0 }
    }
    action next(self) -> State {
        any {
            self.inc(),
            self.never_runs(),
        }
    }
}
model m {
    init = State::init;
    next = State::next;
    deadlock = false;
}
"#,
    )
    .unwrap();
    let lint_resp = rpc(
        &mut stdin,
        &mut stdout,
        json!({
            "jsonrpc": "2.0",
            "id": 7,
            "method": "tools/call",
            "params": {
                "name": "spock_lint",
                "arguments": { "spec": "lint_dead.spock" }
            }
        }),
    );
    assert_ne!(lint_resp["result"]["isError"], json!(true), "spock_lint errored: {lint_resp}");
    let lint_val: Value =
        serde_json::from_str(lint_resp["result"]["content"][0]["text"].as_str().unwrap()).unwrap();
    let codes: Vec<&str> =
        lint_val["lints"].as_array().unwrap().iter().filter_map(|l| l["code"].as_str()).collect();
    assert!(codes.contains(&"dead-action"), "expected dead-action lint via MCP, got: {lint_val}");

    // 7. Security: `spock_lint` must also enforce workspace root containment.
    let lint_escape = rpc(
        &mut stdin,
        &mut stdout,
        json!({
            "jsonrpc": "2.0",
            "id": 8,
            "method": "tools/call",
            "params": {
                "name": "spock_lint",
                "arguments": { "spec": outside_spec.to_str().unwrap() }
            }
        }),
    );
    let lint_escape_err =
        lint_escape.get("error").is_some() || lint_escape["result"]["isError"] == json!(true);
    assert!(lint_escape_err, "expected root containment error from spock_lint, got: {lint_escape}");

    // Tear down MCP client & daemon cleanly.
    drop(stdin);
    let _ = child.wait();
    let _ = Command::new(spock_bin())
        .args(["daemon", "stop", "--socket", sock.to_str().unwrap()])
        .output();
}

#[cfg(unix)]
#[test]
fn spock_mcp_repl_migrate_test_and_resources() {
    let tmp = socket_dir();
    let workspace = tmp.path().join("ws");
    fs::create_dir_all(&workspace).unwrap();
    let _spec = write_spec(&workspace);
    let sock = tmp.path().join("mcp-repl-spockd.sock");

    let mut child = Command::new(spock_bin())
        .args(["mcp", "--socket", sock.to_str().unwrap(), "--root", workspace.to_str().unwrap()])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn spock mcp");

    let mut stdin = child.stdin.take().unwrap();
    let mut stdout = BufReader::new(child.stdout.take().unwrap());

    let rpc = |stdin: &mut std::process::ChildStdin,
               stdout: &mut BufReader<std::process::ChildStdout>,
               req: Value|
     -> Value {
        writeln!(stdin, "{req}").unwrap();
        stdin.flush().unwrap();
        let mut line = String::new();
        stdout.read_line(&mut line).unwrap();
        serde_json::from_str(&line).expect("valid JSON-RPC response")
    };

    // 1. Initialize and verify tools + resources capabilities.
    let init = rpc(
        &mut stdin,
        &mut stdout,
        json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "initialize",
            "params": {
                "protocolVersion": "2024-11-05",
                "capabilities": {},
                "clientInfo": { "name": "spock-repl-test", "version": "0.1" }
            }
        }),
    );
    assert!(
        init["result"]["capabilities"]["resources"].is_object(),
        "expected resources cap: {init}"
    );
    writeln!(stdin, "{}", json!({"jsonrpc": "2.0", "method": "notifications/initialized"}))
        .unwrap();
    stdin.flush().unwrap();

    // 2. Verify all 6 new tools are advertised.
    let tools_resp = rpc(
        &mut stdin,
        &mut stdout,
        json!({ "jsonrpc": "2.0", "id": 2, "method": "tools/list", "params": {} }),
    );
    let tool_names: Vec<&str> = tools_resp["result"]["tools"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|t| t["name"].as_str())
        .collect();
    for expected in [
        "spock_session_state",
        "spock_session_step",
        "spock_session_rewind",
        "spock_session_eval",
        "spock_test_run",
        "spock_migrate",
    ] {
        assert!(tool_names.contains(&expected), "missing tool `{expected}` in {tool_names:?}");
    }

    // 3. List & read MCP resources (`spock://skill`).
    let res_list = rpc(
        &mut stdin,
        &mut stdout,
        json!({ "jsonrpc": "2.0", "id": 3, "method": "resources/list", "params": {} }),
    );
    let uris: Vec<&str> = res_list["result"]["resources"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|r| r["uri"].as_str())
        .collect();
    assert!(uris.contains(&"spock://skill"), "missing spock://skill: {uris:?}");
    assert!(uris.contains(&"spock://daemon/status"), "missing spock://daemon/status: {uris:?}");
    assert!(uris.contains(&"spock://violations"), "missing spock://violations: {uris:?}");

    let skill_read = rpc(
        &mut stdin,
        &mut stdout,
        json!({
            "jsonrpc": "2.0",
            "id": 4,
            "method": "resources/read",
            "params": { "uri": "spock://skill" }
        }),
    );
    let skill_text = skill_read["result"]["contents"][0]["text"].as_str().unwrap_or("");
    assert!(skill_text.contains("spock"), "unexpected spock://skill content: {skill_read}");

    // 4. Interactive Model REPL: open -> state -> step -> step -> eval (Bool & Int) -> rewind -> step -> finish.
    let call_tool = |stdin: &mut std::process::ChildStdin,
                     stdout: &mut BufReader<std::process::ChildStdout>,
                     id: u64,
                     name: &str,
                     arguments: Value|
     -> Value {
        let resp = rpc(
            stdin,
            stdout,
            json!({
                "jsonrpc": "2.0",
                "id": id,
                "method": "tools/call",
                "params": { "name": name, "arguments": arguments }
            }),
        );
        assert_ne!(resp["result"]["isError"], json!(true), "{name} errored: {resp}");
        serde_json::from_str(resp["result"]["content"][0]["text"].as_str().unwrap()).unwrap()
    };

    let opened = call_tool(
        &mut stdin,
        &mut stdout,
        5,
        "spock_session_open",
        json!({ "spec": "ledger.spock" }),
    );
    let sid = opened["session_id"].as_str().unwrap().to_owned();

    let st0 =
        call_tool(&mut stdin, &mut stdout, 6, "spock_session_state", json!({ "session_id": sid }));
    assert_eq!(st0["matched"], 0);
    assert_eq!(st0["initial_states"][0]["free"], 2);
    assert_eq!(st0["initial_states"][0]["held"], 0);

    // Auto-inits + executes `reserve`: free=1, held=1 (matched=2).
    let step1 = call_tool(
        &mut stdin,
        &mut stdout,
        7,
        "spock_session_step",
        json!({ "session_id": sid, "action": "reserve" }),
    );
    assert_eq!(step1["accepted"], true);
    assert_eq!(step1["matched"], 2);
    assert_eq!(step1["state"]["free"], 1);
    assert_eq!(step1["state"]["held"], 1);

    // Step `reserve` again: free=0, held=2 (matched=3).
    let step2 = call_tool(
        &mut stdin,
        &mut stdout,
        8,
        "spock_session_step",
        json!({ "session_id": sid, "action": "reserve" }),
    );
    assert_eq!(step2["accepted"], true);
    assert_eq!(step2["matched"], 3);
    assert_eq!(step2["state"]["free"], 0);
    assert_eq!(step2["state"]["held"], 2);

    // Evaluate a Bool predicate AND an Int expression on current state!
    let eval_bool = call_tool(
        &mut stdin,
        &mut stdout,
        9,
        "spock_session_eval",
        json!({ "session_id": sid, "expr": "self.held == 2 && self.free == 0" }),
    );
    assert_eq!(eval_bool["ty"], "Bool");
    assert_eq!(eval_bool["value"], true);

    let eval_int = call_tool(
        &mut stdin,
        &mut stdout,
        10,
        "spock_session_eval",
        json!({ "session_id": sid, "expr": "self.held * 10 + self.free" }),
    );
    assert_eq!(eval_int["ty"], "Int");
    assert_eq!(eval_int["value"], 20);

    // Rewind 1 step back to {free: 1, held: 1} and verify history + branching!
    let rew = call_tool(
        &mut stdin,
        &mut stdout,
        11,
        "spock_session_rewind",
        json!({ "session_id": sid, "steps_back": 1 }),
    );
    assert_eq!(rew["from_step"], 3);
    assert_eq!(rew["to_step"], 2);
    assert_eq!(rew["state"]["free"], 1);
    assert_eq!(rew["state"]["held"], 1);

    let st_hist = call_tool(
        &mut stdin,
        &mut stdout,
        12,
        "spock_session_state",
        json!({ "session_id": sid, "include_history": true }),
    );
    assert_eq!(st_hist["matched"], 2);
    assert_eq!(st_hist["history"].as_array().unwrap().len(), 2);

    // Branch differently after rewind: release -> {free: 2, held: 0}!
    let step_branch = call_tool(
        &mut stdin,
        &mut stdout,
        13,
        "spock_session_step",
        json!({ "session_id": sid, "action": "release" }),
    );
    assert_eq!(step_branch["accepted"], true);
    assert_eq!(step_branch["state"]["free"], 2);
    assert_eq!(step_branch["state"]["held"], 0);

    let fin = call_tool(
        &mut stdin,
        &mut stdout,
        14,
        "spock_session_finish",
        json!({ "session_id": sid, "require_all_actions": true, "require_all_fields": true }),
    );
    assert_eq!(fin["passed"], true);

    // 5. Bidirectional `spock_migrate`: .spock -> TLA+ and .spock -> Quint.
    let mig_tla = call_tool(
        &mut stdin,
        &mut stdout,
        15,
        "spock_migrate",
        json!({ "input": "ledger.spock", "to": "tla", "output": "Ledger.tla" }),
    );
    assert_eq!(mig_tla["direction"], "export");
    assert_eq!(mig_tla["target"], "tla");
    assert!(mig_tla["source"].as_str().unwrap().contains("---- MODULE"));
    assert!(mig_tla["cfg_source"].as_str().unwrap().contains("INVARIANT"));
    assert!(workspace.join("Ledger.tla").is_file());
    assert!(workspace.join("Ledger.cfg").is_file());

    let mig_qnt = call_tool(
        &mut stdin,
        &mut stdout,
        16,
        "spock_migrate",
        json!({ "input": "ledger.spock", "to": "quint" }),
    );
    assert_eq!(mig_qnt["direction"], "export");
    assert_eq!(mig_qnt["target"], "quint");
    assert!(mig_qnt["source"].as_str().unwrap().contains("module "));

    // 6. `spock_test_run` on a real DST `test` block in the workspace.
    let test_spec = workspace.join("check_block.spock");
    let worker_py = workspace.join("worker.py");
    fs::write(
        &worker_py,
        r#"def run(ctx):
    ctx.init({"x": 0})
    ctx.step("inc", {"x": 1})
"#,
    )
    .unwrap();
    fs::write(
        &test_spec,
        r#"
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action inc(self) -> State { require self.x < 2; Self { x: self.x + 1 } }
    action next(self) -> State { self.inc() }
    fn bound(self) -> Bool { self.x <= 2 }
}
model m {
    init = State::init;
    next = State::next;
    invariants = [State::bound];
    deadlock = false;
}
test smoke {
    model = m;
    runtime = python;
    entry = "worker.py";
    seeds = 1;
    steps = 2;
}
"#,
    )
    .unwrap();
    let test_run = call_tool(
        &mut stdin,
        &mut stdout,
        17,
        "spock_test_run",
        json!({ "path": "check_block.spock", "seeds": 1 }),
    );
    assert_eq!(test_run["ok"], true, "spock_test_run failed: {test_run}");

    drop(stdin);
    let _ = child.wait();
    let _ = Command::new(spock_bin())
        .args(["daemon", "stop", "--socket", sock.to_str().unwrap()])
        .output();
}

#[cfg(unix)]
#[test]
fn spockd_security_guards_stdio_eof_and_transitive_import_cache_invalidation() {
    use std::os::unix::fs::PermissionsExt as _;

    let tmp = socket_dir();

    // 1. CLI-12: Default socket path is inside a per-user directory (`spockd-<uid>/spockd.sock`).
    let default_sock = spock_cli::daemon::default_socket_path();
    assert!(
        default_sock.file_name().and_then(|n| n.to_str()) == Some("spockd.sock"),
        "expected spockd.sock leaf, got {}",
        default_sock.display()
    );

    // 2. CLI-22: `serve_unix` refuses to remove a regular file at the socket path.
    let regular_file = tmp.path().join("not-a-socket");
    fs::write(&regular_file, "keep me").unwrap();
    let bad_file = Command::new(spock_bin())
        .args(["daemon", "serve", "--no-mesh", "--socket", regular_file.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(!bad_file.status.success(), "must refuse non-socket file");
    assert_eq!(fs::read_to_string(&regular_file).unwrap(), "keep me");

    // 3. CLI-12: `serve_unix` refuses a world-writable socket directory (`0o777`).
    let open_dir = tmp.path().join("open-dir");
    fs::create_dir(&open_dir).unwrap();
    fs::set_permissions(&open_dir, fs::Permissions::from_mode(0o777)).unwrap();
    let open_sock = open_dir.join("spockd.sock");
    let bad_dir = Command::new(spock_bin())
        .args(["daemon", "serve", "--no-mesh", "--socket", open_sock.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(!bad_dir.status.success(), "must refuse group/world-writable socket dir");

    // 4. CLI-23: `spock daemon serve --stdio` handles `ping` and exits cleanly on stdin EOF.
    let mut stdio_child = Command::new(spock_bin())
        .args(["daemon", "serve", "--stdio"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    {
        let mut sin = stdio_child.stdin.take().unwrap();
        writeln!(sin, "{}", json!({"jsonrpc": "2.0", "id": 1, "method": "ping", "params": {}}))
            .unwrap();
        sin.flush().unwrap();
        // Dropping `sin` closes stdin (EOF) -> daemon must exit cleanly without hanging!
    }
    let stdio_out = stdio_child.wait_with_output().unwrap();
    assert!(stdio_out.status.success(), "stdio daemon should exit 0 on EOF");
    let pong: Value = serde_json::from_slice(&stdio_out.stdout).unwrap();
    assert_eq!(pong["id"], 1);
    assert_eq!(pong["result"]["pong"], true);

    // 5. CLI-23: Cache invalidates when a transitively `use`-imported `.spock` file changes!
    let proj = tmp.path().join("imp_proj");
    fs::create_dir_all(&proj).unwrap();
    fs::write(proj.join("spock.toml"), "").unwrap();
    let helper = proj.join("helper.spock");
    let entry = proj.join("entry.spock");
    fs::write(
        &helper,
        r#"
fn limit() -> Int { 1 }
"#,
    )
    .unwrap();
    fs::write(
        &entry,
        r#"
use helper;

struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action inc(self) -> State {
        require self.x < helper::limit();
        State { x: self.x + 1 }
    }
    action next(self) -> State { self.inc() }
}
model m { init = State::init; next = State::next; deadlock = false; }
"#,
    )
    .unwrap();

    let sock = tmp.path().join("cache-inv.sock");
    let start = Command::new(spock_bin())
        .env("SPOCK_NO_MESH", "1")
        .args(["daemon", "start", "--socket", sock.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(start.status.success(), "stderr={}", String::from_utf8_lossy(&start.stderr));

    let mut client = Client::connect(Some(&sock)).unwrap();
    let ndjson_to_2 = "{\"action\":\"State::init\",\"state\":{\"x\":0}}\n\
                       {\"action\":\"State::inc\",\"state\":{\"x\":1}}\n\
                       {\"action\":\"State::inc\",\"state\":{\"x\":2}}\n";
    let params = TraceCheckParams {
        spec: entry.to_str().unwrap().into(),
        model: Some("m".into()),
        root: Some(proj.to_str().unwrap().into()),
        trace_path: None,
        ndjson: ndjson_to_2.into(),
        require_all_actions: false,
        require_actions: Vec::new(),
        require_all_fields: false,
        require_fields: Vec::new(),
        max_stutters: None,
        max_states: None,
        want_json_report: false,
    };

    // With helper::limit() == 1, stepping to x == 2 diverges (cache miss then cache hit).
    let r1: TraceCheckResult = client.call("trace.check", &params).unwrap();
    assert!(!r1.passed && !r1.cache_hit);
    let r2: TraceCheckResult = client.call("trace.check", &params).unwrap();
    assert!(!r2.passed && r2.cache_hit);

    // Edit ONLY the imported `helper.spock` (leaving `entry.spock` untouched!): limit() -> 2.
    fs::write(&helper, "fn limit() -> Int { 2 }\n").unwrap();

    // Next trace.check MUST detect the changed transitive import, recompile, and PASS!
    // Note: on Linux `inotify` often fires fast enough for the daemon's background cache warmer
    // to recompile and warm the new `limit() == 2` entry before `r3` arrives (`cache_hit: true`),
    // whereas on macOS FSEvents the RPC typically triggers synchronous invalidation (`cache_hit: false`).
    // Either way, `r3.passed` proves the stale `limit() == 1` cache entry was invalidated!
    let r3: TraceCheckResult = client.call("trace.check", &params).unwrap();
    assert!(r3.passed, "expected cache invalidation & pass after imported file edit, got {r3:?}");

    let _ = Command::new(spock_bin())
        .args(["daemon", "stop", "--socket", sock.to_str().unwrap()])
        .output();
}

/// R2-CLI-17 & R2-CLI-18:
/// - `CacheKey` must include resolved `max_states` so requests with different `max_states` do not
///   collide on a cached `Session` compiled with a smaller/larger state bound.
/// - `watch.add` on a directory previously watched `NonRecursive` (via `ensure_watching_parent`)
///   must upgrade that watch to `Recursive` so edits inside nested subdirectories trigger recompile.
#[cfg(unix)]
#[test]
fn spockd_cache_key_includes_max_states_and_watch_upgrades_to_recursive() {
    use spock_cli::daemon::protocol::{WatchParams, WatchResult};

    let tmp = socket_dir();
    let proj = tmp.path().join("proj");
    let nested_dir = proj.join("sub");
    fs::create_dir_all(&nested_dir).unwrap();

    let top_spec = proj.join("top.spock");
    fs::write(&top_spec, LEDGER_SPEC).unwrap();

    let nested_spec = nested_dir.join("nested.spock");
    fs::write(
        &nested_spec,
        r#"
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action inc(self) -> State {
        require self.x < 1;
        State { x: self.x + 1 }
    }
    action next(self) -> State { self.inc() }
}
model m { init = State::init; next = State::next; deadlock = false; }
"#,
    )
    .unwrap();

    let sock = tmp.path().join("r2-cache-watch.sock");
    let start = Command::new(spock_bin())
        .env("SPOCK_NO_MESH", "1")
        .args(["daemon", "start", "--socket", sock.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(start.status.success(), "stderr={}", String::from_utf8_lossy(&start.stderr));

    let mut client = Client::connect(Some(&sock)).unwrap();
    let ndjson = "{\"action\":\"State::init\",\"state\":{\"free\":2,\"held\":0}}\n\
                  {\"action\":\"State::reserve\",\"state\":{\"free\":1,\"held\":1}}\n";

    // R2-CLI-18: distinct `max_states` values must produce distinct cache entries!
    let mk = |max_states: Option<usize>| TraceCheckParams {
        spec: top_spec.to_str().unwrap().into(),
        model: None,
        root: None,
        trace_path: None,
        ndjson: ndjson.into(),
        require_all_actions: false,
        require_actions: Vec::new(),
        require_all_fields: false,
        require_fields: Vec::new(),
        max_stutters: None,
        max_states,
        want_json_report: false,
    };

    // Calling trace.check on `proj/top.spock` also installs a NonRecursive parent watch on `proj`.
    let r_100_a: TraceCheckResult = client.call("trace.check", &mk(Some(100))).unwrap();
    assert!(r_100_a.passed && !r_100_a.cache_hit);
    let r_100_b: TraceCheckResult = client.call("trace.check", &mk(Some(100))).unwrap();
    assert!(r_100_b.passed && r_100_b.cache_hit);

    // Different `max_states` MUST miss the cache (not reuse the max_states=100 session!).
    let r_200_a: TraceCheckResult = client.call("trace.check", &mk(Some(200))).unwrap();
    assert!(r_200_a.passed && !r_200_a.cache_hit, "max_states=200 must not hit max_states=100");
    let r_200_b: TraceCheckResult = client.call("trace.check", &mk(Some(200))).unwrap();
    assert!(r_200_b.passed && r_200_b.cache_hit);

    // Default (`None`) also has its own resolved max_states distinct from 100 and 200.
    let r_def_a: TraceCheckResult = client.call("trace.check", &mk(None)).unwrap();
    assert!(r_def_a.passed && !r_def_a.cache_hit, "default max_states must not hit 100/200");
    let r_def_b: TraceCheckResult = client.call("trace.check", &mk(None)).unwrap();
    assert!(r_def_b.passed && r_def_b.cache_hit);

    // R2-CLI-17: `proj` was previously watched NonRecursive by `ensure_watching_parent`.
    // Calling `watch.add` on `proj` MUST upgrade the watch to Recursive!
    let watched: WatchResult =
        client.call("watch.add", &WatchParams { path: proj.to_str().unwrap().into() }).unwrap();
    assert!(watched.prewarmed >= 1, "watch.add must prewarm nested specs: {watched:?}");
    let before: StatusInfo = client.call("status", &json!({})).unwrap();
    let prewarm_before = before.prewarmed_count;

    // Edit the nested spec inside `proj/sub/nested.spock` (only visible if `proj` watch upgraded to Recursive!).
    fs::write(
        &nested_spec,
        r#"
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action inc(self) -> State {
        require self.x < 3;
        State { x: self.x + 1 }
    }
    action next(self) -> State { self.inc() }
}
model m { init = State::init; next = State::next; deadlock = false; }
"#,
    )
    .unwrap();

    // Poll daemon status until the recursive watcher picks up the edit and prewarms it.
    let deadline = std::time::Instant::now() + std::time::Duration::from_secs(5);
    let mut observed_reprewarm = false;
    while std::time::Instant::now() < deadline {
        let st: StatusInfo = client.call("status", &json!({})).unwrap();
        if st.prewarmed_count > prewarm_before {
            observed_reprewarm = true;
            break;
        }
        std::thread::sleep(std::time::Duration::from_millis(50));
    }
    assert!(
        observed_reprewarm,
        "recursive watch upgrade on `proj` did not pick up edit to `proj/sub/nested.spock` (prewarmed_count stayed at {prewarm_before})"
    );

    let _ = Command::new(spock_bin())
        .args(["daemon", "stop", "--socket", sock.to_str().unwrap()])
        .output();
}

#[test]
fn r4_c_05_and_r4_c_07_daemon_session_finish_zero_matched_and_symlink_cycle_watch() {
    let dir = socket_dir();
    let sock = dir.path().join("r4-daemon.sock");
    let proj = dir.path().join("proj");
    fs::create_dir_all(proj.join("sub")).unwrap();
    let spec = proj.join("sub/ledger.spock");
    fs::write(&spec, LEDGER_SPEC).unwrap();

    // R4-C-07: directory symlink cycle inside watched tree must NOT recurse infinitely!
    #[cfg(unix)]
    {
        std::os::unix::fs::symlink(&proj, proj.join("sub/cycle_root")).unwrap();
        std::os::unix::fs::symlink(proj.join("sub"), proj.join("sub/cycle_self")).unwrap();
    }

    let start = Command::new(spock_bin())
        .env("SPOCK_NO_MESH", "1")
        .args(["daemon", "start", "--socket", sock.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(start.status.success(), "stderr={}", String::from_utf8_lossy(&start.stderr));
    let mut client = Client::connect(Some(&sock)).expect("connect to r4 daemon");

    let watched: spock_cli::daemon::protocol::WatchResult = client
        .call(
            "watch.add",
            &spock_cli::daemon::protocol::WatchParams { path: proj.to_str().unwrap().into() },
        )
        .expect("watch.add with directory symlink cycle must complete without looping");
    assert!(watched.prewarmed >= 1, "must still prewarm real spec: {watched:?}");

    // R4-C-05: open a session and finish immediately (matched == 0) with coverage gates enabled -> fail closed!
    let opened: SessionOpenResult = client
        .call(
            "session.open",
            &SessionOpenParams {
                spec: spec.to_str().unwrap().into(),
                model: Some("small".into()),
                root: None,
                name: None,
            },
        )
        .unwrap();
    let fin: SessionFinishResult = client
        .call(
            "session.finish",
            &SessionFinishParams {
                session_id: opened.session_id,
                require_all_actions: true,
                require_actions: vec!["reserve".into()],
                require_all_fields: true,
                require_fields: vec!["free".into()],
                max_stutters: None,
            },
        )
        .unwrap();
    assert!(!fin.passed, "matched==0 with enabled coverage gates must fail closed: {fin:?}");
    assert_eq!(fin.status, "coverage_failed");
    assert!(!fin.coverage_errors.is_empty());
    let cov = fin.coverage.expect("empty TraceCoverage must be reported");
    assert!(!cov.missing_actions.is_empty());
    assert!(!cov.missing_fields.is_empty());

    // Open a second session and finish with matched == 0 and NO coverage gates -> passes.
    let opened2: SessionOpenResult = client
        .call(
            "session.open",
            &SessionOpenParams {
                spec: spec.to_str().unwrap().into(),
                model: Some("small".into()),
                root: None,
                name: None,
            },
        )
        .unwrap();
    let fin2: SessionFinishResult = client
        .call(
            "session.finish",
            &SessionFinishParams {
                session_id: opened2.session_id,
                require_all_actions: false,
                require_actions: Vec::new(),
                require_all_fields: false,
                require_fields: Vec::new(),
                max_stutters: None,
            },
        )
        .unwrap();
    assert!(fin2.passed, "matched==0 with no gates should pass: {fin2:?}");

    let _ = Command::new(spock_bin())
        .args(["daemon", "stop", "--socket", sock.to_str().unwrap()])
        .output();
}

#[cfg(unix)]
#[test]
fn r4_a_05_mcp_rejects_output_symlinks_and_escaping_default_spec_dir() {
    let dir = tempfile::tempdir().unwrap();
    let workspace = dir.path().join("ws");
    let outside = dir.path().join("outside");
    fs::create_dir_all(&workspace).unwrap();
    fs::create_dir_all(&outside).unwrap();

    let spec = workspace.join("ledger.spock");
    fs::write(&spec, LEDGER_SPEC).unwrap();

    let outside_tla = outside.join("victim.tla");
    let outside_cfg = outside.join("victim.cfg");
    fs::write(&outside_tla, "ORIGINAL_TLA").unwrap();
    fs::write(&outside_cfg, "ORIGINAL_CFG").unwrap();

    // Symlink at output leaf (`out.tla -> outside/victim.tla`) and derived `.cfg` leaf (`Derived.cfg -> outside/victim.cfg`).
    std::os::unix::fs::symlink(&outside_tla, workspace.join("out.tla")).unwrap();
    std::os::unix::fs::symlink(&outside_cfg, workspace.join("Derived.cfg")).unwrap();
    // Escaping default `spec` directory symlink (`ws/spec -> outside`).
    std::os::unix::fs::symlink(&outside, workspace.join("spec")).unwrap();

    let sock = dir.path().join("r4-mcp.sock");
    let mut child = Command::new(spock_bin())
        .args(["mcp", "--socket", sock.to_str().unwrap(), "--root", workspace.to_str().unwrap()])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn spock mcp");

    let mut stdin = child.stdin.take().unwrap();
    let mut stdout = BufReader::new(child.stdout.take().unwrap());

    let rpc = |stdin: &mut std::process::ChildStdin,
               stdout: &mut BufReader<std::process::ChildStdout>,
               msg: Value|
     -> Value {
        writeln!(stdin, "{msg}").unwrap();
        stdin.flush().unwrap();
        let mut line = String::new();
        stdout.read_line(&mut line).unwrap();
        serde_json::from_str(&line).expect("valid JSON-RPC response")
    };

    let init = rpc(
        &mut stdin,
        &mut stdout,
        json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "initialize",
            "params": {
                "protocolVersion": "2024-11-05",
                "capabilities": {},
                "clientInfo": { "name": "r4-a-05-test", "version": "1.0" }
            }
        }),
    );
    assert!(init.get("result").is_some(), "init failed: {init}");
    writeln!(stdin, "{}", json!({ "jsonrpc": "2.0", "method": "notifications/initialized" }))
        .unwrap();
    stdin.flush().unwrap();

    // 1. `spock_migrate` writing directly to a symlink output leaf must be rejected!
    let mig_sym = rpc(
        &mut stdin,
        &mut stdout,
        json!({
            "jsonrpc": "2.0",
            "id": 2,
            "method": "tools/call",
            "params": {
                "name": "spock_migrate",
                "arguments": { "input": "ledger.spock", "to": "tla", "output": "out.tla" }
            }
        }),
    );
    assert!(
        mig_sym.get("error").is_some() || mig_sym["result"]["isError"] == json!(true),
        "symlink output leaf must be rejected: {mig_sym}"
    );
    assert_eq!(fs::read_to_string(&outside_tla).unwrap(), "ORIGINAL_TLA");

    // 2. `spock_migrate` writing derived `.cfg` where `Derived.cfg` is a symlink must be rejected!
    let mig_cfg_sym = rpc(
        &mut stdin,
        &mut stdout,
        json!({
            "jsonrpc": "2.0",
            "id": 3,
            "method": "tools/call",
            "params": {
                "name": "spock_migrate",
                "arguments": { "input": "ledger.spock", "to": "tla", "output": "Derived.tla" }
            }
        }),
    );
    assert!(
        mig_cfg_sym.get("error").is_some() || mig_cfg_sym["result"]["isError"] == json!(true),
        "derived .cfg symlink must be rejected: {mig_cfg_sym}"
    );
    assert_eq!(fs::read_to_string(&outside_cfg).unwrap(), "ORIGINAL_CFG");

    // 3. `spock_test_list` with default `spec` symlink escaping root must be rejected!
    let list_esc = rpc(
        &mut stdin,
        &mut stdout,
        json!({
            "jsonrpc": "2.0",
            "id": 4,
            "method": "tools/call",
            "params": {
                "name": "spock_test_list",
                "arguments": {}
            }
        }),
    );
    assert!(
        list_esc.get("error").is_some() || list_esc["result"]["isError"] == json!(true),
        "escaping default spec symlink in spock_test_list must be rejected: {list_esc}"
    );

    // 4. `spock_test_run` with default `spec` symlink escaping root must be rejected!
    let run_esc = rpc(
        &mut stdin,
        &mut stdout,
        json!({
            "jsonrpc": "2.0",
            "id": 5,
            "method": "tools/call",
            "params": {
                "name": "spock_test_run",
                "arguments": {}
            }
        }),
    );
    assert!(
        run_esc.get("error").is_some() || run_esc["result"]["isError"] == json!(true),
        "escaping default spec symlink in spock_test_run must be rejected: {run_esc}"
    );

    drop(stdin);
    let _ = child.wait();
    let _ = Command::new(spock_bin())
        .args(["daemon", "stop", "--socket", sock.to_str().unwrap()])
        .output();
}

#[cfg(unix)]
#[test]
fn r5_d_03_mcp_contained_dir_discovery_blocks_escaping_symlinks() {
    use std::os::unix::fs::PermissionsExt as _;

    let tmp = tempfile::tempdir().unwrap();
    let sock = tmp.path().join("r5_d_03.sock");
    let workspace = tmp.path().join("ws");
    let outside = tmp.path().join("outside");
    fs::create_dir_all(workspace.join("spec")).unwrap();
    fs::create_dir_all(&outside).unwrap();

    let worker = workspace.join("worker.sh");
    fs::write(
        &worker,
        r#"#!/bin/sh
while IFS= read -r line; do
  [ -z "$line" ] && continue
  printf '{"action":"init","state":{"x":0}}\n'
  printf '{"action":"inc","state":{"x":1}}\n'
  printf '{"__spock_done":true}\n'
done
"#,
    )
    .unwrap();
    fs::set_permissions(&worker, fs::Permissions::from_mode(0o755)).unwrap();

    let good_spec = format!(
        r#"
struct Good {{ x: Int }}
impl Good {{
    action init() -> Good {{ Good {{ x: 0 }} }}
    action inc(self) -> Good {{ require self.x < 1; Good {{ x: self.x + 1 }} }}
    action next(self) -> Good {{ self.inc() }}
}}
model good_model {{ init = Good::init; next = Good::next; deadlock = false; }}
test good_test {{
    model = good_model;
    mode = dst;
    runtime = exec;
    entry = "{}";
    seeds = 1;
    steps = 2;
    coverage = partial;
}}
"#,
        worker.display()
    );
    fs::write(workspace.join("spec/good.spock"), &good_spec).unwrap();
    fs::write(
        outside.join("secret.spock"),
        r#"
struct Secret { x: Int }
impl Secret {
    action init() -> Secret { Secret { x: 0 } }
    action next(self) -> Secret { self }
}
model secret_model { init = Secret::init; next = Secret::next; deadlock = false; }
test secret_test {
    model = secret_model;
    mode = dst;
    runtime = exec;
    entry = "nope";
    seeds = 1;
    steps = 1;
}
"#,
    )
    .unwrap();
    // Place an escaping `.spock` symlink AND an escaping directory symlink inside `ws/spec/`.
    let escape_file = workspace.join("spec/escape.spock");
    std::os::unix::fs::symlink(outside.join("secret.spock"), &escape_file).unwrap();
    std::os::unix::fs::symlink(&outside, workspace.join("spec/dir_escape")).unwrap();

    let mut child = Command::new(spock_bin())
        .args(["mcp", "--socket", sock.to_str().unwrap(), "--root", workspace.to_str().unwrap()])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn spock mcp");

    let mut stdin = child.stdin.take().unwrap();
    let mut stdout = BufReader::new(child.stdout.take().unwrap());

    let rpc = |stdin: &mut std::process::ChildStdin,
               stdout: &mut BufReader<std::process::ChildStdout>,
               msg: Value|
     -> Value {
        writeln!(stdin, "{msg}").unwrap();
        stdin.flush().unwrap();
        let mut line = String::new();
        stdout.read_line(&mut line).unwrap();
        serde_json::from_str(&line).expect("valid JSON-RPC response")
    };

    let init = rpc(
        &mut stdin,
        &mut stdout,
        json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "initialize",
            "params": {
                "protocolVersion": "2024-11-05",
                "capabilities": {},
                "clientInfo": { "name": "r5-d-03-test", "version": "1.0" }
            }
        }),
    );
    assert!(init.get("result").is_some(), "init failed: {init}");
    writeln!(stdin, "{}", json!({ "jsonrpc": "2.0", "method": "notifications/initialized" }))
        .unwrap();
    stdin.flush().unwrap();

    // 1. With escaping `.spock` symlink inside `spec/`, all three tools must reject directory traversal!
    let lint_esc = rpc(
        &mut stdin,
        &mut stdout,
        json!({
            "jsonrpc": "2.0",
            "id": 2,
            "method": "tools/call",
            "params": { "name": "spock_lint", "arguments": { "spec": "spec", "no_search": true } }
        }),
    );
    assert!(
        lint_esc.get("error").is_some() || lint_esc["result"]["isError"] == json!(true),
        "spock_lint on directory with escaping .spock symlink must fail: {lint_esc}"
    );

    let list_esc = rpc(
        &mut stdin,
        &mut stdout,
        json!({
            "jsonrpc": "2.0",
            "id": 3,
            "method": "tools/call",
            "params": { "name": "spock_test_list", "arguments": { "path": "spec" } }
        }),
    );
    assert!(
        list_esc.get("error").is_some() || list_esc["result"]["isError"] == json!(true),
        "spock_test_list on directory with escaping .spock symlink must fail: {list_esc}"
    );

    let run_esc = rpc(
        &mut stdin,
        &mut stdout,
        json!({
            "jsonrpc": "2.0",
            "id": 4,
            "method": "tools/call",
            "params": { "name": "spock_test_run", "arguments": { "path": "spec" } }
        }),
    );
    assert!(
        run_esc.get("error").is_some() || run_esc["result"]["isError"] == json!(true),
        "spock_test_run on directory with escaping .spock symlink must fail: {run_esc}"
    );

    // 2. Remove the `.spock` symlink (leaving the escaping directory symlink `spec/dir_escape`):
    //    `walk_dir_contained` never follows directory symlinks, so all three succeed and NEVER see `secret_model`/`secret_test`.
    fs::remove_file(&escape_file).unwrap();

    let lint_ok = rpc(
        &mut stdin,
        &mut stdout,
        json!({
            "jsonrpc": "2.0",
            "id": 5,
            "method": "tools/call",
            "params": { "name": "spock_lint", "arguments": { "spec": "spec", "no_search": true } }
        }),
    );
    assert_ne!(lint_ok["result"]["isError"], json!(true), "spock_lint should succeed: {lint_ok}");
    let lint_text = lint_ok["result"]["content"][0]["text"].as_str().unwrap_or("");
    assert!(!lint_text.contains("secret_model"), "dir symlink leaked into spock_lint: {lint_text}");

    let list_ok = rpc(
        &mut stdin,
        &mut stdout,
        json!({
            "jsonrpc": "2.0",
            "id": 6,
            "method": "tools/call",
            "params": { "name": "spock_test_list", "arguments": { "path": "spec" } }
        }),
    );
    assert_ne!(
        list_ok["result"]["isError"],
        json!(true),
        "spock_test_list should succeed: {list_ok}"
    );
    let list_text = list_ok["result"]["content"][0]["text"].as_str().unwrap_or("");
    assert!(list_text.contains("good_test"), "expected good_test in list: {list_text}");
    assert!(
        !list_text.contains("secret_test"),
        "dir symlink leaked into spock_test_list: {list_text}"
    );

    let run_ok = rpc(
        &mut stdin,
        &mut stdout,
        json!({
            "jsonrpc": "2.0",
            "id": 7,
            "method": "tools/call",
            "params": { "name": "spock_test_run", "arguments": { "path": "spec" } }
        }),
    );
    assert_ne!(run_ok["result"]["isError"], json!(true), "spock_test_run should succeed: {run_ok}");
    let run_text = run_ok["result"]["content"][0]["text"].as_str().unwrap_or("");
    assert!(run_text.contains("good_test"), "expected good_test in run: {run_text}");
    assert!(
        !run_text.contains("secret_test"),
        "dir symlink leaked into spock_test_run: {run_text}"
    );

    drop(stdin);
    let _ = child.wait();
    let _ = Command::new(spock_bin())
        .args(["daemon", "stop", "--socket", sock.to_str().unwrap()])
        .output();
}

#[cfg(unix)]
#[test]
fn r5_d_05_and_r5_d_06_mcp_fail_fast_and_allow_any_path_bare_output() {
    use std::os::unix::fs::PermissionsExt as _;

    let tmp = tempfile::tempdir().unwrap();
    let sock = tmp.path().join("r5_d_05_06.sock");
    let workspace = tmp.path().join("ws");
    fs::create_dir_all(&workspace).unwrap();

    fs::write(workspace.join("ledger.spock"), LEDGER_SPEC).unwrap();

    let fail_worker = workspace.join("fail.sh");
    fs::write(
        &fail_worker,
        r#"#!/bin/sh
while IFS= read -r line; do
  [ -z "$line" ] && continue
  printf '{"action":"init","state":{"x":0}}\n'
  printf '{"action":"inc","state":{"x":99}}\n'
  printf '{"__spock_done":true}\n'
done
"#,
    )
    .unwrap();
    fs::set_permissions(&fail_worker, fs::Permissions::from_mode(0o755)).unwrap();

    let pass_worker = workspace.join("pass.sh");
    fs::write(
        &pass_worker,
        r#"#!/bin/sh
while IFS= read -r line; do
  [ -z "$line" ] && continue
  printf '{"action":"init","state":{"x":0}}\n'
  printf '{"action":"inc","state":{"x":1}}\n'
  printf '{"__spock_done":true}\n'
done
"#,
    )
    .unwrap();
    fs::set_permissions(&pass_worker, fs::Permissions::from_mode(0o755)).unwrap();

    fs::write(
        workspace.join("fail_fast.spock"),
        format!(
            r#"
struct S {{ x: Int }}
impl S {{
    action init() -> S {{ S {{ x: 0 }} }}
    action inc(self) -> S {{ require self.x < 1; S {{ x: self.x + 1 }} }}
    action next(self) -> S {{ self.inc() }}
    fn small(self) -> Bool {{ self.x <= 1 }}
}}
model m {{ init = S::init; next = S::next; invariants = [S::small]; deadlock = false; }}
test first_fails {{
    model = m;
    mode = dst;
    runtime = exec;
    entry = "{}";
    seeds = 1;
    steps = 2;
    coverage = partial;
}}
test second_skipped {{
    model = m;
    mode = dst;
    runtime = exec;
    entry = "{}";
    seeds = 1;
    steps = 2;
    coverage = partial;
}}
"#,
            fail_worker.display(),
            pass_worker.display()
        ),
    )
    .unwrap();

    let mut child = Command::new(spock_bin())
        .current_dir(&workspace)
        .args(["mcp", "--socket", sock.to_str().unwrap(), "--allow-any-path"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn spock mcp");

    let mut stdin = child.stdin.take().unwrap();
    let mut stdout = BufReader::new(child.stdout.take().unwrap());

    let rpc = |stdin: &mut std::process::ChildStdin,
               stdout: &mut BufReader<std::process::ChildStdout>,
               msg: Value|
     -> Value {
        writeln!(stdin, "{msg}").unwrap();
        stdin.flush().unwrap();
        let mut line = String::new();
        stdout.read_line(&mut line).unwrap();
        serde_json::from_str(&line).expect("valid JSON-RPC response")
    };

    let init = rpc(
        &mut stdin,
        &mut stdout,
        json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "initialize",
            "params": {
                "protocolVersion": "2024-11-05",
                "capabilities": {},
                "clientInfo": { "name": "r5-d-05-06-test", "version": "1.0" }
            }
        }),
    );
    assert!(init.get("result").is_some(), "init failed: {init}");
    writeln!(stdin, "{}", json!({ "jsonrpc": "2.0", "method": "notifications/initialized" }))
        .unwrap();
    stdin.flush().unwrap();

    // R5-D-06: bare relative output filename under `--allow-any-path` must resolve parent `.` cleanly!
    let mig = rpc(
        &mut stdin,
        &mut stdout,
        json!({
            "jsonrpc": "2.0",
            "id": 2,
            "method": "tools/call",
            "params": {
                "name": "spock_migrate",
                "arguments": { "input": "ledger.spock", "to": "tla", "output": "bare_out.tla" }
            }
        }),
    );
    assert_ne!(
        mig["result"]["isError"],
        json!(true),
        "bare relative output under --allow-any-path must succeed: {mig}"
    );
    assert!(workspace.join("bare_out.tla").is_file(), "expected bare_out.tla to be written");

    // R5-D-05: `spock_test_run { fail_fast: true }` must work cleanly and stop after first failure!
    let ff = rpc(
        &mut stdin,
        &mut stdout,
        json!({
            "jsonrpc": "2.0",
            "id": 3,
            "method": "tools/call",
            "params": {
                "name": "spock_test_run",
                "arguments": { "path": "fail_fast.spock", "fail_fast": true }
            }
        }),
    );
    assert_ne!(
        ff["result"]["isError"],
        json!(true),
        "spock_test_run with fail_fast: true must return structured result: {ff}"
    );
    let ff_payload: Value =
        serde_json::from_str(ff["result"]["content"][0]["text"].as_str().unwrap())
            .expect("valid JSON tool payload");
    assert_eq!(
        ff_payload["exit_code"],
        json!(1),
        "expected failing test exit_code 1: {ff_payload}"
    );
    let report = ff_payload["report"].as_array().expect("report array");
    assert_eq!(report.len(), 1, "expected fail_fast to stop after first failure: {ff_payload}");
    assert_eq!(report[0]["name"], "first_fails");

    drop(stdin);
    let _ = child.wait();
    let _ = Command::new(spock_bin())
        .args(["daemon", "stop", "--socket", sock.to_str().unwrap()])
        .output();
}
