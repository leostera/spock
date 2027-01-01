use std::{
    fs,
    io::{BufRead as _, BufReader, Write as _},
    path::PathBuf,
    process::{Command, Stdio},
};

use serde_json::{Value, json};

fn spock() -> Command {
    Command::new(env!("CARGO_BIN_EXE_spock"))
}

fn fixture(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../spock_diff/tests/fixtures").join(name)
}

#[test]
fn cli_pair_mode_exit_codes_and_json_contract() {
    // 0: identical (renamed copy)
    let out = spock()
        .args(["diff", "--json"])
        .arg(fixture("counter_base.spock"))
        .arg(fixture("counter_renamed.spock"))
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let v: Value = serde_json::from_str(String::from_utf8_lossy(&out.stdout).trim()).unwrap();
    assert_eq!(v["verdict"], "identical");
    assert_eq!(v["behaviour"]["a"]["states"], 5);
    assert_eq!(v["behaviour"]["b"]["states"], 5);
    assert!(v["witness"].is_null());

    // 0: bisimilar
    let out = spock()
        .args(["diff", "--json"])
        .arg(fixture("bisim_a.spock"))
        .arg(fixture("bisim_b.spock"))
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(0));
    let v: Value = serde_json::from_str(String::from_utf8_lossy(&out.stdout).trim()).unwrap();
    assert_eq!(v["verdict"], "bisimilar");

    // 0: refines_a_b (and refines_b_a; both are semantic successes)
    let out = spock()
        .args(["diff", "--json"])
        .arg(fixture("refine_concrete.spock"))
        .arg(fixture("refine_abstract.spock"))
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(0));
    let v: Value = serde_json::from_str(String::from_utf8_lossy(&out.stdout).trim()).unwrap();
    assert_eq!(v["verdict"], "refines_a_b");

    // 1: differs (guard change with concrete trace witness)
    let out = spock()
        .args(["diff", "--json"])
        .arg(fixture("counter_base.spock"))
        .arg(fixture("counter_guard_changed.spock"))
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(1));
    let v: Value = serde_json::from_str(String::from_utf8_lossy(&out.stdout).trim()).unwrap();
    assert_eq!(v["verdict"], "differs");
    assert_eq!(v["witness"]["kind"], "trace");
    assert_eq!(v["witness"]["side"], "a");
    assert!(!v["witness"]["trace"].as_array().unwrap().is_empty());

    // 15: unknown (--max-states cap hit)
    let out = spock()
        .args(["diff", "--json", "--max-states", "2"])
        .arg(fixture("counter_base.spock"))
        .arg(fixture("counter_base.spock"))
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(15));
    let v: Value = serde_json::from_str(String::from_utf8_lossy(&out.stdout).trim()).unwrap();
    assert_eq!(v["verdict"], "unknown");
    assert_eq!(v["behaviour"]["a"]["truncated"], true);

    // 150: error (missing file)
    let out = spock()
        .args(["diff", "--json"])
        .arg(fixture("does_not_exist.spock"))
        .arg(fixture("counter_base.spock"))
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(150));

    // 2: usage error (only 1 file argument)
    let out = spock().arg("diff").arg(fixture("counter_base.spock")).output().unwrap();
    assert_eq!(out.status.code(), Some(2));
}

#[test]
fn cli_tla_cfg_against_spock_and_quiet_flag() {
    let out = spock()
        .args(["diff", "--json"])
        .arg(fixture("tla_counter.tla"))
        .arg(fixture("tla_counter.cfg"))
        .arg(fixture("counter_base.spock"))
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let v: Value = serde_json::from_str(String::from_utf8_lossy(&out.stdout).trim()).unwrap();
    assert_eq!(v["verdict"], "identical");
    assert!(v["a"]["cfg"].is_string());
    assert!(v["b"]["cfg"].is_null());

    // --quiet prints nothing to stdout, still returns exit code 1 for differs.
    let quiet = spock()
        .args(["diff", "--quiet"])
        .arg(fixture("counter_base.spock"))
        .arg(fixture("counter_guard_changed.spock"))
        .output()
        .unwrap();
    assert_eq!(quiet.status.code(), Some(1));
    assert!(quiet.stdout.is_empty());
}

#[test]
fn cli_git_mode_in_scratch_repo() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();

    let git = |args: &[&str]| {
        let out = Command::new("git").current_dir(root).args(args).output().unwrap();
        assert!(out.status.success(), "git {:?}: {}", args, String::from_utf8_lossy(&out.stderr));
    };

    git(&["init", "-b", "main"]);
    git(&["config", "user.email", "test@example.com"]);
    git(&["config", "user.name", "Test"]);

    let base_src = fs::read_to_string(fixture("counter_base.spock")).unwrap();
    let guard_src = fs::read_to_string(fixture("counter_guard_changed.spock")).unwrap();

    fs::write(root.join("counter.spock"), &base_src).unwrap();
    git(&["add", "counter.spock"]);
    git(&["commit", "-m", "init"]);

    // Modify counter.spock in working tree (no positional args -> default git mode uses HEAD).
    fs::write(root.join("counter.spock"), &guard_src).unwrap();

    let out = spock().current_dir(root).args(["diff", "--json"]).output().unwrap();
    assert_eq!(out.status.code(), Some(1), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let lines: Vec<Value> = String::from_utf8_lossy(&out.stdout)
        .lines()
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    assert_eq!(lines.len(), 1);
    assert_eq!(lines[0]["verdict"], "differs");
    assert_eq!(lines[0]["a"]["path"], "HEAD:counter.spock");
    assert_eq!(lines[0]["b"]["path"], "counter.spock");
    assert_eq!(lines[0]["witness"]["kind"], "trace");
}

#[test]
fn mcp_spock_diff_tool_pair_git_and_containment() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();

    let git = |args: &[&str]| {
        let out = Command::new("git").current_dir(root).args(args).output().unwrap();
        assert!(out.status.success(), "git {:?}: {}", args, String::from_utf8_lossy(&out.stderr));
    };

    git(&["init", "-b", "main"]);
    git(&["config", "user.email", "test@example.com"]);
    git(&["config", "user.name", "Test"]);

    fs::write(root.join("a.spock"), fs::read_to_string(fixture("counter_base.spock")).unwrap())
        .unwrap();
    fs::write(root.join("b.spock"), fs::read_to_string(fixture("counter_renamed.spock")).unwrap())
        .unwrap();
    git(&["add", "."]);
    git(&["commit", "-m", "base"]);

    // Edit a.spock in working tree for git mode check later.
    fs::write(
        root.join("a.spock"),
        fs::read_to_string(fixture("counter_guard_changed.spock")).unwrap(),
    )
    .unwrap();

    let sock = root.join("daemon.sock");
    let mut child = spock()
        .args(["mcp", "--root"])
        .arg(root)
        .arg("--socket")
        .arg(&sock)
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

    let _init = rpc(
        &mut stdin,
        &mut stdout,
        json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "initialize",
            "params": {
                "protocolVersion": "2024-11-05",
                "capabilities": {},
                "clientInfo": { "name": "diff-mcp-test", "version": "0.1" }
            }
        }),
    );
    writeln!(stdin, "{}", json!({"jsonrpc": "2.0", "method": "notifications/initialized"}))
        .unwrap();
    stdin.flush().unwrap();

    // 1. Verify spock_diff is listed in tools/list.
    let tools = rpc(
        &mut stdin,
        &mut stdout,
        json!({ "jsonrpc": "2.0", "id": 2, "method": "tools/list", "params": {} }),
    );
    let names: Vec<&str> = tools["result"]["tools"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|t| t["name"].as_str())
        .collect();
    assert!(names.contains(&"spock_diff"), "spock_diff missing from {names:?}");

    // 2. Pair mode via MCP: b.spock vs b.spock -> identical (0).
    let pair_resp = rpc(
        &mut stdin,
        &mut stdout,
        json!({
            "jsonrpc": "2.0",
            "id": 3,
            "method": "tools/call",
            "params": {
                "name": "spock_diff",
                "arguments": { "a": "b.spock", "b": "b.spock" }
            }
        }),
    );
    let pair_text = pair_resp["result"]["content"][0]["text"].as_str().unwrap();
    let pair_json: Value = serde_json::from_str(pair_text).unwrap();
    assert_eq!(pair_json["verdict"], "identical");
    assert_eq!(pair_json["exit_code"], 0);

    // 3. Git mode via MCP (omit a and b) -> catches modified a.spock as differs (1).
    let git_resp = rpc(
        &mut stdin,
        &mut stdout,
        json!({
            "jsonrpc": "2.0",
            "id": 4,
            "method": "tools/call",
            "params": {
                "name": "spock_diff",
                "arguments": {}
            }
        }),
    );
    let git_text = git_resp["result"]["content"][0]["text"].as_str().unwrap();
    let git_json: Value = serde_json::from_str(git_text).unwrap();
    assert_eq!(git_json["verdict"], "differs");
    assert_eq!(git_json["exit_code"], 1);
    assert_eq!(git_json["reports"][0]["witness"]["kind"], "trace");

    // 4. Workspace containment rejects escaping path.
    let escape_resp = rpc(
        &mut stdin,
        &mut stdout,
        json!({
            "jsonrpc": "2.0",
            "id": 5,
            "method": "tools/call",
            "params": {
                "name": "spock_diff",
                "arguments": { "a": "/etc/hosts", "b": "b.spock" }
            }
        }),
    );
    assert_eq!(escape_resp["result"]["isError"], true, "expected containment error: {escape_resp}");

    // 5. MCP `workers` parameter produces byte-identical JSON across 1, 2, 4, 8 and rejects 0.
    let mcp_diff_workers = |stdin: &mut std::process::ChildStdin,
                            stdout: &mut BufReader<std::process::ChildStdout>,
                            id: i64,
                            workers: usize|
     -> Value {
        rpc(
            stdin,
            stdout,
            json!({
                "jsonrpc": "2.0",
                "id": id,
                "method": "tools/call",
                "params": {
                    "name": "spock_diff",
                    "arguments": { "a": "a.spock", "b": "b.spock", "workers": workers }
                }
            }),
        )
    };
    let w1_resp = mcp_diff_workers(&mut stdin, &mut stdout, 6, 1);
    let w1_text = w1_resp["result"]["content"][0]["text"].as_str().expect("workers=1 text");
    for (id, w) in [(7, 2), (8, 4), (9, 8)] {
        let resp = mcp_diff_workers(&mut stdin, &mut stdout, id, w);
        let text = resp["result"]["content"][0]["text"].as_str().expect("workers=N text");
        assert_eq!(text, w1_text, "MCP spock_diff JSON mismatch for workers={w}");
    }
    let w0_resp = mcp_diff_workers(&mut stdin, &mut stdout, 10, 0);
    assert_eq!(w0_resp["result"]["isError"], true, "expected workers=0 error: {w0_resp}");

    // 6. MCP `no_cache: true` option is accepted and returns exact verdict.
    let nocache_resp = rpc(
        &mut stdin,
        &mut stdout,
        json!({
            "jsonrpc": "2.0",
            "id": 11,
            "method": "tools/call",
            "params": {
                "name": "spock_diff",
                "arguments": { "a": "b.spock", "b": "b.spock", "no_cache": true }
            }
        }),
    );
    let nocache_text =
        nocache_resp["result"]["content"][0]["text"].as_str().expect("mcp no_cache response text");
    let nocache_json: Value = serde_json::from_str(nocache_text).expect("valid JSON");
    assert_eq!(nocache_json["verdict"], "identical");
    assert_eq!(nocache_json["exit_code"], 0);

    drop(stdin);
    let _ = child.wait();
}

#[test]
fn cli_workers_flag_env_vm_parity_and_validation() {
    let pairs = [
        (fixture("counter_base.spock"), fixture("counter_renamed.spock"), 0),
        (fixture("bisim_a.spock"), fixture("bisim_b.spock"), 0),
        (fixture("counter_base.spock"), fixture("counter_guard_changed.spock"), 1),
    ];

    for (a, b, expected_code) in &pairs {
        let w1 = spock()
            .args(["diff", "--json", "--workers", "1"])
            .arg(a)
            .arg(b)
            .output()
            .expect("run spock diff --workers 1");
        assert_eq!(
            w1.status.code(),
            Some(*expected_code),
            "stderr: {}",
            String::from_utf8_lossy(&w1.stderr)
        );

        for workers in ["2", "4", "8"] {
            let wn = spock()
                .args(["diff", "--json", "--workers", workers])
                .arg(a)
                .arg(b)
                .output()
                .expect("run spock diff --workers N");
            assert_eq!(wn.status.code(), Some(*expected_code));
            assert_eq!(wn.stdout, w1.stdout, "stdout JSON mismatch for --workers {workers}");
        }

        // SPOCK_VM=1 parity with --workers 4 (concurrent A||B + parallel BFS per side).
        let vm4 = spock()
            .env("SPOCK_VM", "1")
            .args(["diff", "--json", "--workers", "4"])
            .arg(a)
            .arg(b)
            .output()
            .expect("run spock diff with SPOCK_VM=1 --workers 4");
        assert_eq!(vm4.status.code(), Some(*expected_code));
        assert_eq!(vm4.stdout, w1.stdout, "SPOCK_VM=1 --workers 4 stdout mismatch");
    }

    // --workers 0 rejected with CLI usage exit code 2.
    let zero = spock()
        .args(["diff", "--json", "--workers", "0"])
        .arg(fixture("counter_base.spock"))
        .arg(fixture("counter_base.spock"))
        .output()
        .expect("run spock diff --workers 0");
    assert_eq!(zero.status.code(), Some(2));

    // SPOCK_WORKERS env fallback matches --workers 1; invalid SPOCK_WORKERS fails with 2;
    // explicit --workers overrides invalid SPOCK_WORKERS.
    let w1 = spock()
        .args(["diff", "--json", "--workers", "1"])
        .arg(fixture("counter_base.spock"))
        .arg(fixture("counter_base.spock"))
        .output()
        .expect("run --workers 1");
    let env_ok = spock()
        .env("SPOCK_WORKERS", "4")
        .args(["diff", "--json"])
        .arg(fixture("counter_base.spock"))
        .arg(fixture("counter_base.spock"))
        .output()
        .expect("run SPOCK_WORKERS=4");
    assert_eq!(env_ok.status.code(), Some(0));
    assert_eq!(env_ok.stdout, w1.stdout);

    let env_bad = spock()
        .env("SPOCK_WORKERS", "0")
        .args(["diff", "--json"])
        .arg(fixture("counter_base.spock"))
        .arg(fixture("counter_base.spock"))
        .output()
        .expect("run SPOCK_WORKERS=0");
    assert_eq!(env_bad.status.code(), Some(2));

    let flag_wins = spock()
        .env("SPOCK_WORKERS", "not_a_number")
        .args(["diff", "--json", "--workers", "4"])
        .arg(fixture("counter_base.spock"))
        .arg(fixture("counter_base.spock"))
        .output()
        .expect("run --workers 4 overriding invalid SPOCK_WORKERS");
    assert_eq!(flag_wins.status.code(), Some(0));
    assert_eq!(flag_wins.stdout, w1.stdout);
}

#[test]
fn cli_migration_cache_timings_and_no_cache_keep_json_stdout_byte_identical() {
    let dir = tempfile::tempdir().expect("tempdir");
    let cache_dir = dir.path().join("cache");

    // Baseline (--no-cache, no SPOCK_TIMINGS)
    let baseline = spock()
        .env("SPOCK_CACHE_DIR", &cache_dir)
        .env_remove("SPOCK_NO_CACHE")
        .env_remove("SPOCK_TIMINGS")
        .args(["diff", "--json", "--no-cache"])
        .arg(fixture("tla_counter.tla"))
        .arg(fixture("tla_counter.cfg"))
        .arg(fixture("counter_base.spock"))
        .output()
        .expect("run baseline spock diff");
    assert_eq!(baseline.status.code(), Some(0));
    assert!(baseline.stderr.is_empty(), "unexpected stderr without SPOCK_TIMINGS");
    assert!(!cache_dir.exists(), "--no-cache must not create cache dir");

    // Cold run with SPOCK_TIMINGS=1 -> cache=miss on stderr, byte-identical JSON on stdout!
    let cold = spock()
        .env("SPOCK_CACHE_DIR", &cache_dir)
        .env_remove("SPOCK_NO_CACHE")
        .env("SPOCK_TIMINGS", "1")
        .args(["diff", "--json"])
        .arg(fixture("tla_counter.tla"))
        .arg(fixture("tla_counter.cfg"))
        .arg(fixture("counter_base.spock"))
        .output()
        .expect("run cold spock diff");
    assert_eq!(cold.status.code(), Some(0));
    assert_eq!(cold.stdout, baseline.stdout, "cold stdout diverged from baseline");
    let cold_err = String::from_utf8_lossy(&cold.stderr);
    assert!(cold_err.contains("[spock diff timings]"), "missing timings header: {cold_err}");
    assert!(cold_err.contains("cache=miss"), "expected cache=miss on cold run: {cold_err}");
    assert!(cold_err.contains("explore_a="), "missing explore_a timing: {cold_err}");
    assert!(cold_err.contains("explore_b="), "missing explore_b timing: {cold_err}");
    assert!(cold_err.contains("compare="), "missing compare timing: {cold_err}");
    assert!(cold_err.contains("total:"), "missing total timing: {cold_err}");

    // Warm run with SPOCK_TIMINGS=1 -> cache=hit on stderr, byte-identical JSON on stdout!
    let warm = spock()
        .env("SPOCK_CACHE_DIR", &cache_dir)
        .env_remove("SPOCK_NO_CACHE")
        .env("SPOCK_TIMINGS", "1")
        .args(["diff", "--json"])
        .arg(fixture("tla_counter.tla"))
        .arg(fixture("tla_counter.cfg"))
        .arg(fixture("counter_base.spock"))
        .output()
        .expect("run warm spock diff");
    assert_eq!(warm.status.code(), Some(0));
    assert_eq!(warm.stdout, baseline.stdout, "warm stdout diverged from baseline");
    let warm_err = String::from_utf8_lossy(&warm.stderr);
    assert!(warm_err.contains("cache=hit"), "expected cache=hit on warm run: {warm_err}");

    // --no-cache with SPOCK_TIMINGS=1 -> cache=bypassed on stderr, byte-identical JSON on stdout!
    let bypassed = spock()
        .env("SPOCK_CACHE_DIR", &cache_dir)
        .env_remove("SPOCK_NO_CACHE")
        .env("SPOCK_TIMINGS", "1")
        .args(["diff", "--json", "--no-cache"])
        .arg(fixture("tla_counter.tla"))
        .arg(fixture("tla_counter.cfg"))
        .arg(fixture("counter_base.spock"))
        .output()
        .expect("run --no-cache spock diff");
    assert_eq!(bypassed.status.code(), Some(0));
    assert_eq!(bypassed.stdout, baseline.stdout);
    let bypassed_err = String::from_utf8_lossy(&bypassed.stderr);
    assert!(
        bypassed_err.contains("cache=bypassed"),
        "expected cache=bypassed with --no-cache: {bypassed_err}"
    );

    // SPOCK_NO_CACHE=1 env var also bypasses cache cleanly.
    let env_bypassed = spock()
        .env("SPOCK_CACHE_DIR", &cache_dir)
        .env("SPOCK_NO_CACHE", "1")
        .env("SPOCK_TIMINGS", "1")
        .args(["diff", "--json"])
        .arg(fixture("tla_counter.tla"))
        .arg(fixture("tla_counter.cfg"))
        .arg(fixture("counter_base.spock"))
        .output()
        .expect("run SPOCK_NO_CACHE=1 spock diff");
    assert_eq!(env_bypassed.status.code(), Some(0));
    assert_eq!(env_bypassed.stdout, baseline.stdout);
    let env_bypassed_err = String::from_utf8_lossy(&env_bypassed.stderr);
    assert!(
        env_bypassed_err.contains("cache=bypassed"),
        "expected cache=bypassed with SPOCK_NO_CACHE=1: {env_bypassed_err}"
    );
}

#[test]
fn cli_refines_b_a_and_structural_unknown_exit_codes() {
    // refines_b_a also exits 0 (semantic success, same as refines_a_b).
    let out = spock()
        .args(["diff", "--json"])
        .arg(fixture("refine_abstract.spock"))
        .arg(fixture("refine_concrete.spock"))
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let v: Value = serde_json::from_str(String::from_utf8_lossy(&out.stdout).trim()).unwrap();
    assert_eq!(v["verdict"], "refines_b_a");

    // --structural reports unknown and keeps exit 15.
    let out = spock()
        .args(["diff", "--json", "--structural"])
        .arg(fixture("counter_base.spock"))
        .arg(fixture("counter_guard_changed.spock"))
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(15));
    let v: Value = serde_json::from_str(String::from_utf8_lossy(&out.stdout).trim()).unwrap();
    assert_eq!(v["verdict"], "unknown");
}

#[test]
fn cli_git_mode_multi_pair_worst_exit_code_is_one_for_differs() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();

    let git = |args: &[&str]| {
        let out = Command::new("git").current_dir(root).args(args).output().unwrap();
        assert!(out.status.success(), "git {:?}: {}", args, String::from_utf8_lossy(&out.stderr));
    };

    git(&["init", "-b", "main"]);
    git(&["config", "user.email", "test@example.com"]);
    git(&["config", "user.name", "Test"]);

    let base_src = fs::read_to_string(fixture("counter_base.spock")).unwrap();
    let renamed_src = fs::read_to_string(fixture("counter_renamed.spock")).unwrap();
    let guard_src = fs::read_to_string(fixture("counter_guard_changed.spock")).unwrap();

    fs::write(root.join("a.spock"), &base_src).unwrap();
    fs::write(root.join("b.spock"), &base_src).unwrap();
    git(&["add", "."]);
    git(&["commit", "-m", "init"]);

    // One good pair (identical) and one bad pair (differs) in the same run.
    fs::write(root.join("a.spock"), &renamed_src).unwrap();
    fs::write(root.join("b.spock"), &guard_src).unwrap();

    let out = spock().current_dir(root).args(["diff", "--json"]).output().unwrap();
    assert_eq!(out.status.code(), Some(1), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let lines: Vec<Value> = String::from_utf8_lossy(&out.stdout)
        .lines()
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    assert_eq!(lines.len(), 2);
    assert!(lines.iter().any(|l| l["verdict"] == "identical"));
    assert!(lines.iter().any(|l| l["verdict"] == "differs"));
}

#[test]
fn cli_multi_model_pair_reports_worst_verdict_and_exit_code() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();

    // One file with two models: `same` is identical across sides, `changed` differs.
    let src = |guard: &str| {
        format!(
            r#"
struct Same {{ s: 0..=1 }}
impl Same {{
    action init() -> Same {{ Same {{ s: 0 }} }}
    action next(self) -> Same {{ Same {{ s: 1 - self.s }} }}
}}
model same {{ init = Same::init; next = Same::next; }}

struct Changed {{ x: 0..=2 }}
impl Changed {{
    action init() -> Changed {{ Changed {{ x: 0 }} }}
    action next(self) -> Changed {{
        if self.x < {guard} {{ Changed {{ x: self.x + 1 }} }} else {{ Changed {{ x: self.x }} }}
    }}
}}
model changed {{ init = Changed::init; next = Changed::next; }}
"#
        )
    };

    let a = root.join("a.spock");
    let b = root.join("b.spock");
    fs::write(&a, src("2")).unwrap();
    fs::write(&b, src("1")).unwrap();

    let out = spock().args(["diff", "--json"]).arg(&a).arg(&b).output().unwrap();
    assert_eq!(out.status.code(), Some(1), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let lines: Vec<Value> = String::from_utf8_lossy(&out.stdout)
        .lines()
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    assert_eq!(lines.len(), 2);
    let by_model = |name: &str| {
        lines
            .iter()
            .find(|l| l["a"]["model"] == name || l["b"]["model"] == name)
            .unwrap_or_else(|| panic!("missing model {name}: {lines:?}"))
    };
    assert_eq!(by_model("same")["verdict"], "identical");
    assert_eq!(by_model("changed")["verdict"], "differs");

    // Both good: exit 0.
    let same = spock().args(["diff", "--json"]).arg(&a).arg(&a).output().unwrap();
    assert_eq!(same.status.code(), Some(0));
}
