//! When `--json` is passed, every non-empty line emitted on stdout AND stderr is valid
//! single-line JSON (issue #57), so callers that merge stdout and stderr (such as BEAM ports
//! with `stderr_to_stdout`) can parse the entire stream as JSON lines without losing diagnostics.
//! Stdout is only actual reports. A `kind: note` line is an advisory (GPU fallback, cache hit)
//! and is not part of the report.

use std::{
    fs,
    path::Path,
    process::{Command, Stdio},
};

use serde_json::Value;

struct Run {
    code: i32,
    stdout: String,
    stderr: String,
}

fn spock(dir: &Path, args: &[&str]) -> Run {
    let output = Command::new(env!("CARGO_BIN_EXE_spock"))
        .current_dir(dir)
        .env("SPOCK_CACHE_DIR", dir.join("cache"))
        .args(args)
        .output()
        .expect("spock runs");
    Run {
        code: output.status.code().unwrap_or(-1),
        stdout: String::from_utf8_lossy(&output.stdout).into_owned(),
        stderr: String::from_utf8_lossy(&output.stderr).into_owned(),
    }
}

fn parse_jsonl(label: &str, text: &str) -> Vec<Value> {
    assert!(!text.contains('\u{1b}'), "{label} must not contain ANSI escapes: {text:?}");
    text.lines()
        .filter(|line| !line.trim().is_empty())
        .map(|line| {
            serde_json::from_str(line)
                .unwrap_or_else(|e| panic!("{label} emitted non-JSON line ({e}): {line:?}"))
        })
        .collect()
}

fn assert_all_streams_json(run: &Run) -> (Vec<Value>, Vec<Value>) {
    let stdout = parse_jsonl("stdout", &run.stdout);
    let stderr = parse_jsonl("stderr", &run.stderr);
    // Simulates callers that merge stderr into stdout (e.g. BEAM `stderr_to_stdout`).
    let merged = format!("{}{}", run.stdout, run.stderr);
    let combined = parse_jsonl("merged stdout+stderr", &merged);
    assert_eq!(combined.len(), stdout.len() + stderr.len());
    (stdout, stderr)
}

const SPEC: &str = r#"
const LIMIT: Int;

struct State { n: Int }

impl State {
    action init() -> State { State { n: 0 } }

    action inc(self) -> State {
        require self.n < LIMIT;
        State { n: self.n + 1 }
    }

    action next(self) -> State { self.inc() }

    fn bounded(self) -> Bool { self.n <= LIMIT }
}

model small {
    const LIMIT = 2;
    init = State::init;
    next = State::next;
    invariants = [State::bounded];
    deadlock = false;
}
"#;

#[test]
fn check_json_emits_only_json_lines_on_cache_hit_and_errors() {
    let tmp = tempfile::tempdir().expect("tempdir");
    let dir = tmp.path();
    fs::write(dir.join("counter.spock"), SPEC).unwrap();

    // 1. Fresh CPU run: stdout has report JSON, stderr is empty.
    // Default GPU may write a fallback note; that contract is tested separately.
    let first = spock(dir, &["check", "counter.spock", "--model", "small", "--json", "--no-gpu"]);
    assert_eq!(first.code, 0, "stderr: {}", first.stderr);
    let (out1, err1) = assert_all_streams_json(&first);
    assert_eq!(out1.len(), 1);
    assert_eq!(out1[0]["outcome"]["kind"], "ok");
    assert!(err1.is_empty(), "unexpected stderr on fresh run: {err1:?}");

    // 2. Cached run: stderr cache notice is structured JSON, not raw text!
    let second = spock(dir, &["check", "counter.spock", "--model", "small", "--json", "--no-gpu"]);
    assert_eq!(second.code, 0, "stderr: {}", second.stderr);
    let (out2, err2) = assert_all_streams_json(&second);
    assert_eq!(out2.len(), 1);
    assert_eq!(out2[0]["outcome"]["kind"], "ok");
    assert_eq!(err2.len(), 1);
    assert_eq!(err2[0]["version"], 1);
    assert_eq!(err2[0]["kind"], "note");
    assert_eq!(err2[0]["spec"], "counter.spock");
    assert_eq!(err2[0]["model"], "small");
    assert!(
        err2[0]["message"].as_str().unwrap_or("").contains("answered from the cache"),
        "expected cache note in JSON stderr: {err2:?}"
    );

    // 3. Spec type error: both stdout report and stderr diagnostic are valid JSON lines.
    fs::write(
        dir.join("bad.spock"),
        "struct State { n: Int }\nimpl State { action init() -> State { State { n: true } } action next(self) -> State { self } }\nmodel m { init = State::init; next = State::next; }\n",
    )
    .unwrap();
    let bad = spock(dir, &["check", "bad.spock", "--json"]);
    assert_eq!(bad.code, 150);
    let (bad_out, bad_err) = assert_all_streams_json(&bad);
    assert_eq!(bad_out.len(), 1);
    assert_eq!(bad_out[0]["outcome"]["kind"], "error");
    assert_eq!(bad_err.len(), 1);
    assert_eq!(bad_err[0]["kind"], "diagnostic");
    assert_eq!(bad_err[0]["spec"], "bad.spock");

    // 4. Selection error (--model not found) and config error: JSON error line on stderr.
    let missing_model = spock(dir, &["check", "counter.spock", "--model", "absent", "--json"]);
    assert_eq!(missing_model.code, 150);
    let (mm_out, mm_err) = assert_all_streams_json(&missing_model);
    assert!(mm_out.is_empty());
    assert_eq!(mm_err.len(), 1);
    assert_eq!(mm_err[0]["kind"], "error");
    assert!(mm_err[0]["message"].as_str().unwrap_or("").contains("absent"));

    let bad_cfg =
        spock(dir, &["check", "counter.spock", "--config", "does_not_exist.toml", "--json"]);
    assert_eq!(bad_cfg.code, 150);
    let (_, cfg_err) = assert_all_streams_json(&bad_cfg);
    assert_eq!(cfg_err.len(), 1);
    assert_eq!(cfg_err[0]["kind"], "error");
}

#[test]
fn check_json_gpu_note_is_not_part_of_the_report() {
    let tmp = tempfile::tempdir().expect("tempdir");
    let dir = tmp.path();
    // GPU checking is opt-in, so ask for it; a model larger than the tiny-state CPU probe
    // so the GPU path runs and writes its note.
    fs::write(dir.join("counter.spock"), SPEC.replace("const LIMIT = 2;", "const LIMIT = 5000;"))
        .unwrap();
    let args = [
        "check",
        "counter.spock",
        "--model",
        "small",
        "--json",
        "--gpu",
        "--no-cache",
        "--no-config",
        "--ignore-expect",
        "--exact",
        "--workers",
        "1",
    ];

    let separate = spock(dir, &args);
    assert_eq!(separate.code, 0, "{}", separate.stderr);
    let (stdout, stderr) = assert_all_streams_json(&separate);
    assert_eq!(stdout.len(), 1, "stdout is the report only: {stdout:?}");
    assert_eq!(stdout[0]["outcome"]["kind"], "ok");
    assert_eq!(stdout[0]["model"], "small");
    assert!(stdout[0].get("kind").is_none(), "a report has no top-level kind: {stdout:?}");
    assert!(!stderr.is_empty(), "--gpu writes a note: {}", separate.stderr);
    assert!(stderr.iter().all(|line| line["kind"] == "note" && line["version"] == 1));
    let message = stderr[0]["message"].as_str().unwrap_or("");
    assert!(message.contains("GPU"), "{stderr:?}");
    assert!(
        serde_json::from_str::<Value>(&format!("{}{}", separate.stderr, separate.stdout)).is_err()
    );

    // The industry runner merges stderr into the same pipe as stdout. Notes are
    // flushed before the report, so the note line comes first and is not one document.
    let log = dir.join("merged.log");
    let file = fs::File::create(&log).unwrap();
    let status = Command::new(env!("CARGO_BIN_EXE_spock"))
        .current_dir(dir)
        .env("SPOCK_CACHE_DIR", dir.join("merged-cache"))
        .env("NO_COLOR", "1")
        .args(args)
        .stdout(Stdio::from(file.try_clone().unwrap()))
        .stderr(Stdio::from(file))
        .status()
        .unwrap();
    assert!(status.success());
    let merged = fs::read_to_string(&log).unwrap();
    assert!(
        serde_json::from_str::<Value>(&merged).is_err(),
        "merged log is not one document: {merged}"
    );
    let docs = parse_jsonl("merged", &merged);
    let notes: Vec<_> = docs
        .iter()
        .filter(|doc| doc.get("kind").and_then(|k| k.as_str()) == Some("note"))
        .collect();
    let reports: Vec<_> = docs.iter().filter(|doc| doc.get("outcome").is_some()).collect();
    assert_eq!(notes.len() + reports.len(), docs.len(), "{docs:?}");
    assert_eq!(reports.len(), 1, "{docs:?}");
    assert!(!notes.is_empty(), "{docs:?}");
    assert_eq!(docs[0]["kind"], "note");
    assert_eq!(reports[0]["outcome"]["kind"], "ok");
    assert_eq!(reports[0]["distinct"], stdout[0]["distinct"]);

    let cpu = spock(
        dir,
        &["check", "counter.spock", "--model", "small", "--json", "--no-gpu", "--no-cache"],
    );
    assert_eq!(cpu.code, 0, "{}", cpu.stderr);
    assert!(!cpu.stderr.contains("GPU"), "--no-gpu must not emit a GPU note: {}", cpu.stderr);
    let cpu_report: Value = serde_json::from_str(&cpu.stdout).unwrap();
    assert_eq!(cpu_report["distinct"], stdout[0]["distinct"]);
    assert_eq!(cpu_report["generated"], stdout[0]["generated"]);
    assert_eq!(cpu_report["depth"], stdout[0]["depth"]);
}

#[test]
fn trace_and_generate_json_emit_only_json_lines_on_stdout_and_stderr() {
    let tmp = tempfile::tempdir().expect("tempdir");
    let dir = tmp.path();
    fs::write(dir.join("counter.spock"), SPEC).unwrap();

    // Matching trace: stdout JSON, stderr empty.
    let good = dir.join("good.jsonl");
    fs::write(
        &good,
        "{\"state\":{\"n\":0}}\n{\"action\":\"inc\",\"args\":[],\"state\":{\"n\":1}}\n",
    )
    .unwrap();
    let ok = spock(dir, &["trace", "counter.spock", "good.jsonl", "--model", "small", "--json"]);
    assert_eq!(ok.code, 0);
    let (ok_out, ok_err) = assert_all_streams_json(&ok);
    assert_eq!(ok_out.len(), 1);
    assert_eq!(ok_out[0]["outcome"]["kind"], "matches");
    assert!(ok_err.is_empty());

    // Missing trace file: stdout error JSON + stderr diagnostic JSON.
    let missing =
        spock(dir, &["trace", "counter.spock", "missing.jsonl", "--model", "small", "--json"]);
    assert_eq!(missing.code, 150);
    let (m_out, m_err) = assert_all_streams_json(&missing);
    assert_eq!(m_out.len(), 1);
    assert_eq!(m_out[0]["outcome"]["kind"], "error");
    assert_eq!(m_err.len(), 1);
    assert_eq!(m_err[0]["kind"], "diagnostic");

    // Invalid trace syntax: stdout error JSON + stderr diagnostic JSON (no ANSI escapes).
    let broken_trace = dir.join("broken.trace");
    fs::write(&broken_trace, "init\n  n = true\n").unwrap();
    let bad_tr =
        spock(dir, &["trace", "counter.spock", "broken.trace", "--model", "small", "--json"]);
    assert_eq!(bad_tr.code, 150);
    let (bt_out, bt_err) = assert_all_streams_json(&bad_tr);
    assert_eq!(bt_out.len(), 1);
    assert_eq!(bt_out[0]["outcome"]["kind"], "error");
    assert_eq!(bt_err.len(), 1);
    assert_eq!(bt_err[0]["kind"], "diagnostic");
}
