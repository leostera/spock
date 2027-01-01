//! End-to-end `spock migrate --completed-recording`: reader -> prepare -> table ->
//! verdict -> CLI. `TraceKit.tla` is the reviewed upstream module, vendored verbatim
//! under `spock_migrate/tests/fixtures/tracekit` with its Apache-2.0 license; the
//! model, config and recordings are written to a private temporary directory.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn spock() -> Command {
    Command::new(env!("CARGO_BIN_EXE_spock"))
}

const MODEL: &str = r#"---- MODULE Driver ----
EXTENDS Naturals, Sequences, TraceKit
VARIABLE pos, value
Init == /\ pos = 1 /\ value = 0
Sweep == /\ value = 5 /\ value' = 0 /\ UNCHANGED pos
Consume ==
    /\ value # 5
    /\ LET ev == StreamEvent(pos)
           n == ev.amount
       IN /\ ev.e # "End"
          /\ n >= 0
          /\ value' = n
    /\ pos' = pos + 1
Next == Sweep \/ Consume
Safe == value < 10
====
"#;
const CONFIG: &str = "INIT Init\nNEXT Next\nINVARIANT Safe\nCHECK_DEADLOCK FALSE\n";
const TRACEKIT: &str = include_str!("../../spock_migrate/tests/fixtures/tracekit/TraceKit.tla");

/// A scratch directory holding the reviewed TraceKit module and the model above.
struct Fixture {
    dir: tempfile::TempDir,
}

impl Fixture {
    fn new() -> Self {
        let dir = tempfile::tempdir().unwrap();
        std::fs::write(dir.path().join("TraceKit.tla"), TRACEKIT).unwrap();
        std::fs::write(dir.path().join("Driver.tla"), MODEL).unwrap();
        std::fs::write(dir.path().join("Driver.cfg"), CONFIG).unwrap();
        Self { dir }
    }

    fn path(&self, name: &str) -> PathBuf {
        self.dir.path().join(name)
    }

    /// Write a recording with the given raw NDJSON lines and, optionally, its marker.
    fn recording(&self, name: &str, lines: &[&str], completed: bool) -> PathBuf {
        let mut text = String::new();
        for line in lines {
            text.push_str(line);
            text.push('\n');
        }
        let path = self.path(name);
        std::fs::write(&path, text).unwrap();
        if completed {
            let mut marker = path.as_os_str().to_owned();
            marker.push(".eof");
            std::fs::write(PathBuf::from(marker), "").unwrap();
        }
        path
    }

    fn migrate(&self, recording: &Path) -> Output {
        spock()
            .args(["migrate", "Driver.tla", "--json", "--completed-recording"])
            .arg(recording)
            .current_dir(self.dir.path())
            .output()
            .unwrap()
    }
}

fn json(output: &Output) -> serde_json::Value {
    serde_json::from_slice(&output.stdout).expect("json report on stdout")
}

#[test]
fn accepts_a_completed_recording_through_the_cli() {
    let f = Fixture::new();
    let path = f.recording(
        "ok.ndjson",
        &[r#"{"e":"Amount","amount":5}"#, r#"{"e":"Amount","amount":3}"#],
        true,
    );
    let out = f.migrate(&path);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let report = json(&out);
    assert_eq!(report["mode"], "completed_recording");
    assert_eq!(report["accepted"], true);
    assert_eq!(report["verdict"], "accepted");
    assert_eq!(report["events"], 2);
    assert_eq!(report["target"], "spock");
    assert_eq!(report["recording_sha256"].as_str().unwrap().len(), 64);
    assert_eq!(report["source_digest"].as_str().unwrap().len(), 64);
    // Event payloads and model code must not leak into the report.
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(!text.contains("amount"), "{text}");
    assert!(!text.contains("struct State"), "{text}");
    // A recording whose only event no step can take stalls before EOF.
    let short = f.recording("short.ndjson", &[r#"{"e":"Amount","amount":-1}"#], true);
    let out = f.migrate(&short);
    assert!(!out.status.success());
    assert_eq!(json(&out)["verdict"], "stalled");
}

#[test]
fn rejects_incomplete_and_malformed_recordings_at_the_binding() {
    let f = Fixture::new();
    let cases: Vec<(&str, Vec<&str>, bool, &str)> = vec![
        ("missing-eof.ndjson", vec![r#"{"e":"Amount","amount":5}"#], false, "no .eof completion marker"),
        ("empty-tag.ndjson", vec![r#"{"e":""}"#], true, "empty event tag"),
        ("int-tag.ndjson", vec![r#"{"e":1}"#], true, "unsupported TraceKit event shape"),
        ("missing-tag.ndjson", vec![r#"{"amount":1}"#], true, "unsupported TraceKit event shape"),
        (
            "early-end.ndjson",
            vec![r#"{"e":"End"}"#, r#"{"e":"Amount","amount":5}"#],
            true,
            "premature End",
        ),
        (
            "collide.ndjson",
            vec![r#"{"e":"a.b"}"#, r#"{"e":"a_b"}"#],
            true,
            "collide on one event constructor",
        ),
    ];
    for (name, lines, completed, message) in cases {
        let path = f.recording(name, &lines, completed);
        let out = f.migrate(&path);
        assert!(!out.status.success(), "{name} was accepted");
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(err.contains(message), "{name}: {err}");
        // Diagnostics never carry event data.
        assert!(!err.contains("amount"), "{name}: {err}");
    }
}

#[test]
fn requires_a_tla_input_and_an_unshadowed_direct_tracekit() {
    let f = Fixture::new();
    let path = f.recording("ok.ndjson", &[r#"{"e":"Amount","amount":5}"#], true);
    let out = spock()
        .args(["migrate", "ok.ndjson", "--completed-recording"])
        .arg(&path)
        .current_dir(f.dir.path())
        .output()
        .unwrap();
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("requires a TLA+ input"));

    std::fs::write(f.path("Shadow.tla"), MODEL.replace("MODULE Driver", "MODULE Shadow").replace("EXTENDS Naturals, Sequences, TraceKit", "EXTENDS Naturals, Sequences")).unwrap();
    std::fs::write(f.path("Shadow.cfg"), CONFIG).unwrap();
    let out = spock()
        .args(["migrate", "Shadow.tla", "--completed-recording"])
        .arg(&path)
        .current_dir(f.dir.path())
        .output()
        .unwrap();
    assert!(!out.status.success());
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(err.contains("EXTENDS TraceKit"), "{err}");

    // `--completed-recording` never writes a model.
    let out = spock()
        .args(["migrate", "Driver.tla", "--completed-recording"])
        .arg(&path)
        .arg("-o")
        .arg(f.path("out.spock"))
        .current_dir(f.dir.path())
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(2));
    assert!(!f.path("out.spock").exists());
}

/// The replay must accept a recording past the 4096-entry reader window. `Driver`'s
/// `Sweep` arm leaves `pos` unchanged and reads nothing, so this also covers a trace
/// where GC states coexist with reads beyond the window.
#[test]
fn replays_a_recording_past_the_fifo_window() {
    let f = Fixture::new();
    for n in [4096usize, 4097, 4808] {
        let lines = vec![r#"{"e":"Amount","amount":5}"#; n];
        let path = f.recording(&format!("long{n}.ndjson"), &lines, true);
        let out = f.migrate(&path);
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        let report = json(&out);
        assert_eq!(report["events"], n);
        assert_eq!(report["verdict"], "accepted");
    }
    // A recording whose only event no step can take stalls before EOF.
    let stalled = f.recording("long-stalled.ndjson", &vec![r#"{"e":"Amount","amount":-1}"#; 4096], true);
    let out = f.migrate(&stalled);
    assert!(!out.status.success());
    assert_eq!(json(&out)["verdict"], "stalled");
}
