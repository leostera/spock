use std::process::Command;

use serde_json::{Value, json};

const SPEC: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../specs/packet_sequence.spock");

#[test]
fn the_cli_reports_the_exact_packet_header_even_when_a_gpu_was_requested() {
    let out = Command::new(env!("CARGO_BIN_EXE_spock"))
        .args([
            "check",
            "--ignore-expect",
            SPEC,
            "--model",
            "no_reuse",
            "--gpu",
            "--no-cache",
            "--json",
        ])
        .output()
        .unwrap();
    let report: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(out.status.code(), Some(12), "{report}");
    // Fixed-width fields can run on the GPU. A violation still needs an exact CPU
    // replay, or a full CPU check if this machine has no supported GPU.
    let notes = String::from_utf8_lossy(&out.stderr);
    assert!(notes.contains("replayed on CPU") || notes.contains("falling back to CPU"), "{notes}");
    assert_eq!(report["outcome"], json!({"kind":"invariant","name":"State::never_zero"}));
    let trace = report["trace"].as_array().unwrap();
    assert_eq!(trace.len(), 3);
    for (step, n) in trace.iter().zip(["254", "255", "0"]) {
        assert_eq!(step["state"]["stream"], json!({"type":"u64","value":"18446744073709551615"}));
        assert_eq!(step["state"]["number"], json!({"type":"u8","value":n}));
    }
}
