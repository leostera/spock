//! The migration guide's complete source files are executable, not illustrative pseudocode.
use std::{
    fs,
    path::Path,
    process::{Command, Output},
};

const GUIDE: &str = include_str!("../../../sites/spocklang.dev/content/migration.md");

fn project(root: &Path) {
    let mut files = 0;
    for block in GUIDE.split("```rust\n").skip(1) {
        let (source, _) = block.split_once("```\n").expect("closing Rust fence");
        let (first, _) = source.split_once('\n').expect("file marker");
        let path = first.strip_prefix("// spec/").expect("project-relative spec marker");
        assert!(!path.contains(".."));
        let destination = root.join("spec").join(path);
        fs::create_dir_all(destination.parent().unwrap()).unwrap();
        fs::write(destination, source).unwrap();
        files += 1;
    }
    assert_eq!(files, 2, "keep the guide's complete project tested");
}

fn run(root: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_spock"))
        .current_dir(root)
        .env("SPOCK_WORKERS", "1")
        .env("NO_COLOR", "1")
        .env("SPOCK_CACHE_DIR", root.join("cache"))
        .args(args)
        .output()
        .unwrap()
}

#[test]
fn migration_project_preserves_actual_failures_while_grading_expected_bugs() {
    let dir = tempfile::tempdir().unwrap();
    project(dir.path());
    let checked = run(dir.path(), &["check", "spec/", "--json", "--no-cache"]);
    assert!(checked.status.success(), "{checked:?}");
    let rows: Vec<serde_json::Value> = String::from_utf8_lossy(&checked.stdout)
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect();
    assert_eq!(rows.len(), 2);
    assert!(rows.iter().all(|r| r["passed"] == true && r["expectation_matched"] == true));
    let bug = rows.iter().find(|r| r["model"] == "bug").unwrap();
    assert_eq!(bug["outcome"]["kind"], "invariant");
    assert_eq!(bug["trace"].as_array().unwrap().len(), 3);
    let raw = run(
        dir.path(),
        &["check", "spec/main.spock", "--model", "bug", "--ignore-expect", "--json", "--no-cache"],
    );
    assert_eq!(raw.status.code(), Some(12), "{raw:?}");
    let quiet = run(dir.path(), &["check", "spec/", "--quiet", "--no-cache"]);
    assert!(quiet.status.success(), "{quiet:?}");
    assert!(quiet.stdout.starts_with(b".."), "{quiet:?}");
}

#[test]
fn reachable_cti_diagnostics_do_not_deny_the_separate_triage_witness() {
    let dir = tempfile::tempdir().unwrap();
    project(dir.path());
    let proof = run(
        dir.path(),
        &[
            "prove",
            "spec/",
            "--model",
            "bug",
            "--timeout",
            "2",
            "--triage-depth",
            "2",
            "--no-cache",
        ],
    );
    assert_eq!(proof.status.code(), Some(15), "{proof:?}");
    let text = String::from_utf8_lossy(&proof.stdout);
    assert!(text.contains("reachable in"), "{text}");
    assert!(text.contains("not graded as an expected reachable violation"), "{text}");
    assert!(!text.contains(", not a reachable violation"), "{text}");
}

#[test]
fn migration_project_formats_and_proves_the_named_safe_model() {
    let dir = tempfile::tempdir().unwrap();
    project(dir.path());
    let formatted = run(dir.path(), &["fmt", "spec/"]);
    assert!(formatted.status.success(), "{formatted:?}");
    let stable = run(dir.path(), &["fmt", "--check", "spec/"]);
    assert!(stable.status.success(), "{stable:?}");
    let proof = run(
        dir.path(),
        &[
            "prove",
            "spec/",
            "--model",
            "bounded",
            "--json",
            "--timeout",
            "2",
            "--triage-depth",
            "0",
            "--no-cache",
        ],
    );
    assert!(proof.status.success(), "{proof:?}");
    let report: serde_json::Value = serde_json::from_slice(&proof.stdout).unwrap();
    assert_eq!(report["outcome"]["kind"], "proved");
    assert_eq!(report["passed"], true);
    assert_eq!(report["unchecked"], serde_json::json!([]));
}
