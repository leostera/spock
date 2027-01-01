use std::{
    fs,
    path::Path,
    process::{Command, Output},
};

const MODEL: &str = "struct State{x:u8}impl State{action init()->State{State{x:0u8}}action next(self)->State{State{x:(self.x+1u8)%4u8}}fn safe(self)->Bool{self.x<=3u8}}model four{init=State::init;next=State::next;invariants=[State::safe];}";

fn run(root: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_spock"))
        .current_dir(root)
        .args(args)
        .env("NO_COLOR", "1")
        .env("SPOCK_WORKERS", "1")
        .env("SPOCK_CACHE_DIR", root.join("cache"))
        .output()
        .unwrap()
}

fn project() -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    // Tests cannot inherit an unrelated configuration above their temporary root.
    fs::create_dir(dir.path().join(".git")).unwrap();
    fs::create_dir(dir.path().join("spec")).unwrap();
    fs::write(dir.path().join("spec/four.spock"), MODEL).unwrap();
    dir
}

fn config(root: &Path, text: &str) {
    fs::write(root.join("spock.toml"), text).unwrap();
}

fn report(output: &Output) -> serde_json::Value {
    serde_json::from_slice(&output.stdout).unwrap_or_else(|_| panic!("{output:?}"))
}

#[test]
fn init_creates_a_commented_starter_that_preserves_existing_defaults() {
    let dir = project();
    let out = run(dir.path(), &["init"]);
    assert!(out.status.success(), "{out:?}");
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.starts_with("created spock.toml\n"), "{stdout}");
    assert!(stdout.contains("next steps:") && stdout.contains("spock skill"), "{stdout}");
    let text = fs::read_to_string(dir.path().join("spock.toml")).unwrap();
    assert!(text.contains("[check]") && text.contains("# max_distinct"));
    assert!(text.contains("gpu = false") && text.contains("Next steps after `spock init`"));
    let before = run(dir.path(), &["check", "--json", "--no-config", "--no-cache"]);
    let after = run(dir.path(), &["--json", "--no-cache"]);
    assert!(before.status.success() && after.status.success(), "{before:?} {after:?}");
    assert_eq!(report(&before)["distinct"], 4);
    assert_eq!(report(&after)["distinct"], 4);
    assert_eq!(report(&before)["outcome"], report(&after)["outcome"]);
}

#[test]
fn configured_limits_apply_to_bare_and_explicit_check_and_cli_wins() {
    let dir = project();
    config(dir.path(), "[check]\nmax_distinct = 1\n");
    for args in [vec!["--json", "--no-cache"], vec!["check", "--json", "--no-cache"]] {
        let out = run(dir.path(), &args);
        assert_eq!(out.status.code(), Some(150), "{out:?}");
        assert_eq!(report(&out)["outcome"]["kind"], "error");
        assert_eq!(report(&out)["passed"], false);
    }
    for prefix in [vec![], vec!["check"]] {
        let mut args = prefix;
        args.extend(["--json", "--no-cache", "--max-distinct", "8"]);
        let out = run(dir.path(), &args);
        assert!(out.status.success(), "{out:?}");
        assert_eq!(report(&out)["distinct"], 4);
    }
}

#[test]
fn a_warm_success_cache_cannot_bypass_a_configured_limit() {
    let dir = project();
    let warm = run(dir.path(), &["check", "--json"]);
    assert!(warm.status.success(), "{warm:?}");
    config(dir.path(), "[check]\nmax_distinct = 1");
    let capped = run(dir.path(), &["check", "--json"]);
    assert_eq!(capped.status.code(), Some(150), "{capped:?}");
    assert_eq!(report(&capped)["passed"], false);
    let ignored = run(dir.path(), &["check", "--json", "--no-config"]);
    assert!(ignored.status.success(), "{ignored:?}");
    assert_eq!(report(&ignored)["distinct"], 4);
}

#[test]
fn gpu_defaults_and_overrides_use_the_real_cpu_fallback_without_requiring_hardware() {
    let dir = project();
    // A view is ineligible before device selection, even on a GPU that supports u8.
    let model = MODEL
        .replace("fn safe", "fn key(self) -> u8 { self.x } fn safe")
        .replace("init=", "view = State::key; init=");
    fs::write(dir.path().join("spec/four.spock"), model).unwrap();
    config(dir.path(), "[check]\ngpu = true\nmax_distinct = 1");
    let inherited = run(dir.path(), &["check", "--json", "--max-distinct", "8", "--no-cache"]);
    assert!(inherited.status.success(), "{inherited:?}");
    assert_eq!(report(&inherited)["distinct"], 4);
    let notes = String::from_utf8_lossy(&inherited.stderr);
    assert!(notes.contains("GPU ineligible") && notes.contains("falling back to CPU"), "{notes}");
    let cpu =
        run(dir.path(), &["check", "--json", "--no-gpu", "--max-distinct", "8", "--no-cache"]);
    assert!(cpu.status.success(), "{cpu:?}");
    assert!(!String::from_utf8_lossy(&cpu.stderr).contains("GPU"), "{cpu:?}");
    config(dir.path(), "[check]\ngpu = false");
    let explicit = run(dir.path(), &["check", "--json", "--gpu", "--no-cache"]);
    assert!(explicit.status.success(), "{explicit:?}");
    assert!(String::from_utf8_lossy(&explicit.stderr).contains("GPU ineligible"));
    for args in [vec!["check", "--gpu", "--no-gpu"], vec!["check", "--gpu", "--symbolic"]] {
        assert_eq!(run(dir.path(), &args).status.code(), Some(2));
    }
}

#[test]
fn nearest_ancestor_is_used_without_rebasing_source_paths() {
    let dir = project();
    config(dir.path(), "[check]\nmax_distinct = 1");
    let nested = dir.path().join("spec");
    let args = ["check", "four.spock", "--json", "--no-cache"];
    assert_eq!(run(&nested, &args).status.code(), Some(150));
    config(&nested, "[check]\nmax_distinct = 8");
    let out = run(&nested, &args);
    assert!(out.status.success(), "{out:?}");
    // Finding the parent config must not turn an absent ./spec into the parent's ./spec.
    fs::create_dir(dir.path().join("other")).unwrap();
    let out = run(&dir.path().join("other"), &["check", "--json"]);
    assert_eq!(out.status.code(), Some(150), "{out:?}");
    assert!(!out.status.success());
}

#[test]
fn explicit_config_and_opt_out_never_fall_back_to_discovery() {
    let dir = project();
    config(dir.path(), "this is not TOML");
    fs::write(dir.path().join("ci.toml"), "[check]\nmax_distinct = 8").unwrap();
    for args in [
        vec!["check", "--config", "ci.toml", "--json"],
        vec!["--config", "ci.toml", "--json"],
        vec!["check", "--no-config", "--json"],
    ] {
        let out = run(dir.path(), &args);
        assert!(out.status.success(), "{out:?}");
        assert_eq!(report(&out)["distinct"], 4);
    }
    let absent = run(dir.path(), &["check", "--config", "absent.toml", "--json"]);
    assert_eq!(absent.status.code(), Some(150));
    assert!(absent.stdout.is_empty());
    assert!(String::from_utf8_lossy(&absent.stderr).contains("absent.toml"));
    assert_eq!(
        run(dir.path(), &["check", "--config", "ci.toml", "--no-config"]).status.code(),
        Some(2)
    );
}

#[test]
fn malformed_unknown_and_unreadable_configs_fail_before_model_discovery() {
    let dir = project();
    fs::remove_dir_all(dir.path().join("spec")).unwrap();
    for text in [
        "[check]\ngpu = 'yes'",
        "[check]\nmax_states = 2",
        "[chek]\ngpu = true",
        "[check]\nmax_distinct = -1",
        "[check]\ngpu = true\ngpu = false",
    ] {
        config(dir.path(), text);
        let out = run(dir.path(), &["check", "--json"]);
        assert_eq!(out.status.code(), Some(150), "{text}: {out:?}");
        assert!(out.stdout.is_empty());
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(err.contains("spock.toml") && !err.contains("./spec"), "{err}");
    }
    fs::write(dir.path().join("spock.toml"), b"\xff").unwrap();
    assert_eq!(run(dir.path(), &["check"]).status.code(), Some(150));
    fs::remove_file(dir.path().join("spock.toml")).unwrap();
    fs::create_dir(dir.path().join("spock.toml")).unwrap();
    let out = run(dir.path(), &["check", "--json"]);
    assert_eq!(out.status.code(), Some(150), "{out:?}");
    assert!(out.stdout.is_empty());
}

#[test]
fn unrelated_commands_and_help_do_not_load_checker_configuration() {
    let dir = project();
    config(dir.path(), "not TOML");
    for args in [
        vec!["--help"],
        vec!["check", "--help"],
        vec!["init", "--help"],
        vec!["fmt", "--check", "spec"],
        vec!["skill"],
    ] {
        let out = run(dir.path(), &args);
        // fmt can differ, but it must not fail to parse checker configuration.
        assert!(matches!(out.status.code(), Some(0 | 1)), "{out:?}");
        assert!(!String::from_utf8_lossy(&out.stderr).contains("spock.toml"));
    }
    let ir = run(dir.path(), &["x", "ir", "--symbolic"]);
    assert!(ir.status.success(), "{ir:?}");
    config(dir.path(), "[check]\ngpu = true");
    let symbolic = run(dir.path(), &["x", "ir", "--symbolic"]);
    assert!(symbolic.status.success(), "{symbolic:?}");
    assert!(!String::from_utf8_lossy(&symbolic.stderr).contains("GPU"));
}

#[test]
fn init_can_create_a_directory_but_never_replaces_a_manifest_or_directory() {
    let dir = tempfile::tempdir().unwrap();
    let first = run(dir.path(), &["init", "new/project"]);
    assert!(first.status.success(), "{first:?}");
    let path = dir.path().join("new/project/spock.toml");
    fs::write(&path, "keep exactly these bytes").unwrap();
    let second = run(dir.path(), &["init", "new/project"]);
    assert_eq!(second.status.code(), Some(150));
    assert_eq!(fs::read_to_string(&path).unwrap(), "keep exactly these bytes");
    assert!(second.stdout.is_empty());
    assert_eq!(fs::read_dir(path.parent().unwrap()).unwrap().count(), 1);
    fs::remove_file(&path).unwrap();
    fs::create_dir(&path).unwrap();
    assert_eq!(run(dir.path(), &["init", "new/project"]).status.code(), Some(150));
    assert!(path.is_dir());
}

#[test]
fn concurrent_initializers_publish_one_complete_file() {
    let dir = tempfile::tempdir().unwrap();
    let mut children: Vec<_> = (0..2)
        .map(|_| {
            Command::new(env!("CARGO_BIN_EXE_spock"))
                .current_dir(dir.path())
                .arg("init")
                .stdout(std::process::Stdio::piped())
                .stderr(std::process::Stdio::piped())
                .spawn()
                .unwrap()
        })
        .collect();
    let mut codes: Vec<_> = children
        .drain(..)
        .map(|child| child.wait_with_output().unwrap().status.code().unwrap())
        .collect();
    codes.sort_unstable();
    assert_eq!(codes, [0, 150]);
    let contents = fs::read_to_string(dir.path().join("spock.toml")).unwrap();
    assert!(
        contents.starts_with("# Project defaults") && contents.ends_with("gpu = false\n"),
        "{contents}"
    );
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 1);
}

#[cfg(unix)]
#[test]
fn config_symlinks_are_read_but_init_refuses_existing_and_dangling_links() {
    use std::os::unix::fs::symlink;
    let dir = project();
    let target = dir.path().join("settings.toml");
    let text = "[check]\nmax_distinct = 1";
    fs::write(&target, text).unwrap();
    let link = dir.path().join("spock.toml");
    symlink("settings.toml", &link).unwrap();
    assert_eq!(run(dir.path(), &["check", "--json"]).status.code(), Some(150));
    assert_eq!(run(dir.path(), &["init"]).status.code(), Some(150));
    assert_eq!(fs::read_to_string(&target).unwrap(), text);
    fs::remove_file(&target).unwrap();
    let out = run(dir.path(), &["check", "--json"]);
    assert_eq!(out.status.code(), Some(150));
    assert!(out.stdout.is_empty());
    assert!(String::from_utf8_lossy(&out.stderr).contains("spock.toml"));
    assert_eq!(run(dir.path(), &["init"]).status.code(), Some(150));
    assert!(!target.exists());
    assert!(fs::symlink_metadata(link).unwrap().file_type().is_symlink());
}
