//! `spock check` as people and the oracle run it: its text, its JSON report (RFD0003) and its
//! raw exit codes (TLC's). Suite expectation semantics are exercised in suites.rs.

use std::{path::PathBuf, process::Command, sync::OnceLock};

use serde_json::{Value, json};

struct Run {
    code: i32,
    stdout: String,
    stderr: String,
}

/// A cache of these tests' own, so they neither read nor fill the user's.
fn cache() -> &'static PathBuf {
    static DIR: OnceLock<PathBuf> = OnceLock::new();
    DIR.get_or_init(|| tempfile::tempdir().expect("a temporary directory").keep())
}

fn spock(args: &[&str]) -> Run {
    let output = Command::new(env!("CARGO_BIN_EXE_spock"))
        .current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .env("SPOCK_CACHE_DIR", cache())
        .args(args)
        .args(["--workers", "2", "--ignore-expect"])
        .output()
        .expect("spock runs");
    Run {
        code: output.status.code().unwrap_or(-1),
        stdout: String::from_utf8_lossy(&output.stdout).into_owned(),
        stderr: String::from_utf8_lossy(&output.stderr).into_owned(),
    }
}

fn json(args: &[&str]) -> (i32, Value) {
    let run = spock(&[args, &["--json"]].concat());
    let report =
        serde_json::from_str(&run.stdout).unwrap_or_else(|e| panic!("{e}: {}", run.stdout));
    (run.code, report)
}

#[test]
fn a_complete_run_says_how_much_it_explored() {
    let run = spock(&["check", "specs/two_phase.spock"]);
    assert_eq!(run.code, 0, "{}", run.stderr);
    assert!(
        run.stdout.starts_with("three_rms: ok, 288 distinct states, depth 11 ("),
        "{}",
        run.stdout
    );
}

#[test]
fn a_violation_shows_a_shortest_behavior_as_updates() {
    let run = spock(&["check", "specs/lost_update.spock", "--model", "two_procs"]);
    assert_eq!(run.code, 12);
    let expected = "\
error: invariant State::no_lost_update is violated
  --> specs/lost_update.spock:39:8
   |
39 |     fn no_lost_update(self) -> Bool {
   |        ^^^^^^^^^^^^^^
a shortest behavior to a state that violates it, 5 states:
  1  State::init
       x = 0
       pc = {a -> Read, b -> Read}
       reg = {a -> 0, b -> 0}
";
    assert!(run.stdout.starts_with(expected), "{}", run.stdout);
    let rest = "\
  2  State::read(a)
       pc[a] = Write
  3  State::read(b)
       pc[b] = Write
  4  State::write(a)
       x = 1
       pc[a] = Done
  5  State::write(b)
       pc[b] = Done
";
    assert!(run.stdout.contains(rest), "{}", run.stdout);
}

#[test]
fn values_print_as_spock_writes_them() {
    let run = spock(&["check", "crates/spock/tests/fixtures/values.spock"]);
    assert_eq!(run.code, 12);
    let first = "\
  1  State::init
       o = None
       t = (1, true)
       s = []
       m = {Ping}
       inner = Inner { a: 0, b: false }
       k = {a -> 0, b -> 0}
  2  State::next
       o = Some(3)
       s = [7]
       m = {Ping, Data { from: a, n: 2 }, Pair(1, false)}
       inner.a = 1
       k[a] = 5
";
    assert!(run.stdout.contains(first), "{}", run.stdout);
}

#[test]
fn a_legacy_inline_integer_range_loads_and_checks() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("legacy-range.spock");
    std::fs::write(
        &spec,
        r#"
        struct State { x: 0..=2 }
        impl State {
            action init() -> State { State { x: 0 } }
            action next(self) -> State {
                require self.x < 2;
                State { x: self.x + 1 }
            }
        }
        model m { init = State::init; next = State::next; deadlock = false; }
        "#,
    )
    .unwrap();
    // This invokes the selected profile's CLI, also in cargo test --release.
    let run = spock(&["check", spec.to_str().unwrap(), "--no-cache"]);
    assert_eq!(run.code, 0, "{}\n{}", run.stdout, run.stderr);
    assert!(run.stdout.starts_with("m: ok, 3 distinct states, depth 3 ("), "{}", run.stdout);
}

#[test]
fn a_range_check_points_at_the_field() {
    let run = spock(&["check", "crates/spock/tests/fixtures/range.spock"]);
    assert_eq!(run.code, 12);
    let expected = "\
error: invariant State.x: 0..=2 is violated
 --> crates/spock/tests/fixtures/range.spock:4:5
  |
4 |     x: 0..3,
  |     ^^^^^^^
a shortest behavior to a state that violates it, 4 states:
";
    assert!(run.stdout.starts_with(expected), "{}", run.stdout);
}

#[test]
fn the_json_report_writes_values_as_serde_does() {
    let (code, report) = json(&["check", "crates/spock/tests/fixtures/values.spock"]);
    assert_eq!(code, 12);
    assert_eq!(report["version"], 1);
    assert_eq!(report["model"], "m");
    assert_eq!(report["outcome"], json!({ "kind": "invariant", "name": "State::small" }));
    let state = &report["trace"][1]["state"];
    let first = &report["trace"][0];
    assert_eq!((&first["action"], &first["args"]), (&Value::Null, &json!([])));
    assert_eq!(report["trace"][1]["action"], "State::next");
    assert_eq!(state["o"], json!({ "Some": 3 }));
    assert_eq!(state["t"], json!([1, true]));
    assert_eq!(
        state["m"],
        json!(["Ping", { "Data": { "from": "a", "n": 2 } }, { "Pair": [1, false] }])
    );
    assert_eq!(state["inner"], json!({ "a": 1, "b": false }));
    assert_eq!(state["k"], json!([["a", 5], ["b", 0]]));
    // Fields keep the order the state struct declares.
    let run = spock(&["check", "crates/spock/tests/fixtures/values.spock", "--json"]);
    assert!(run.stdout.contains(r#""state":{"o":"#), "{}", run.stdout);
}

#[test]
fn steps_to_says_which_action_a_step_is() {
    let fixture = "crates/spock/tests/fixtures/steps.spock";
    let run = spock(&["check", fixture, "--model", "either"]);
    assert_eq!(run.code, 0, "{}", run.stdout);
    assert!(run.stdout.starts_with("either: ok, 4 distinct states, depth 4 ("), "{}", run.stdout);
    let (code, report) = json(&["check", fixture, "--model", "up_only"]);
    assert_eq!(code, 13);
    assert_eq!(report["outcome"], json!({ "kind": "step_property", "name": "State::counts" }));
    let actions: Vec<&Value> =
        report["trace"].as_array().unwrap().iter().map(|s| &s["action"]).collect();
    assert_eq!(actions, [&Value::Null, &json!("State::up"), &json!("State::reset")]);
}

#[test]
fn a_temporal_property_false_of_an_initial_state_is_reported_as_a_property() {
    let (code, report) = json(&["check", "crates/spock/tests/fixtures/property.spock"]);
    assert_eq!(code, 13);
    assert_eq!(report["outcome"], json!({ "kind": "property", "name": "State::starts_at_zero" }));
    assert_eq!(report["trace"], json!([{ "action": null, "args": [], "state": { "x": 1 } }]));
    assert_eq!(report["unchecked"], json!([]));
    assert_eq!(report.get("back_to"), None);
    assert_eq!(report.get("back_step"), None);
    let run = spock(&["check", "crates/spock/tests/fixtures/property.spock"]);
    let expected = "\
error: temporal property State::starts_at_zero is violated
  --> crates/spock/tests/fixtures/property.spock:16:19
   |
16 |     properties = [State::starts_at_zero];
   |                   ^^^^^^^^^^^^^^^^^^^^^
a behavior that violates it, 1 state:
";
    assert!(run.stdout.starts_with(expected), "{}", run.stdout);
}

#[test]
fn a_liveness_violation_is_a_behavior_that_ends_in_a_loop() {
    let fixture = "crates/spock/tests/fixtures/liveness.spock";
    let (code, report) = json(&["check", fixture, "--model", "unfair"]);
    assert_eq!(code, 13);
    assert_eq!(report["outcome"], json!({ "kind": "property", "name": "State::ticks" }));
    assert_eq!(report["trace"], json!([{ "action": null, "args": [], "state": { "hr": 1 } }]));
    assert_eq!(report["back_to"], json!(0));
    assert_eq!(report.get("back_step"), None);
    let run = spock(&["check", fixture, "--model", "unfair"]);
    assert!(
        run.stdout.contains("a behavior that violates it, 1 state, then stutters forever:\n"),
        "{}",
        run.stdout
    );
    let (code, report) = json(&["check", fixture, "--model", "fair"]);
    assert_eq!(code, 13);
    assert_eq!(report["outcome"], json!({ "kind": "property", "name": "State::stops_at_three" }));
    let hours: Vec<_> =
        report["trace"].as_array().unwrap().iter().map(|s| &s["state"]["hr"]).collect();
    assert_eq!(hours, [&json!(1), &json!(2), &json!(3)]);
    assert_eq!(report["back_to"], json!(0));
    assert_eq!(report["back_step"], json!({ "action": "State::next", "args": [] }));
    assert_eq!(report["unchecked"], json!([]));
    let run = spock(&["check", fixture, "--model", "fair"]);
    assert!(
        run.stdout
            .contains("a behavior that violates it, 3 states, then back to state 1 forever:\n"),
        "{}",
        run.stdout
    );
    assert!(
        run.stdout.contains("       hr = 3\n  back to 1: State::next\nfair: "),
        "{}",
        run.stdout
    );
}

#[test]
fn a_false_assumption_stops_the_check_before_any_state() {
    let fixture = "crates/spock/tests/fixtures/assumptions.spock";
    let run = spock(&["check", fixture, "--model", "two"]);
    assert_eq!(run.code, 0, "{}", run.stderr);
    assert!(run.stdout.starts_with("two: ok, 0 distinct states, depth 0 ("), "{}", run.stdout);
    let run = spock(&["check", fixture, "--model", "three"]);
    assert_eq!(run.code, 10);
    let expected = "\
error: assumption even is false
 --> crates/spock/tests/fixtures/assumptions.spock:9:4
  |
9 | fn even() -> Bool {
  |    ^^^^
three: 0 distinct states, depth 0 (";
    assert!(run.stdout.starts_with(expected), "{}", run.stdout);
    let (code, report) = json(&["check", fixture, "--model", "three"]);
    assert_eq!(code, 10);
    assert_eq!(report["outcome"], json!({ "kind": "assumption", "name": "even" }));
    assert_eq!((&report["distinct"], &report["depth"]), (&json!(0), &json!(0)));
    assert_eq!(report["trace"], json!([]));
}

#[test]
fn the_json_report_has_the_counts_of_a_complete_run() {
    let (code, report) = json(&["check", "specs/ewd840.spock", "--model", "ring_of_3"]);
    assert_eq!(code, 0);
    assert_eq!(
        (report["outcome"]["kind"].as_str(), &report["distinct"], &report["depth"]),
        (Some("ok"), &json!(302), &json!(9))
    );
    assert_eq!(report["trace"], json!([]));
}

#[test]
fn a_spec_with_an_error_still_gets_a_report() {
    let (code, report) = json(&["check", "crates/spock/tests/fixtures/errors.spock"]);
    assert_eq!(code, 150);
    assert_eq!(report["outcome"]["kind"], "error");
    assert_eq!(report["outcome"]["location"]["file"], "crates/spock/tests/fixtures/errors.spock");
    let run = spock(&["check", "specs/no_such.spock"]);
    assert_eq!(run.code, 150);
    assert!(run.stderr.contains("specs/no_such.spock: "), "{}", run.stderr);
}

#[test]
fn errors_in_different_items_are_reported_together() {
    let run = spock(&["check", "crates/spock/tests/fixtures/errors.spock"]);
    assert_eq!(run.code, 150);
    let errors: Vec<&str> = run.stderr.lines().filter(|l| l.starts_with("error: ")).collect();
    assert_eq!(
        errors,
        [
            "error: expected `Int`, found `Bool`",
            "error: `State` has no field y",
            "error: expected `Bool`, found `Int`",
        ],
        "{}",
        run.stderr
    );
    assert!(run.stderr.ends_with("\n3 errors\n"), "{}", run.stderr);
    // The report's outcome is the first.
    let (_, report) = json(&["check", "crates/spock/tests/fixtures/errors.spock"]);
    assert_eq!(report["outcome"]["location"]["line"], 3);
}

/// The oracle runs `spock check --model` on each pair: the spec must have that model, and it
/// must lower.
#[test]
fn every_pair_names_a_model_that_lowers() {
    let root = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");
    let text = std::fs::read_to_string(format!("{root}/specs/pairs.json")).unwrap();
    let pairs: Vec<Value> = serde_json::from_str(&text).unwrap();
    assert!(!pairs.is_empty());
    for pair in pairs {
        let (spec, model) = (pair["spock"].as_str().unwrap(), pair["model"].as_str().unwrap());
        let path = format!("{root}/{spec}");
        let source = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{spec}: {e}"));
        // The path from here, so that the files the spec uses are found next to it.
        if let Err(d) = spock_types::load(&path, &source, Some(model)) {
            panic!("{spec} {model}: {}", d.render(spec, &source));
        }
    }
}

#[test]
fn a_second_run_is_answered_from_the_cache_with_the_same_output() {
    let dir = tempfile::tempdir().unwrap();
    let location = dir.path().to_str().unwrap();
    let args = ["check", "specs/two_phase.spock", "--cache-dir", location];
    // Ask for the GPU so the first run takes the GPU path where the machine has one
    // (elsewhere it falls back to the CPU). A GPU success is the same answer as the
    // CPU, so it is stored under the same report key and a default run must not re-check.
    let first = spock(&[&args[..], &["--gpu"]].concat());
    let second = spock(&args);
    assert_eq!((second.code, &second.stdout), (first.code, &first.stdout));
    assert!(!first.stderr.contains("answered from the cache"), "{}", first.stderr);
    assert!(
        second.stderr.starts_with("spock: answered from the cache (checked "),
        "{}",
        second.stderr
    );
    let cpu = spock(&[&args[..], &["--no-gpu"]].concat());
    assert_eq!((cpu.code, &cpu.stdout), (first.code, &first.stdout));
    assert!(
        cpu.stderr.starts_with("spock: answered from the cache (checked "),
        "GPU and CPU share the report key: {}",
        cpu.stderr
    );
    // The cached run prints the first run's time; a fresh run takes its own.
    let untimed = |stdout: &str| stdout.split(" generated in ").next().unwrap().to_string();
    let uncached = spock(&[&args[..], &["--no-cache"]].concat());
    assert_eq!((uncached.code, untimed(&uncached.stdout)), (first.code, untimed(&first.stdout)));
    assert!(!uncached.stderr.contains("answered from the cache"), "{}", uncached.stderr);
}

#[test]
fn changing_an_imported_rule_invalidates_the_cache() {
    let dir = tempfile::tempdir().unwrap();
    let cache_dir = dir.path().join("cache");
    let rules = dir.path().join("rules.spock");
    let main = dir.path().join("main.spock");
    std::fs::write(&rules, "fn ok(x: Int) -> Bool { x <= 1 }\n").unwrap();
    std::fs::write(
        &main,
        "use rules;
struct State { x: 0..=2 }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State { Self { x: if self.x < 1 { self.x + 1 } else { 0 } } }
    fn inv(self) -> Bool { rules::ok(self.x) }
}
model m { init = State::init; next = State::next; invariants = [State::inv]; }
",
    )
    .unwrap();
    let args = ["check", main.to_str().unwrap(), "--cache-dir", cache_dir.to_str().unwrap()];
    let first = spock(&args);
    assert_eq!(first.code, 0, "stdout:\n{}\nstderr:\n{}", first.stdout, first.stderr);
    assert!(!first.stderr.contains("answered from the cache"), "{}", first.stderr);

    let second = spock(&args);
    assert_eq!(second.code, 0, "stdout:\n{}\nstderr:\n{}", second.stdout, second.stderr);
    assert!(second.stderr.contains("answered from the cache"), "{}", second.stderr);

    std::fs::write(&rules, "fn ok(x: Int) -> Bool { x == 0 }\n").unwrap();
    let after = spock(&args);
    assert_ne!(after.code, 0, "modified imported rule should fail invariant:\n{}", after.stdout);
    assert!(!after.stderr.contains("answered from the cache"), "{}", after.stderr);
}

#[test]
fn exclusive_range_with_i64_min_is_empty_without_overflow() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("min_range.spock");
    std::fs::write(
        &spec,
        "const MINI: Int = -9223372036854775808;
struct State { x: Int }
impl State {
    action init() -> State { State { x: MINI } }
    action next(self) -> State { self }
    fn checks(self) -> Bool {
        (0..self.x).len() == 0
            && (MINI..self.x).len() == 0
            && !(0 in 0..self.x)
            && !(MINI in MINI..self.x)
            && (all k in 0..self.x { false })
            && (all k in MINI..self.x { false })
            && (0..3).len() == 3
            && (2 in 0..3)
            && !(3 in 0..3)
    }
}
model m { init = State::init; next = State::next; invariants = [State::checks]; }",
    )
    .unwrap();
    let run = spock(&["check", spec.to_str().unwrap(), "--no-cache"]);
    assert_eq!(run.code, 0, "stdout:\n{}\nstderr:\n{}", run.stdout, run.stderr);
}

#[test]
fn check_gpu_matches_cpu_and_falls_back_when_ineligible() {
    // 1. Eligible model: exact parity on outcome, distinct, generated, depth with CPU.
    let (cpu_code, cpu) = json(&["check", "specs/two_phase.spock", "--no-cache"]);
    let (gpu_code, gpu) = json(&["check", "specs/two_phase.spock", "--gpu"]);
    assert_eq!(cpu_code, 0);
    assert_eq!(gpu_code, 0);
    assert_eq!(gpu["outcome"], cpu["outcome"]);
    assert_eq!(gpu["distinct"], cpu["distinct"]);
    assert_eq!(gpu["generated"], cpu["generated"]);
    assert_eq!(gpu["depth"], cpu["depth"]);

    // 2. Violation on GPU replays on CPU to produce the exact shortest trace and exit 12.
    let (cpu_code, cpu) =
        json(&["check", "specs/hanoi.spock", "--model", "three_disks", "--no-cache"]);
    let (gpu_code, gpu) = json(&["check", "specs/hanoi.spock", "--model", "three_disks", "--gpu"]);
    assert_eq!(cpu_code, 12);
    assert_eq!(gpu_code, 12);
    assert_eq!(gpu["outcome"], cpu["outcome"]);
    assert_eq!(gpu["trace"].as_array().unwrap().len(), cpu["trace"].as_array().unwrap().len());

    // 3. Ineligible model (temporal liveness property): falls back cleanly to CPU engine.
    let run =
        spock(&["check", "specs/flash_with_mutex.spock", "--model", "live", "--gpu", "--no-cache"]);
    assert_eq!(run.code, 0, "stdout:\n{}\nstderr:\n{}", run.stdout, run.stderr);
    assert!(run.stderr.contains("falling back to CPU engine"), "stderr:\n{}", run.stderr);
}

#[test]
fn a_timed_cpu_check_does_not_open_the_report_cache() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("reports");
    let args =
        ["check", "specs/two_phase.spock", "--no-gpu", "--cache-dir", path.to_str().unwrap()];
    let timed = spock(&[&args[..], &["--max-seconds", "30"]].concat());
    assert_eq!(timed.code, 0, "{}", timed.stderr);
    assert!(!path.exists());
    let plain = spock(&args);
    assert_eq!(plain.code, 0, "{}", plain.stderr);
    assert!(path.join("v1/store").is_file());
}

#[test]
fn explicit_wall_time_limits_are_distinct_from_symbolic_timeouts() {
    let model = "specs/two_phase.spock";
    let bad = spock(&["check", model, "--timeout", "2"]);
    assert_ne!(bad.code, 0);
    assert!(bad.stderr.contains("--symbolic"), "{}", bad.stderr);
    let both = spock(&["check", model, "--max-seconds", "1", "--symbolic"]);
    assert_ne!(both.code, 0);
    assert!(both.stderr.contains("--max-seconds"), "{}", both.stderr);
    // A cached success cannot answer a zero-budget run, and a timeout
    // cannot poison the unbounded cache.
    assert_eq!(json(&["check", model]).0, 0);
    for flag in ["--gpu", "--no-gpu"] {
        let (code, report) = json(&["check", model, "--max-seconds", "0", flag]);
        assert_ne!(code, 0);
        assert_eq!(report["outcome"]["kind"], "error", "{report}");
        assert!(report["outcome"]["message"].as_str().unwrap().contains("time limit"));
        assert_eq!(report["depth"], 0);
        assert_eq!(report["distinct"], 0);
    }
    assert_eq!(json(&["check", model]).0, 0);
}

#[test]
fn gpu_checking_is_opt_in_and_default_checks_stay_on_the_cpu() {
    // A default `spock check` is a CPU check. A tiny model must not pay a GPU launch, and
    // a larger one must not silently switch backends just because a GPU exists.
    let tiny = "struct State { a: Rational, steps: Int }
        impl State {
            action init() -> State { State { a: Rational::new(0, 1), steps: 0 } }
            action next(self) -> State {
                require self.steps < 5;
                State { a: self.a + Rational::new(1, 3), steps: self.steps + 1 }
            }
        }
        model m { init = State::init; next = State::next; deadlock = false; }";
    let dir = tempfile::tempdir().unwrap();
    let tiny_path = dir.path().join("tiny_rational.spock");
    std::fs::write(&tiny_path, tiny).unwrap();
    let tiny_run = spock(&["check", tiny_path.to_str().unwrap(), "--no-cache", "--no-config"]);
    assert_eq!(tiny_run.code, 0, "{}", tiny_run.stderr);
    assert!(tiny_run.stdout.contains("6 distinct states"), "{}", tiny_run.stdout);
    assert!(
        !tiny_run.stderr.contains("GPU"),
        "a tiny default check must not mention the GPU: {}",
        tiny_run.stderr
    );

    // A model larger than the static tiny budget still stays on the CPU by default.
    let large_run = spock(&["check", "specs/elevator.spock", "--model", "safety_small", "--no-cache"]);
    assert_eq!(large_run.code, 0, "{}", large_run.stderr);
    assert!(large_run.stdout.contains("4,122 distinct states"), "{}", large_run.stdout);
    assert!(
        !large_run.stderr.contains("checked on"),
        "a default check must not check on the GPU: {}",
        large_run.stderr
    );

    // Asking for the GPU exercises it, and the note names the backend.
    let gpu_run =
        spock(&["check", "specs/elevator.spock", "--model", "safety_small", "--no-cache", "--gpu"]);
    assert_eq!(gpu_run.code, 0, "{}", gpu_run.stderr);
    assert!(gpu_run.stdout.contains("4,122 distinct states"), "{}", gpu_run.stdout);
    let gpu_note = gpu_run.stderr.contains("checked on Metal GPU")
        || gpu_run.stderr.contains("checked on CUDA GPU")
        || gpu_run.stderr.contains("GPU ineligible");
    assert!(gpu_note, "explicit --gpu must reach the GPU path: {}", gpu_run.stderr);
}
