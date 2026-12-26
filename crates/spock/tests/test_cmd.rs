//! End-to-end tests for `spock test`:
//! - `test name { .. }` discovery, inheritance (`..base;`), formatting (`spock fmt`), and filters
//! - `mode = trace` (persistent deterministic simulation workers for Python and JS/Bun)
//! - `mode = drive` (closed-loop model-driven testing with automatic `ddmin` shrinking)
//! - strict coverage gates, ghost-field exclusion, negative expectations, and `--seed` replay

use std::{fs, path::Path, process::Command};

use serde_json::Value;

fn spock_bin() -> &'static str {
    env!("CARGO_BIN_EXE_spock")
}

struct RunOut {
    code: i32,
    stdout: String,
    stderr: String,
}

fn run_spock(dir: &Path, args: &[&str]) -> RunOut {
    let out = Command::new(spock_bin()).current_dir(dir).args(args).output().expect("spawn spock");
    RunOut {
        code: out.status.code().unwrap_or(-1),
        stdout: String::from_utf8_lossy(&out.stdout).into_owned(),
        stderr: String::from_utf8_lossy(&out.stderr).into_owned(),
    }
}

const LEDGER_BASE: &str = r#"
struct State {
    available: Int,
    reserved: Int,
    #ever_reserved: Bool,
}

impl State {
    action init() -> State {
        State { available: 4, reserved: 0, #ever_reserved: false }
    }

    action reserve(self) -> State {
        require self.available > 0;
        State {
            available: self.available - 1,
            reserved: self.reserved + 1,
            #ever_reserved: true,
        }
    }

    action release(self) -> State {
        require self.reserved > 0;
        State {
            ..self,
            available: self.available + 1,
            reserved: self.reserved - 1,
        }
    }

    action next(self) -> State {
        any {
            self.reserve(),
            self.release(),
        }
    }

    fn conserved(self) -> Bool {
        self.available + self.reserved == 4
    }

    fn nonnegative(self) -> Bool {
        self.available >= 0 && self.reserved >= 0
    }
}

model ledger {
    init = State::init;
    next = State::next;
    invariants = [State::conserved, State::nonnegative];
    deadlock = false;
}
"#;

const PY_TRACE_WORKER_GOOD: &str = r#"
def run(ctx):
    avail = 4
    res = 0
    ctx.init({"available": avail, "reserved": res})
    for _ in range(ctx.steps):
        if avail > 0 and (res == 0 or ctx.int(2) == 0):
            avail -= 1
            res += 1
            ctx.step("reserve", {"available": avail, "reserved": res})
        elif res > 0:
            avail += 1
            res -= 1
            ctx.step("release", {"available": avail, "reserved": res})
"#;

const PY_TRACE_WORKER_BUGGY: &str = r#"
def run(ctx):
    avail = 4
    res = 0
    ctx.init({"available": avail, "reserved": res})
    for i in range(ctx.steps):
        if i == 2 and avail > 0:
            # Bug: drops a unit on reserve (violates conservation / diverges).
            avail -= 1
            ctx.step("reserve", {"available": avail, "reserved": res})
            return
        if avail > 0:
            avail -= 1
            res += 1
            ctx.step("reserve", {"available": avail, "reserved": res})
"#;

const PY_TRACE_WORKER_PARTIAL_COV: &str = r#"
def run(ctx):
    avail = 4
    res = 0
    ctx.init({"available": avail, "reserved": res})
    # Only ever reserves, never releases -> fails strict action coverage.
    if avail > 0:
        avail -= 1
        res += 1
        ctx.step("reserve", {"available": avail, "reserved": res})
"#;

const PY_DRIVE_HARNESS: &str = r#"
import json, sys

buggy = "--buggy" in sys.argv
unguarded = "--unguarded" in sys.argv
avail = 4
res = 0

for raw in sys.stdin:
    raw = raw.strip()
    if not raw:
        continue
    msg = json.loads(raw)
    op = msg["op"]
    if op == "quit":
        break
    if op == "reset":
        avail = 4
        res = 0
        print(json.dumps({"state": {"available": avail, "reserved": res}}), flush=True)
    elif op == "step":
        action = msg["action"].split("::")[-1]
        if action == "reserve":
            if not unguarded and avail <= 0:
                print(json.dumps({"error": "no available units"}), flush=True)
                continue
            avail -= 1
            # Bug: when reserving down to 1 available, lose a unit!
            if buggy and avail == 1:
                pass
            else:
                res += 1
        elif action == "release":
            if not unguarded and res <= 0:
                print(json.dumps({"error": "no reserved units"}), flush=True)
                continue
            avail += 1
            res -= 1
        print(json.dumps({"state": {"available": avail, "reserved": res}}), flush=True)
"#;

const JS_TRACE_WORKER_GOOD: &str = r#"
export function run(ctx) {
  let available = 4;
  let reserved = 0;
  ctx.init({ available, reserved });
  for (let i = 0; i < ctx.steps; i++) {
    if (available > 0 && (reserved === 0 || ctx.int(2) === 0)) {
      available -= 1;
      reserved += 1;
      ctx.step("reserve", { available, reserved });
    } else if (reserved > 0) {
      available += 1;
      reserved -= 1;
      ctx.step("release", { available, reserved });
    }
  }
}
"#;

#[test]
fn spock_test_list_fmt_and_trace_mode_python_end_to_end() {
    let dir = tempfile::tempdir().unwrap();
    fs::create_dir_all(dir.path().join("spec")).unwrap();
    fs::write(dir.path().join("worker_good.py"), PY_TRACE_WORKER_GOOD).unwrap();
    fs::write(dir.path().join("worker_buggy.py"), PY_TRACE_WORKER_BUGGY).unwrap();
    fs::write(dir.path().join("worker_partial.py"), PY_TRACE_WORKER_PARTIAL_COV).unwrap();

    let spec = format!(
        r#"{LEDGER_BASE}
test py_good {{
    model = ledger;
    runtime = python;
    entry = "worker_good.py";
    seeds = 15;
    steps = 12;
    faults = {{ drop: 10, reorder: 20 }};
    coverage = strict;
}}

test py_buggy_expected {{
    ..py_good;
    entry = "worker_buggy.py";
    seeds = 5;
    expect = diverges;
}}

test py_partial_cov_expected {{
    ..py_good;
    entry = "worker_partial.py";
    seeds = 5;
    expect = coverage;
}}
"#
    );
    fs::write(dir.path().join("spec/ledger.spock"), &spec).unwrap();

    // 1. Formatting a spec with `test` blocks succeeds cleanly.
    let fmt = run_spock(dir.path(), &["fmt", "spec/ledger.spock"]);
    assert_eq!(fmt.code, 0, "fmt failed:\n{}\n{}", fmt.stdout, fmt.stderr);

    // 2. `--list --json` discovers all 3 tests with inherited settings.
    let listed = run_spock(dir.path(), &["test", "--list", "--json"]);
    assert_eq!(listed.code, 0, "{}{}", listed.stdout, listed.stderr);
    let items: Vec<Value> = serde_json::from_str(&listed.stdout).expect("list json");
    assert_eq!(items.len(), 3);
    assert_eq!(items[0]["name"], "py_good");
    assert_eq!(items[0]["mode"], "dst");
    assert_eq!(items[0]["runtime"], "python");
    assert_eq!(items[0]["faults"]["drop"], 10);
    assert_eq!(items[1]["name"], "py_buggy_expected");
    assert_eq!(items[1]["expect"], "diverges");
    assert_eq!(items[2]["expect"], "coverage");

    // 3. Running all 3 tests passes (good passes strict coverage ignoring ghost `#ever_reserved`,
    //    buggy matches `expect = diverges`, partial matches `expect = coverage`).
    let run = run_spock(dir.path(), &["test", "--json"]);
    assert_eq!(run.code, 0, "spock test failed:\n{}\n{}", run.stdout, run.stderr);
    let results: Vec<Value> = serde_json::from_str(&run.stdout).expect("results json");
    assert_eq!(results.len(), 3);
    assert_eq!(results[0]["passed"], true);
    assert_eq!(results[0]["seeds_run"], 15);
    assert_eq!(results[0]["actions_covered"], 2);
    assert_eq!(results[0]["actions_total"], 2);
    assert_eq!(results[0]["fields_covered"], 2);
    assert_eq!(results[0]["fields_total"], 2);
    assert_eq!(results[1]["passed"], true);
    assert_eq!(results[1]["actual"], "diverges");
    assert_eq!(results[2]["passed"], true);
    assert_eq!(results[2]["actual"], "coverage");

    // 4. Single-seed replay `--seed 7` runs exactly 1 seed.
    let replay = run_spock(dir.path(), &["test", "--filter", "py_good", "--seed", "7", "--json"]);
    assert_eq!(replay.code, 0, "{}{}", replay.stdout, replay.stderr);
    let replay_res: Vec<Value> = serde_json::from_str(&replay.stdout).unwrap();
    assert_eq!(replay_res.len(), 1);
    assert_eq!(replay_res[0]["seeds_run"], 1);
}

#[test]
fn coverage_strategy_replays_a_failed_seed_without_prior_history() {
    let dir = tempfile::tempdir().unwrap();
    // Both actions are enabled. The driver always performs release, even for
    // reserve. A replay must pick the same action as the failed run.
    let model = LEDGER_BASE.replace("available: 4, reserved: 0", "available: 2, reserved: 2");
    let spec = format!(
        r#"{model}
test replay {{
    model = ledger;
    mode = drive;
    runtime = python;
    entry = "driver.py";
    strategy = coverage;
    seeds = 6;
    steps = 1;
    coverage = partial;
}}
"#
    );
    let driver = r#"
import json, sys
for line in sys.stdin:
    op = json.loads(line)["op"]
    if op == "quit":
        break
    if op == "reset":
        print('{"state":{"available":2,"reserved":2}}', flush=True)
    else:
        print('{"state":{"available":3,"reserved":1}}', flush=True)
"#;
    fs::write(dir.path().join("ledger.spock"), spec).unwrap();
    fs::write(dir.path().join("driver.py"), driver).unwrap();
    let run = run_spock(dir.path(), &["test", "ledger.spock", "--json"]);
    let reports: Vec<Value> = serde_json::from_str(&run.stdout).unwrap();
    assert_eq!(run.code, 1, "{}", run.stdout);
    assert_eq!(reports[0]["actual"], "diverges");
    assert!(reports[0]["seeds_run"].as_u64().unwrap() > 1);
    let seed = reports[0]["failed_seed"].as_u64().unwrap().to_string();
    let replay = run_spock(dir.path(), &["test", "ledger.spock", "--seed", &seed, "--json"]);
    let replay_reports: Vec<Value> = serde_json::from_str(&replay.stdout).unwrap();
    assert_eq!(replay.code, 1, "{}", replay.stdout);
    assert_eq!(replay_reports[0]["actual"], "diverges");
    assert_eq!(replay_reports[0]["failed_seed"], reports[0]["failed_seed"]);
}

#[test]
fn shrinking_does_not_turn_a_refused_or_unsupported_input_into_a_taken_step() {
    let dir = tempfile::tempdir().unwrap();
    let spec = r#"
struct State { x: Int }
impl State {
    action init() -> State { Self { x: 0 } }
    action a(self) -> State { Self { x: self.x + 1 } }
    action b(self) -> State { Self { x: self.x + 2 } }
    action next(self) -> State { any { self.a(), self.b() } }
}
model m { init = State::init; next = State::next; }
test shrinking {
    model = m;
    mode = drive;
    runtime = python;
    entry = "driver.py";
    seeds = 1;
    steps = 2;
    coverage = partial;
    shrink = true;
}
"#;
    let driver = r#"
import json, sys
for line in sys.stdin:
    req = json.loads(line)
    if req["op"] == "quit":
        break
    if req["op"] == "reset":
        x = 0
        resp = {"state": {"x": x}}
    elif req["action"].endswith("::b") and x == 0:
        resp = {"outcome": "NON_TAKEN", "state": {"x": x}}
    else:
        x += 1
        resp = {"state": {"x": x}}
    print(json.dumps(resp), flush=True)
"#;
    fs::write(dir.path().join("steps.spock"), spec).unwrap();
    // Seed 3 takes a then b, which adds one instead of two. Replaying b alone
    // leaves x unchanged because the driver declines it. Keep the real failure.
    for outcome in ["refused", "unsupported"] {
        fs::write(dir.path().join("driver.py"), driver.replace("NON_TAKEN", outcome)).unwrap();
        let run = run_spock(dir.path(), &["test", "steps.spock", "--seed", "3", "--json"]);
        let reports: Vec<Value> = serde_json::from_str(&run.stdout).expect("drive JSON");
        assert_eq!(run.code, 1, "{}", run.stdout);
        assert_eq!(reports[0]["actual"], "diverges", "{}", run.stdout);
        assert!(reports[0]["shrunk_steps"].is_null(), "{}", run.stdout);
        assert!(reports[0]["detail"].as_str().unwrap().contains("line 3"), "{}", run.stdout);
    }
}

#[test]
fn spock_test_drive_mode_passes_and_shrinks_buggy_implementation() {
    let dir = tempfile::tempdir().unwrap();
    fs::create_dir_all(dir.path().join("spec")).unwrap();
    fs::write(dir.path().join("driver.py"), PY_DRIVE_HARNESS).unwrap();

    let spec = format!(
        r#"{LEDGER_BASE}
test drive_good {{
    model = ledger;
    mode = drive;
    runtime = python;
    entry = "driver.py";
    strategy = coverage;
    seeds = 6;
    steps = 12;
    coverage = strict;
}}

test drive_buggy {{
    ..drive_good;
    strategy = random;
    args = ["--buggy"];
    seeds = 20;
    steps = 25;
    shrink = true;
}}
"#
    );
    fs::write(dir.path().join("spec/drive.spock"), &spec).unwrap();

    // 1. `drive_good` passes strict coverage across all 6 runs.
    let good = run_spock(dir.path(), &["test", "--filter", "drive_good", "--json"]);
    assert_eq!(good.code, 0, "{}{}", good.stdout, good.stderr);
    let good_res: Vec<Value> = serde_json::from_str(&good.stdout).unwrap();
    assert_eq!(good_res.len(), 1);
    assert_eq!(good_res[0]["mode"], "drive");
    assert_eq!(good_res[0]["passed"], true);
    assert_eq!(good_res[0]["actions_covered"], 2);
    assert_eq!(good_res[0]["fields_covered"], 2);

    // 2. `drive_buggy` fails (since `expect = ok` default), shrinks via ddmin to exact 3-step
    //    minimal reproducer (never bogus 1-step "not enabled"), reports real prefix coverage
    //    and original_steps, and emits replay cmd.
    let buggy = run_spock(dir.path(), &["test", "--filter", "drive_buggy", "--json"]);
    assert_eq!(buggy.code, 1, "expected failure exit 1:\n{}\n{}", buggy.stdout, buggy.stderr);
    let buggy_res: Vec<Value> = serde_json::from_str(&buggy.stdout).unwrap();
    assert_eq!(buggy_res.len(), 1);
    assert_eq!(buggy_res[0]["passed"], false);
    assert_eq!(buggy_res[0]["actual"], "diverges");
    assert!(
        buggy_res[0]["fields_total"].as_u64() == Some(2)
            && buggy_res[0]["fields_covered"].as_u64() == Some(2),
        "expected real prefix field coverage on failure, got: {}",
        buggy_res[0]
    );
    assert!(
        buggy_res[0]["shrunk_steps"].as_u64() == Some(3),
        "expected ddmin to shrink cleanly to exact 3 steps (reserve x3), got: {}",
        buggy_res[0]
    );
    assert!(
        buggy_res[0]["detail"].as_str().is_some_and(|d| !d.contains("isn't enabled")),
        "ddmin must not shrink into a bogus disabled-action error: {}",
        buggy_res[0]
    );
    assert!(
        buggy_res[0]["replay"]
            .as_str()
            .is_some_and(|s| s.contains("spock test") && s.contains("--seed")),
        "missing replay command: {}",
        buggy_res[0]
    );

    // 3. Default `strategy = coverage` must NOT get trapped in a 2-state reserve<->release cycle:
    //    it must reach depth 3 (available == 1) and catch the buggy unguarded driver too!
    let cov_spec = format!(
        r#"{LEDGER_BASE}
test drive_cov_buggy_unguarded {{
    model = ledger;
    mode = drive;
    runtime = python;
    entry = "driver.py";
    args = ["--buggy", "--unguarded"];
    strategy = coverage;
    seeds = 15;
    steps = 25;
    shrink = true;
}}
"#
    );
    fs::write(dir.path().join("spec/cov_buggy.spock"), &cov_spec).unwrap();
    let cov_buggy = run_spock(dir.path(), &["test", "spec/cov_buggy.spock", "--json"]);
    assert_eq!(
        cov_buggy.code, 1,
        "strategy=coverage must catch depth-3 bug instead of oscillating:\n{}\n{}",
        cov_buggy.stdout, cov_buggy.stderr
    );
    let cov_res: Vec<Value> = serde_json::from_str(&cov_buggy.stdout).unwrap();
    assert_eq!(cov_res[0]["actual"], "diverges");
    assert_eq!(
        cov_res[0]["shrunk_steps"].as_u64(),
        Some(3),
        "unguarded driver must still shrink to exact 3-step conservation bug (never 1-step disabled release): {}",
        cov_res[0]
    );
    assert!(
        cov_res[0]["detail"].as_str().is_some_and(|d| !d.contains("isn't enabled")),
        "ddmin sent a disabled action to unguarded driver: {}",
        cov_res[0]
    );
}

#[test]
fn spock_test_trace_mode_js_runtime() {
    let dir = tempfile::tempdir().unwrap();
    fs::create_dir_all(dir.path().join("spec")).unwrap();
    fs::write(dir.path().join("worker.mjs"), JS_TRACE_WORKER_GOOD).unwrap();

    let spec = format!(
        r#"{LEDGER_BASE}
test js_good {{
    model = ledger;
    runtime = js;
    entry = "worker.mjs";
    seeds = 10;
    steps = 10;
    coverage = strict;
}}
"#
    );
    fs::write(dir.path().join("spec/js.spock"), &spec).unwrap();

    let run = run_spock(dir.path(), &["test", "--runtime", "js", "--json"]);
    assert_eq!(run.code, 0, "js spock test failed:\n{}\n{}", run.stdout, run.stderr);
    let results: Vec<Value> = serde_json::from_str(&run.stdout).unwrap();
    assert_eq!(results.len(), 1);
    assert_eq!(results[0]["passed"], true);
    assert_eq!(results[0]["seeds_run"], 10);
    assert_eq!(results[0]["actions_covered"], 2);
}

const PY_F0022_DRIVER: &str = r#"
import json, sys

mode = sys.argv[1] if len(sys.argv) > 1 else "good"
avail = 4
res = 0

for raw in sys.stdin:
    raw = raw.strip()
    if not raw:
        continue
    msg = json.loads(raw)
    op = msg["op"]
    if op == "quit":
        break
    if op == "reset":
        avail = 4
        res = 0
        print(json.dumps({"state": {"available": avail, "reserved": res}}), flush=True)
    elif op == "step":
        action = msg["action"].split("::")[-1]
        if mode == "refuse_enabled" and action == "reserve" and avail == 4:
            print(json.dumps({"outcome": "refused", "state": {"available": avail, "reserved": res}}), flush=True)
            continue
        if action == "reserve":
            if avail <= 0:
                if mode == "accept_disabled":
                    avail -= 1
                    res += 1
                    print(json.dumps({"outcome": "took", "state": {"available": avail, "reserved": res}}), flush=True)
                elif mode == "mutate_on_refuse":
                    avail -= 1
                    print(json.dumps({"outcome": "refused", "state": {"available": avail, "reserved": res}}), flush=True)
                else:
                    print(json.dumps({"outcome": "refused", "state": {"available": avail, "reserved": res}}), flush=True)
                continue
            avail -= 1
            res += 1
            if mode == "good_saw":
                before = {"available": avail + 1, "reserved": res - 1}
                after = {"available": avail, "reserved": res}
                print(json.dumps({"state": after, "saw": [before, after]}), flush=True)
            elif mode == "bad_saw":
                # Final state is legal, but transient mid-call state drops a unit!
                print(json.dumps({
                    "outcome": "took",
                    "state": {"available": avail, "reserved": res},
                    "saw": [{"available": avail, "reserved": res - 1}],
                }), flush=True)
            else:
                print(json.dumps({"outcome": "took", "state": {"available": avail, "reserved": res}}), flush=True)
        elif action == "release":
            if res <= 0:
                if mode == "accept_disabled":
                    avail += 1
                    res -= 1
                    print(json.dumps({"outcome": "took", "state": {"available": avail, "reserved": res}}), flush=True)
                elif mode == "mutate_on_refuse":
                    avail += 1
                    print(json.dumps({"outcome": "refused", "state": {"available": avail, "reserved": res}}), flush=True)
                else:
                    print(json.dumps({"outcome": "refused", "state": {"available": avail, "reserved": res}}), flush=True)
                continue
            avail += 1
            res -= 1
            print(json.dumps({"outcome": "took", "state": {"available": avail, "reserved": res}}), flush=True)
"#;

#[test]
fn spock_test_f0022_refusal_probes_refused_enabled_and_midcall_saw() {
    let dir = tempfile::tempdir().unwrap();
    fs::create_dir_all(dir.path().join("spec")).unwrap();
    fs::write(dir.path().join("f0022_driver.py"), PY_F0022_DRIVER).unwrap();

    let spec = format!(
        r#"{LEDGER_BASE}
test f0022_good {{
    model = ledger;
    mode = drive;
    runtime = python;
    entry = "f0022_driver.py";
    args = ["good"];
    disabled_every = 2;
    seeds = 8;
    steps = 16;
    coverage = strict;
}}

test f0022_accepts_disabled {{
    ..f0022_good;
    args = ["accept_disabled"];
    expect = diverges;
}}

test f0022_mutates_on_refuse {{
    ..f0022_good;
    args = ["mutate_on_refuse"];
    expect = diverges;
}}

test f0022_refuses_enabled {{
    ..f0022_good;
    args = ["refuse_enabled"];
    expect = refused_enabled;
}}

test f0022_bad_midcall_saw {{
    ..f0022_good;
    args = ["bad_saw"];
    disabled_every = 0;
    expect = diverges;
}}

test f0022_good_midcall_saw {{
    ..f0022_good;
    args = ["good_saw"];
    disabled_every = 0;
}}
"#
    );
    fs::write(dir.path().join("spec/f0022.spock"), &spec).unwrap();

    let run = run_spock(dir.path(), &["test", "spec/f0022.spock", "--json"]);
    assert_eq!(run.code, 0, "F0022 suite failed:\n{}\n{}", run.stdout, run.stderr);
    let results: Vec<Value> = serde_json::from_str(&run.stdout).expect("f0022 json");
    assert_eq!(results.len(), 6);
    assert_eq!(results[0]["name"], "f0022_good");
    assert_eq!(results[0]["passed"], true);
    assert_eq!(results[1]["actual"], "diverges");
    assert_eq!(results[1]["passed"], true);
    assert_eq!(results[2]["actual"], "diverges");
    assert_eq!(results[2]["passed"], true);
    assert_eq!(results[3]["actual"], "refused_enabled");
    assert_eq!(results[3]["passed"], true);
    assert_eq!(results[4]["actual"], "diverges");
    assert_eq!(results[4]["passed"], true);
    assert_eq!(results[5]["actual"], "ok");
    assert_eq!(results[5]["actions_covered"], 2);
    assert_eq!(results[5]["passed"], true);
}

#[test]
fn disabled_probes_reject_malformed_states_and_mutations_even_with_partial_coverage() {
    let dir = tempfile::tempdir().unwrap();
    let driver = r#"
import json, sys
for line in sys.stdin:
    req = json.loads(line)
    if req["op"] == "quit":
        break
    if req["op"] == "reset":
        print('{"state":{"available":4,"reserved":0}}', flush=True)
    else:
        assert req["action"].endswith("release")
        print('{"outcome":"took","state":{"available":"broken","reserved":0}}', flush=True)
"#;
    fs::write(dir.path().join("driver.py"), driver).unwrap();
    let spec = format!(
        r#"{LEDGER_BASE}
test malformed {{
    model = ledger;
    mode = drive;
    runtime = python;
    entry = "driver.py";
    disabled_every = 1;
    coverage = partial;
    seeds = 1;
    steps = 1;
}}
"#
    );
    fs::write(dir.path().join("probe.spock"), spec).unwrap();
    let run = run_spock(dir.path(), &["test", "probe.spock", "--seed", "0", "--json"]);
    let reports: Vec<Value> = serde_json::from_str(&run.stdout).expect("probe JSON");
    assert_ne!(run.code, 0);
    assert_eq!(reports[0]["actual"], "error", "{}", run.stdout);
    assert_eq!(reports[0]["failed_seed"], 0);
    assert!(reports[0]["detail"].as_str().unwrap().contains("available"), "{}", run.stdout);

    // An unexpected driver error is not evidence that a disabled input was refused.
    let failed = driver.replace(
        r#"{"outcome":"took","state":{"available":"broken","reserved":0}}"#,
        r#"{"error":"database connection failed"}"#,
    );
    fs::write(dir.path().join("driver.py"), failed).unwrap();
    let run = run_spock(dir.path(), &["test", "probe.spock", "--seed", "0", "--json"]);
    let reports: Vec<Value> = serde_json::from_str(&run.stdout).expect("probe JSON");
    assert_ne!(run.code, 0);
    assert_eq!(reports[0]["actual"], "error", "{}", run.stdout);
    assert!(reports[0]["detail"].as_str().unwrap().contains("database connection failed"));

    // Refusing release but silently taking reserve is still a mutation, even
    // though the result is a perfectly legal successor of the current state.
    for (available, reserved, expected) in [(3, 1, "diverges"), (4, 0, "ok")] {
        let refused = driver.replace("took", "refused").replace(
            r#""available":"broken","reserved":0"#,
            &format!(r#""available":{available},"reserved":{reserved}"#),
        );
        fs::write(dir.path().join("driver.py"), refused).unwrap();
        let run = run_spock(dir.path(), &["test", "probe.spock", "--seed", "0", "--json"]);
        let reports: Vec<Value> = serde_json::from_str(&run.stdout).expect("probe JSON");
        assert_eq!(run.code == 0, expected == "ok", "{}", run.stdout);
        assert_eq!(reports[0]["actual"], expected, "{}", run.stdout);
        assert_eq!(reports[0]["actions_covered"], 0, "{}", run.stdout);
    }
}

#[test]
fn drive_coverage_excludes_rewound_observations() {
    let dir = tempfile::tempdir().unwrap();
    let spec = format!(
        r#"{LEDGER_BASE}
test observations {{
    model = ledger;
    mode = drive;
    runtime = python;
    entry = "driver.py";
    steps = 1;
    coverage = partial;
}}
"#
    );
    let driver = r#"
import json, sys
for line in sys.stdin:
    op = json.loads(line)["op"]
    if op == "quit":
        break
    if op == "reset":
        print('{"state":{}}', flush=True)
    else:
        print('{"saw":[{"reserved":0}],"state":{"available":3}}', flush=True)
"#;
    fs::write(dir.path().join("ledger.spock"), spec).unwrap();
    fs::write(dir.path().join("driver.py"), driver).unwrap();
    let run = run_spock(dir.path(), &["test", "ledger.spock", "--seed", "0", "--json"]);
    let reports: Vec<Value> = serde_json::from_str(&run.stdout).unwrap();
    assert_eq!(run.code, 0, "{}", run.stdout);
    assert_eq!(reports[0]["actions_covered"], 1);
    assert_eq!(reports[0]["fields_covered"], 1);
    assert_eq!(reports[0]["missing_fields"], serde_json::json!(["reserved"]));
}

#[test]
fn malformed_step_metadata_cannot_pass_with_a_valid_state() {
    let dir = tempfile::tempdir().unwrap();
    let spec = format!(
        r#"{LEDGER_BASE}
test malformed {{
    model = ledger;
    mode = drive;
    runtime = python;
    entry = "driver.py";
    steps = 1;
    coverage = partial;
}}
"#
    );
    fs::write(dir.path().join("steps.spock"), spec).unwrap();
    for (metadata, key) in [
        (r#""outcome":"failed""#, "outcome"),
        (r#""outcome":false"#, "outcome"),
        (r#""error":false"#, "error"),
        (r#""saw":{"available":9000}"#, "saw"),
    ] {
        let driver = r#"
import json, sys
for line in sys.stdin:
    op = json.loads(line)["op"]
    if op == "quit":
        break
    if op == "reset":
        print('{"state":{"available":4,"reserved":0}}', flush=True)
    else:
        print('{METADATA,"state":{"available":3,"reserved":1}}', flush=True)
"#
        .replace("METADATA", metadata);
        fs::write(dir.path().join("driver.py"), driver).unwrap();
        let run = run_spock(dir.path(), &["test", "steps.spock", "--seed", "0", "--json"]);
        let reports: Vec<Value> = serde_json::from_str(&run.stdout).expect("drive JSON");
        assert_ne!(run.code, 0);
        assert_eq!(reports[0]["actual"], "error", "{}", run.stdout);
        assert!(reports[0]["detail"].as_str().unwrap().contains(key), "{}", run.stdout);
    }
}

#[test]
fn spock_test_audit_regressions_eof_replay_seeds_snapshot_coverage_and_rng() {
    let dir = tempfile::tempdir().unwrap();
    fs::create_dir_all(dir.path().join("spec")).unwrap();
    fs::create_dir_all(dir.path().join("sim")).unwrap();

    // Spec with two similarly named tests (`case_a` and `case_a_extra`) to verify exact `--test`
    // selection in replay commands, plus invariant & divergence tests for prefix coverage.
    let spec = format!(
        r#"{LEDGER_BASE}
test case_a {{
    model = ledger;
    runtime = python;
    entry = "sim/worker.py";
    args = ["diverge_with_trailing_bad"];
    seeds = 3;
    steps = 5;
    coverage = partial;
}}

test case_a_extra {{
    ..case_a;
    args = ["ok"];
}}

test crash_after_output {{
    ..case_a;
    args = ["crash_after_valid_prefix"];
    seeds = 1;
}}

test clean_oneshot_eof {{
    ..case_a;
    args = ["clean_oneshot"];
    seeds = 1;
}}
"#
    );
    fs::write(dir.path().join("spec/audit.spock"), &spec).unwrap();

    // Spec with an action that legitimately transitions to an invariant-violating state,
    // verifying `Outcome::InvariantViolated` excludes the violating step from coverage.
    let inv_spec = r#"
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action inc(self) -> State { State { x: self.x + 1 } }
    action blowup(self) -> State { State { x: 10 } }
    action next(self) -> State { any { self.inc(), self.blowup() } }
    fn small(self) -> Bool { self.x < 5 }
}
model m {
    init = State::init;
    next = State::next;
    invariants = [State::small];
}
test inv_excludes_violating {
    model = m;
    runtime = python;
    entry = "sim/worker.py";
    args = ["violate_small"];
    seeds = 1;
    steps = 3;
    coverage = partial;
    expect = invariant(small);
}
"#;
    fs::write(dir.path().join("spec/inv_cov.spock"), inv_spec).unwrap();

    // Custom worker speaking the spock persistent worker JSON protocol on stdin/stdout.
    let worker_py = r#"import json, sys

mode = sys.argv[1] if len(sys.argv) > 1 else "ok"
for line in sys.stdin:
    line = line.strip()
    if not line:
        continue
    req = json.loads(line)
    seed = req["seed"]
    if mode == "ok":
        print(json.dumps({"state": {"available": 4, "reserved": 0}}))
        print(json.dumps({"action": "State::reserve", "state": {"available": 3, "reserved": 1}}))
        print(json.dumps({"action": "State::release", "state": {"available": 4, "reserved": 0}}))
        print(json.dumps({"__spock_done": True}), flush=True)
    elif mode == "clean_oneshot":
        print(json.dumps({"state": {"available": 4, "reserved": 0}}))
        print(json.dumps({"action": "State::reserve", "state": {"available": 3, "reserved": 1}}), flush=True)
        sys.exit(0)
    elif mode == "crash_after_valid_prefix":
        print(json.dumps({"state": {"available": 4, "reserved": 0}}))
        print(json.dumps({"action": "State::reserve", "state": {"available": 3, "reserved": 1}}), flush=True)
        sys.exit(7)
    elif mode == "diverge_with_trailing_bad":
        # Valid init + reserve, then diverges at step 2, followed by ANOTHER bad line at step 3.
        print(json.dumps({"state": {"available": 4, "reserved": 0}}))
        print(json.dumps({"action": "State::reserve", "state": {"available": 3, "reserved": 1}}))
        print(json.dumps({"action": "State::reserve", "state": {"available": 99, "reserved": 1}}))
        print(json.dumps({"action": "State::release", "state": {"available": 88, "reserved": 0}}))
        print(json.dumps({"__spock_done": True}), flush=True)
    elif mode == "violate_small":
        # Init + inc are valid; blowup matches the spec transition AND violates `small` (x < 5).
        # `State::blowup` MUST NOT count as covered.
        print(json.dumps({"state": {"x": 0}}))
        print(json.dumps({"action": "State::inc", "state": {"x": 1}}))
        print(json.dumps({"action": "State::blowup", "state": {"x": 10}}))
        print(json.dumps({"__spock_done": True}), flush=True)
"#;
    fs::write(dir.path().join("sim/worker.py"), worker_py).unwrap();

    // 1. Nonzero worker EOF with non-empty trace MUST fail (never treated as clean pass).
    let crash = run_spock(
        dir.path(),
        &[
            "test",
            "spec/audit.spock",
            "--test",
            "crash_after_output",
            "--runtime-cmd",
            "python=python3 -u",
            "--json",
        ],
    );
    assert_eq!(crash.code, 1, "nonzero EOF must fail: {}", crash.stdout);
    let crash_res: Vec<Value> = serde_json::from_str(&crash.stdout).unwrap();
    assert_eq!(crash_res.len(), 1);
    assert_eq!(crash_res[0]["passed"], false);
    assert_eq!(crash_res[0]["actual"], "error");
    assert!(
        crash_res[0]["detail"].as_str().unwrap_or("").contains("worker exited with"),
        "expected worker exit detail, got: {:?}",
        crash_res[0]["detail"]
    );

    // Clean exit-0 one-shot EOF still passes.
    let oneshot = run_spock(
        dir.path(),
        &[
            "test",
            "spec/audit.spock",
            "--test",
            "clean_oneshot_eof",
            "--runtime-cmd",
            "python=python3 -u",
            "--json",
        ],
    );
    assert_eq!(oneshot.code, 0, "clean exit-0 EOF must pass: {}", oneshot.stdout);

    // 2. Divergence with trailing bad line retains valid prefix coverage AND emits faithful replay.
    let root_dir = dir.path().join("sim");
    let root_str = root_dir.to_string_lossy().into_owned();
    let div = run_spock(
        dir.path(),
        &[
            "test",
            "spec/audit.spock",
            "--test",
            "case_a",
            "--steps",
            "9",
            "--runtime-cmd",
            "python=python3 -u",
            "--root",
            &root_str,
            "--json",
        ],
    );
    assert_eq!(div.code, 1);
    let div_res: Vec<Value> = serde_json::from_str(&div.stdout).unwrap();
    assert_eq!(div_res.len(), 1, "--test must select exact test, not case_a_extra");
    assert_eq!(div_res[0]["name"], "case_a");
    assert_eq!(div_res[0]["actual"], "diverges");
    // Prefix before divergence covered `State::reserve` and both fields (`available`, `reserved`),
    // NOT zeroed by the trailing bad `State::release` line!
    assert_eq!(div_res[0]["actions_covered"], 1, "div coverage: {}", div_res[0]);
    assert_eq!(div_res[0]["fields_covered"], 2, "div coverage: {}", div_res[0]);
    let replay = div_res[0]["replay"].as_str().expect("replay command");
    assert!(replay.contains("--test case_a"), "replay missing --test: {replay}");
    assert!(replay.contains("--local"), "replay missing --local: {replay}");
    assert!(replay.contains("--seed 0"), "replay missing --seed: {replay}");
    assert!(replay.contains("--steps 9"), "replay missing --steps: {replay}");
    assert!(
        replay.contains("--runtime-cmd 'python=python3 -u'"),
        "replay missing --runtime-cmd: {replay}"
    );
    assert!(replay.contains("--root "), "replay missing --root: {replay}");

    // 3. Invariant violation excludes the violating step from coverage.
    let inv = run_spock(
        dir.path(),
        &[
            "test",
            "spec/inv_cov.spock",
            "--test",
            "inv_excludes_violating",
            "--runtime-cmd",
            "python=python3 -u",
            "--json",
        ],
    );
    assert_eq!(inv.code, 0, "expected invariant(small) to pass: {}", inv.stdout);
    let inv_res: Vec<Value> = serde_json::from_str(&inv.stdout).unwrap();
    assert_eq!(inv_res[0]["actual"], "invariant(State::small)");
    // Only `State::inc` (pre-violation) was validly covered; violating `State::blowup` excluded!
    assert_eq!(inv_res[0]["actions_covered"], 1, "inv coverage: {}", inv_res[0]);
    assert_eq!(
        inv_res[0]["missing_actions"],
        serde_json::json!(["State::blowup"]),
        "violating action must not be counted as covered"
    );

    // 4. Seed validation: `--seeds 0` fails, `--seed-start u64::MAX --seeds 1` runs 1 seed,
    //    `--seed-start u64::MAX --seeds 2` fails on overflow.
    let zero_seeds = run_spock(
        dir.path(),
        &[
            "test",
            "spec/audit.spock",
            "--test",
            "case_a_extra",
            "--seeds",
            "0",
            "--runtime-cmd",
            "python=python3 -u",
            "--json",
        ],
    );
    assert_eq!(zero_seeds.code, 1, "--seeds 0 must fail");
    let z_res: Vec<Value> = serde_json::from_str(&zero_seeds.stdout).unwrap();
    assert_eq!(z_res[0]["actual"], "error");
    assert!(z_res[0]["detail"].as_str().unwrap_or("").contains("at least 1"));

    let max_u64 = u64::MAX.to_string();
    let max_one = run_spock(
        dir.path(),
        &[
            "test",
            "spec/audit.spock",
            "--test",
            "case_a_extra",
            "--seed-start",
            &max_u64,
            "--seeds",
            "1",
            "--runtime-cmd",
            "python=python3 -u",
            "--json",
        ],
    );
    assert_eq!(
        max_one.code, 0,
        "--seed-start u64::MAX --seeds 1 must run 1 seed: {}",
        max_one.stdout
    );
    let m1_res: Vec<Value> = serde_json::from_str(&max_one.stdout).unwrap();
    assert_eq!(m1_res[0]["seeds_run"], 1);

    let max_two = run_spock(
        dir.path(),
        &[
            "test",
            "spec/audit.spock",
            "--test",
            "case_a_extra",
            "--seed-start",
            &max_u64,
            "--seeds",
            "2",
            "--runtime-cmd",
            "python=python3 -u",
            "--json",
        ],
    );
    assert_eq!(max_two.code, 1, "--seed-start u64::MAX --seeds 2 must fail on overflow");
    let m2_res: Vec<Value> = serde_json::from_str(&max_two.stdout).unwrap();
    assert_eq!(m2_res[0]["actual"], "error");
    assert!(m2_res[0]["detail"].as_str().unwrap_or("").contains("overflow"));

    // 5. Local `--snapshot` rejected cleanly with exit code 2.
    let snap = run_spock(
        dir.path(),
        &["test", "spec/audit.spock", "--test", "case_a_extra", "--snapshot", "snap-123", "--json"],
    );
    assert_eq!(snap.code, 2, "local --snapshot must be rejected: {}", snap.stderr);
    assert!(snap.stderr.contains("--snapshot"), "stderr: {}", snap.stderr);

    // 6. Node/JS Mulberry32 seed 0 vs seed 1 produce distinct RNG streams.
    if Command::new("node").arg("--version").output().is_ok_and(|o| o.status.success()) {
        let js_spec = r#"
struct State { v: Int }
impl State {
    action init() -> State { State { v: 0 } }
    action pick(self, n: Int) -> State { State { v: n } }
    action next(self) -> State { any x in {0, 1, 2, 3, 4, 5, 6, 7} { self.pick(x) } }
}
model m { init = State::init; next = State::next; }
test js_seed_distinct {
    model = m;
    runtime = js;
    entry = "sim/rng_check.mjs";
    seeds = 2;
    steps = 1;
    coverage = partial;
}
"#;
        fs::write(dir.path().join("spec/js_rng.spock"), js_spec).unwrap();
        let js_sim = r#"let first_seed0 = null;
export function run(ctx) {
  const draw = ctx.rng();
  if (ctx.seed === 0) {
    first_seed0 = draw;
  } else if (ctx.seed === 1 && draw === first_seed0) {
    throw new Error(`seed 0 and seed 1 collided on draw ${draw}`);
  }
  const n = Math.floor(draw * 8);
  ctx.init({ v: 0 });
  ctx.step("State::pick", { v: n }, [n]);
}
"#;
        fs::write(dir.path().join("sim/rng_check.mjs"), js_sim).unwrap();
        let js_run = run_spock(dir.path(), &["test", "spec/js_rng.spock", "--json"]);
        assert_eq!(
            js_run.code, 0,
            "JS seed 0 and seed 1 must produce distinct Mulberry32 streams:\n{}\n{}",
            js_run.stdout, js_run.stderr
        );
    }
}

#[test]
fn drive_mode_retains_refusal_state_observation_and_rejects_contradiction_issue_72() {
    if !Command::new("python3").arg("--version").output().is_ok_and(|o| o.status.success()) {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let spec = r#"
struct S { phase: Int, gate: Bool }
impl S {
    action init() -> S { any { S { phase: 0, gate: true }, S { phase: 0, gate: false } } }
    action take(self, x: Int) -> S {
        require self.phase < 2 || self.gate;
        S { ..self, phase: if self.phase < 3 { self.phase + 1 } else { 3 } }
    }
    action next(self) -> S { any i in 0..=0 { self.take(i) } }
}
model m { init = S::init; next = S::next; deadlock = false; }

test gate_history {
    model = m;
    mode = drive;
    runtime = python;
    entry = "driver.py";
    seeds = 1;
    steps = 4;
    coverage = partial;
}
"#;
    let driver = r#"import json, sys
for line in sys.stdin:
    msg = json.loads(line)
    if msg["op"] == "quit":
        break
    if msg["op"] == "reset":
        i = 0
        reply = {"state": {"phase": 0}}
    else:
        i += 1
        if i <= 2:
            reply = {"outcome": "took", "state": {"phase": i}}
        else:
            reply = {"outcome": "refused", "state": {"phase": 2, "gate": i == 3}}
    print(json.dumps(reply), flush=True)
"#;
    fs::write(dir.path().join("repro.spock"), spec).unwrap();
    fs::write(dir.path().join("driver.py"), driver).unwrap();

    let run = run_spock(dir.path(), &["test", "repro.spock", "--seed", "22", "--json"]);
    assert_ne!(
        run.code, 0,
        "contradictory refusal observation must fail drive mode:\n{}\n{}",
        run.stdout, run.stderr
    );
    let parsed: Vec<serde_json::Value> = serde_json::from_str(&run.stdout).expect("valid json");
    assert_eq!(parsed[0]["passed"], false);
    assert_eq!(parsed[0]["actual"], "refused_enabled");

    // Also test direct contradiction when the next action is only partially enabled (diverges):
    let spec2 = r#"
struct S { phase: Int, gate: Bool }
impl S {
    action init() -> S { any { S { phase: 0, gate: true }, S { phase: 0, gate: false } } }
    action take(self, x: Int) -> S {
        require self.phase < 2;
        S { ..self, phase: self.phase + 1 }
    }
    action probe(self) -> S {
        require self.phase == 2 && self.gate;
        S { ..self, phase: 3 }
    }
    action nop(self) -> S {
        require self.phase == 2 && !self.gate;
        S { ..self, phase: 3 }
    }
    action next(self) -> S { any { self.take(0), self.probe(), self.nop() } }
}
model m { init = S::init; next = S::next; deadlock = false; }

test gate_contradiction {
    model = m;
    mode = drive;
    runtime = python;
    entry = "driver2.py";
    seeds = 1;
    steps = 4;
    coverage = partial;
}
"#;
    let driver2 = r#"import json, sys
for line in sys.stdin:
    msg = json.loads(line)
    if msg["op"] == "quit":
        break
    if msg["op"] == "reset":
        i = 0
        reply = {"state": {"phase": 0}}
    else:
        i += 1
        if i <= 2:
            reply = {"outcome": "took", "state": {"phase": i}}
        elif i == 3:
            # Reveal gate=false (contradicts probe, consistent with nop).
            reply = {"outcome": "refused", "state": {"phase": 2, "gate": False}}
        else:
            # Contradict the previously revealed gate=false!
            reply = {"outcome": "refused", "state": {"phase": 2, "gate": True}}
    print(json.dumps(reply), flush=True)
"#;
    fs::write(dir.path().join("repro2.spock"), spec2).unwrap();
    fs::write(dir.path().join("driver2.py"), driver2).unwrap();
    let run2 = run_spock(dir.path(), &["test", "repro2.spock", "--seed", "22", "--json"]);
    assert_ne!(
        run2.code, 0,
        "second contradictory refusal must fail drive mode:\n{}\n{}",
        run2.stdout, run2.stderr
    );
}

#[test]
fn r4_b_09_wasm_disable_host_flags_blocks_dash_entry_and_inserts_separator() {
    let dir = tempfile::tempdir().unwrap();
    let spec = r#"
struct S { x: Int }
impl S {
    action init() -> S { S { x: 0 } }
    action next(self) -> S { self }
}
model m { init = S::init; next = S::next; deadlock = false; }
test dash_entry {
    model = m;
    mode = dst;
    runtime = wasm;
    entry = "--precompile";
    args = ["a.wasm", "out.cwasm"];
    seeds = 1;
    steps = 1;
}
"#;
    fs::write(dir.path().join("dash.spock"), spec).unwrap();

    for val in ["1", "true"] {
        let out = Command::new(spock_bin())
            .current_dir(dir.path())
            .env("SPOCK_DST_DISABLE_HOST_FLAGS", val)
            .args(["test", "dash.spock", "--local", "--json"])
            .output()
            .unwrap();
        assert!(
            !out.status.success(),
            "dash entry with SPOCK_DST_DISABLE_HOST_FLAGS={val} must fail"
        );
        let arr: Vec<Value> = serde_json::from_slice(&out.stdout).expect("valid json result");
        assert_eq!(arr[0]["actual"], "error");
        let detail = arr[0]["detail"].as_str().unwrap_or("");
        assert!(
            detail.contains("SPOCK_DST_DISABLE_HOST_FLAGS") && detail.contains("--precompile"),
            "expected SPOCK_DST_DISABLE_HOST_FLAGS rejection, got: {detail}"
        );
    }

    // With a non-dash wasm entry and host flag `--vfs-dir=/etc` in `test.args`,
    // `SPOCK_DST_DISABLE_HOST_FLAGS=1` inserts `--` before `test.args` so `spock-dst-wasm`
    // does NOT reject or mount `--vfs-dir=/etc` as a host flag (instead fails only on missing wasm).
    let spec2 = r#"
struct S { x: Int }
impl S {
    action init() -> S { S { x: 0 } }
    action next(self) -> S { self }
}
model m { init = S::init; next = S::next; deadlock = false; }
test vfs_arg {
    model = m;
    mode = dst;
    runtime = wasm;
    entry = "missing.wasm";
    args = ["--vfs-dir=/etc", "--warm"];
    seeds = 1;
    steps = 1;
}
"#;
    fs::write(dir.path().join("vfs.spock"), spec2).unwrap();
    let out2 = Command::new(spock_bin())
        .current_dir(dir.path())
        .env("SPOCK_DST_DISABLE_HOST_FLAGS", "1")
        .args(["test", "vfs.spock", "--local", "--json"])
        .output()
        .unwrap();
    assert!(!out2.status.success());
    let arr2: Vec<Value> = serde_json::from_slice(&out2.stdout).expect("valid json result");
    let detail2 = arr2[0]["detail"].as_str().unwrap_or("");
    assert!(
        !detail2.contains("is disabled by SPOCK_DST_DISABLE_HOST_FLAGS"),
        "`--` must be inserted before test.args so host flags are treated as guest args: {detail2}"
    );
}

#[cfg(unix)]
#[test]
fn r4_c_03_entry_bin_never_searches_path() {
    use std::os::unix::fs::PermissionsExt as _;

    let dir = tempfile::tempdir().unwrap();
    let proj = dir.path().join("proj");
    let fake_path_dir = dir.path().join("fake_path");
    fs::create_dir_all(&proj).unwrap();
    fs::create_dir_all(&fake_path_dir).unwrap();

    // Put a decoy executable with the same bare name earlier in PATH that ALWAYS fails/diverges!
    let decoy = fake_path_dir.join("spock_r4_worker");
    fs::write(&decoy, "#!/bin/sh\necho 'RAN_PATH_DECOY' >&2\nexit 42\n").unwrap();
    fs::set_permissions(&decoy, fs::Permissions::from_mode(0o755)).unwrap();

    // Put the real local worker in `proj` with the exact same bare name.
    let local_worker = proj.join("spock_r4_worker");
    fs::write(
        &local_worker,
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
    fs::set_permissions(&local_worker, fs::Permissions::from_mode(0o755)).unwrap();

    fs::write(
        proj.join("a.spock"),
        r#"
struct S { x: Int }
impl S {
    action init() -> S { S { x: 0 } }
    action inc(self) -> S { require self.x < 2; S { x: self.x + 1 } }
    action next(self) -> S { self.inc() }
}
model m { init = S::init; next = S::next; deadlock = false; }
test t {
    model = m;
    mode = dst;
    runtime = exec;
    entry = "sim";
    seeds = 1;
    steps = 2;
    coverage = partial;
}
"#,
    )
    .unwrap();

    let orig_path = std::env::var("PATH").unwrap_or_default();
    let poisoned_path = format!("{}:{orig_path}", fake_path_dir.display());

    // 1. `--entry-bin sim=spock_r4_worker` must run `./spock_r4_worker`, NOT the decoy in PATH!
    let out = Command::new(spock_bin())
        .current_dir(&proj)
        .env("PATH", &poisoned_path)
        .args(["test", "a.spock", "--local", "--entry-bin", "sim=spock_r4_worker", "--json"])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "bare --entry-bin must resolve locally and not run PATH decoy; stdout={} stderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );

    // 2. `SPOCK_ENTRY_BIN_SIM=spock_r4_worker` must also resolve locally and not run PATH decoy!
    let out2 = Command::new(spock_bin())
        .current_dir(&proj)
        .env("PATH", &poisoned_path)
        .env("SPOCK_ENTRY_BIN_SIM", "spock_r4_worker")
        .args(["test", "a.spock", "--local", "--json"])
        .output()
        .unwrap();
    assert!(
        out2.status.success(),
        "bare SPOCK_ENTRY_BIN_* must resolve locally and not run PATH decoy; stdout={} stderr={}",
        String::from_utf8_lossy(&out2.stdout),
        String::from_utf8_lossy(&out2.stderr)
    );

    // 3. Bare name that exists ONLY in PATH (not locally) must NOT fall back to PATH!
    fs::remove_file(&local_worker).unwrap();
    let out3 = Command::new(spock_bin())
        .current_dir(&proj)
        .env("PATH", &poisoned_path)
        .args(["test", "a.spock", "--local", "--entry-bin", "sim=spock_r4_worker", "--json"])
        .output()
        .unwrap();
    assert!(!out3.status.success(), "missing local --entry-bin must not execute PATH decoy");
    let stderr3 = String::from_utf8_lossy(&out3.stderr);
    assert!(!stderr3.contains("RAN_PATH_DECOY"), "PATH decoy was executed! stderr={stderr3}");
}

#[test]
fn r4_c_06_json_mode_emits_structured_stderr_on_discovery_errors() {
    let dir = tempfile::tempdir().unwrap();

    // 1. Parse error with `--json` must emit structured JSON diagnostic on stderr.
    fs::write(dir.path().join("bad_syntax.spock"), "struct Broken { x: }\n").unwrap();
    let parse_out = run_spock(dir.path(), &["test", "bad_syntax.spock", "--json"]);
    assert_ne!(parse_out.code, 0);
    let parse_json: Value = serde_json::from_str(parse_out.stderr.trim()).unwrap_or_else(|e| {
        panic!("expected JSON diagnostic on stderr, got {:?} ({e})", parse_out.stderr)
    });
    assert_eq!(parse_json["kind"], "diagnostic");
    assert_eq!(parse_json["version"], 1);

    // 2. Test-resolution error with `--json` must emit structured JSON diagnostic on stderr.
    fs::write(
        dir.path().join("bad_test.spock"),
        r#"
struct S { x: Int }
impl S { action init() -> S { S { x: 0 } } action next(self) -> S { self } }
model m { init = S::init; next = S::next; }
test broken {
    model = m;
    mode = bogus_mode;
    runtime = python;
    entry = "a.py";
}
"#,
    )
    .unwrap();
    let res_out = run_spock(dir.path(), &["test", "bad_test.spock", "--json"]);
    assert_ne!(res_out.code, 0);
    let res_json: Value = serde_json::from_str(res_out.stderr.trim()).unwrap_or_else(|e| {
        panic!("expected JSON diagnostic on stderr, got {:?} ({e})", res_out.stderr)
    });
    assert_eq!(res_json["kind"], "diagnostic");

    // 3. Invalid `--mode` CLI flag with `--json` must emit structured JSON error on stderr.
    let mode_out = run_spock(dir.path(), &["test", "bad_syntax.spock", "--mode", "nope", "--json"]);
    assert_ne!(mode_out.code, 0);
    let mode_json: Value = serde_json::from_str(mode_out.stderr.trim()).unwrap_or_else(|e| {
        panic!("expected JSON error on stderr, got {:?} ({e})", mode_out.stderr)
    });
    assert_eq!(mode_json["kind"], "error");
}

#[cfg(unix)]
#[test]
fn r5_d_05_test_fail_fast_stops_after_first_failure() {
    use std::os::unix::fs::PermissionsExt as _;

    let dir = tempfile::tempdir().unwrap();
    let marker = dir.path().join("second_ran.marker");

    // Failing worker violates invariant `x <= 1` on first step.
    let fail_worker = dir.path().join("fail_worker.sh");
    fs::write(
        &fail_worker,
        r#"#!/bin/sh
while IFS= read -r line; do
  [ -z "$line" ] && continue
  printf '{"action":"init","state":{"x":0}}\n'
  printf '{"action":"inc","state":{"x":5}}\n'
  printf '{"__spock_done":true}\n'
done
"#,
    )
    .unwrap();
    fs::set_permissions(&fail_worker, fs::Permissions::from_mode(0o755)).unwrap();

    // Passing worker touches `second_ran.marker` when executed.
    let pass_worker = dir.path().join("pass_worker.sh");
    fs::write(
        &pass_worker,
        format!(
            r#"#!/bin/sh
touch "{}"
while IFS= read -r line; do
  [ -z "$line" ] && continue
  printf '{{"action":"init","state":{{"x":0}}}}\n'
  printf '{{"action":"inc","state":{{"x":1}}}}\n'
  printf '{{"__spock_done":true}}\n'
done
"#,
            marker.display()
        ),
    )
    .unwrap();
    fs::set_permissions(&pass_worker, fs::Permissions::from_mode(0o755)).unwrap();

    fs::write(
        dir.path().join("suite.spock"),
        r#"
struct S { x: Int }
impl S {
    action init() -> S { S { x: 0 } }
    action inc(self) -> S { require self.x < 1; S { x: self.x + 1 } }
    action next(self) -> S { self.inc() }
    fn small(self) -> Bool { self.x <= 1 }
}
model m { init = S::init; next = S::next; invariants = [S::small]; deadlock = false; }
test first_fails {
    model = m;
    mode = dst;
    runtime = exec;
    entry = "fail_worker.sh";
    seeds = 1;
    steps = 2;
    coverage = partial;
}
test second_passes {
    model = m;
    mode = dst;
    runtime = exec;
    entry = "pass_worker.sh";
    seeds = 1;
    steps = 2;
    coverage = partial;
}
"#,
    )
    .unwrap();

    // Without `--fail-fast`, both tests execute.
    let all = run_spock(dir.path(), &["test", "suite.spock", "--local", "--json"]);
    assert_eq!(all.code, 1);
    let all_json: Value = serde_json::from_str(&all.stdout).expect("valid JSON");
    assert_eq!(all_json.as_array().unwrap().len(), 2, "expected both tests to run: {all_json}");
    assert!(marker.exists(), "expected second test to run without --fail-fast");

    // With `--fail-fast`, execution stops immediately after `first_fails`.
    fs::remove_file(&marker).unwrap();
    let ff = run_spock(dir.path(), &["test", "suite.spock", "--local", "--fail-fast", "--json"]);
    assert_eq!(ff.code, 1);
    let ff_json: Value = serde_json::from_str(&ff.stdout).expect("valid JSON");
    let arr = ff_json.as_array().unwrap();
    assert_eq!(arr.len(), 1, "expected --fail-fast to stop after first failure: {ff_json}");
    assert_eq!(arr[0]["name"], "first_fails");
    assert_eq!(arr[0]["passed"], false);
    assert!(!marker.exists(), "second test must NOT execute when --fail-fast trips");
}
