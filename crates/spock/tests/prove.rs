use std::process::Command;

use serde_json::Value;

fn spock() -> Command {
    Command::new(env!("CARGO_BIN_EXE_spock"))
}

fn write_spec(dir: &tempfile::TempDir, name: &str, body: &str) -> String {
    let path = dir.path().join(name);
    std::fs::write(&path, body).unwrap();
    path.to_str().unwrap().to_owned()
}

#[test]
fn prove_succeeds_and_emits_json() {
    let dir = tempfile::tempdir().unwrap();
    let spec = write_spec(
        &dir,
        "counter.spock",
        r#"
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action inc(self) -> State { Self { ..self, x: self.x + 1 } }
    fn nonneg(self) -> Bool { self.x >= 0 }
}
model m {
    init = State::init;
    next = State::inc;
    invariants = [State::nonneg];
}
"#,
    );

    let out = spock().args(["prove", "--ignore-expect", &spec]).output().unwrap();
    assert_eq!(out.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let stdout = String::from_utf8(out.stdout).unwrap();
    assert!(stdout.contains("m: proved "), "stdout: {stdout}");
    assert!(stdout.contains('🖖'), "stdout: {stdout}");

    let out = spock().args(["prove", "--ignore-expect", &spec, "--json"]).output().unwrap();
    assert_eq!(out.status.code(), Some(0));
    let v: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(v["outcome"]["kind"], "proved");
    assert_eq!(v["failed"], 0);
    assert!(v["proved"].as_u64().unwrap() > 0);
}

#[test]
fn prove_reports_cti_and_quote_on_failure() {
    let dir = tempfile::tempdir().unwrap();
    let spec = write_spec(
        &dir,
        "bad.spock",
        r#"
struct State { x: Int, y: Int }
impl State {
    action init() -> State { State { x: 0, y: 0 } }
    action step(self) -> State { Self { ..self, x: self.y } }
    fn x_nonneg(self) -> Bool { self.x >= 0 }
}
model m {
    init = State::init;
    next = State::step;
    invariants = [State::x_nonneg];
}
"#,
    );

    let out = spock().args(["prove", "--ignore-expect", &spec]).output().unwrap();
    assert_eq!(out.status.code(), Some(12));
    let stdout = String::from_utf8(out.stdout).unwrap();
    assert!(stdout.contains("doesn't preserve State::x_nonneg"), "stdout: {stdout}");
    assert!(stdout.contains("counterexample to induction:"), "stdout: {stdout}");
    assert!(stdout.contains("  pre-state:\n"), "stdout: {stdout}");
    assert!(stdout.contains("  step: State::step\n"), "stdout: {stdout}");
    assert!(!stdout.contains("1  State::init"), "CTI pre-state is not initial:\n{stdout}");
    assert!(stdout.contains("— Spock"), "stdout: {stdout}");

    let out = spock().args(["prove", "--ignore-expect", &spec, "--json"]).output().unwrap();
    assert_eq!(out.status.code(), Some(12));
    let v: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(v["outcome"]["kind"], "failed");
    assert!(!v["failures"].as_array().unwrap().is_empty());
    assert!(v["failures"][0]["pre"].is_object());
    assert!(v["failures"][0]["post"].is_object());
}

#[test]
fn check_symbolic_finds_bug_and_passes_safe_model() {
    let dir = tempfile::tempdir().unwrap();
    let bad = write_spec(
        &dir,
        "bad_sym.spock",
        r#"
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action inc(self) -> State { Self { ..self, x: self.x + 1 } }
    fn below_three(self) -> Bool { self.x < 3 }
}
model m {
    init = State::init;
    next = State::inc;
    invariants = [State::below_three];
}
"#,
    );

    let out = spock()
        .args(["check", "--ignore-expect", &bad, "--symbolic", "--depth", "5"])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(12));
    let stdout = String::from_utf8(out.stdout).unwrap();
    assert!(stdout.contains("invariant State::below_three is violated"), "stdout: {stdout}");
    assert!(stdout.contains("4 states"), "stdout: {stdout}");
    assert!(stdout.contains("— Spock"), "stdout: {stdout}");

    let out = spock()
        .args(["check", "--ignore-expect", &bad, "--symbolic", "--depth", "5", "--json"])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(12));
    let v: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(v["mode"], "symbolic");
    assert_eq!(v["outcome"]["kind"], "invariant");
    assert_eq!(v["trace"].as_array().unwrap().len(), 4);

    // Within depth 2, x reaches at most 2 < 3 so symbolic check passes.
    let out = spock()
        .args(["check", "--ignore-expect", &bad, "--symbolic", "--depth", "2"])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(0));
    let stdout = String::from_utf8(out.stdout).unwrap();
    assert!(stdout.contains("ok, symbolic up to depth 2"), "stdout: {stdout}");
    assert!(stdout.contains('🖖'), "stdout: {stdout}");
}

#[test]
fn prove_handles_unbound_abstract_types_and_consts() {
    let dir = tempfile::tempdir().unwrap();
    let spec = write_spec(
        &dir,
        "tcommit_unbounded.spock",
        r#"
type RM;

const N: Int;

type RmState =
    | Working
    | Prepared
    | Committed
    | Aborted

struct State {
    rm: Map<RM, RmState>,
    count: Int,
}

fn n_pos() -> Bool {
    N >= 1
}

impl State {
    action init() -> State {
        State { rm: {r -> Working for r: RM}, count: 0 }
    }

    action prepare(self, r: RM) -> State {
        require self.rm[r] == Working;
        Self {
            ..self,
            rm: self.rm.update(r, Prepared),
            count: self.count + 1,
        }
    }

    action commit(self, r: RM) -> State {
        require self.rm[r] == Prepared;
        require all other: RM {
            self.rm[other] == Prepared || self.rm[other] == Committed
        };
        Self {
            ..self,
            rm: self.rm.update(r, Committed),
        }
    }

    action abort(self, r: RM) -> State {
        require self.rm[r] == Working || self.rm[r] == Prepared;
        require all other: RM {
            self.rm[other] != Committed
        };
        Self {
            ..self,
            rm: self.rm.update(r, Aborted),
        }
    }

    action next(self) -> State {
        any r: RM { self.prepare(r), self.commit(r), self.abort(r), }
    }

    fn consistent(self) -> Bool {
        all r1: RM,
        r2: RM {
            !(self.rm[r1] == Aborted && self.rm[r2] == Committed)
        }
    }

    fn ind_inv(self) -> Bool {
        self.consistent()
        && self.count >= 0
        && (
            all r: RM {
                self.rm[r] == Committed
                ==> all o: RM {
                    self.rm[o] != Working
                }
            }
        )
    }
}

model unbounded {
    init = State::init;
    next = State::next;
    assumptions = [n_pos];
    invariants = [State::consistent];
    inductive = [State::ind_inv];
}
"#,
    );

    let out =
        spock().args(["prove", "--ignore-expect", &spec, "--model", "unbounded"]).output().unwrap();
    assert_eq!(
        out.status.code(),
        Some(0),
        "stdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8(out.stdout).unwrap();
    assert!(stdout.contains("unbounded: proved "), "stdout: {stdout}");
    assert!(stdout.contains('🖖'), "stdout: {stdout}");

    // The shared suite automatically proves an abstract model with applicable obligations.
    let chk =
        spock().args(["check", "--ignore-expect", &spec, "--model", "unbounded"]).output().unwrap();
    assert_eq!(chk.status.code(), Some(0), "{}", String::from_utf8_lossy(&chk.stderr));
    assert!(String::from_utf8_lossy(&chk.stdout).contains("unbounded: proved "));
}

#[test]
fn prove_and_symbolic_report_unchecked_deadlock_and_liveness() {
    let dir = tempfile::tempdir().unwrap();
    let spec = write_spec(
        &dir,
        "live.spock",
        r#"
struct State {
    x: Int,
}

impl State {
    action init() -> State {
        State { x: 0 }
    }

    action next(self) -> State {
        Self {
            ..self,
            x: self.x + 1,
        }
    }

    fn nonneg(self) -> Bool {
        self.x >= 0
    }

    fn reaches_five() -> Temporal {
        eventually(fn(s: State) { s.x == 5 })
    }
}

model m {
    init = State::init;
    next = State::next;
    invariants = [State::nonneg];
    properties = [State::reaches_five];
}
"#,
    );

    let out = spock().args(["prove", "--ignore-expect", &spec]).output().unwrap();
    assert_eq!(out.status.code(), Some(0));
    let stdout = String::from_utf8(out.stdout).unwrap();
    assert!(
        stdout.contains("warning: not checked by `spock prove`: deadlock, State::reaches_five"),
        "stdout: {stdout}"
    );

    let out = spock().args(["prove", "--ignore-expect", &spec, "--json"]).output().unwrap();
    assert_eq!(out.status.code(), Some(0));
    let v: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(v["unchecked"], serde_json::json!(["deadlock", "State::reaches_five"]));

    let out = spock()
        .args(["check", "--ignore-expect", &spec, "--symbolic", "--depth", "2", "--json"])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(0));
    let v: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(v["unchecked"], serde_json::json!(["deadlock", "State::reaches_five"]));
}

#[test]
fn prove_conjunct_failure_shows_source_span_and_liveness_only_says_nothing_to_prove() {
    let dir = tempfile::tempdir().unwrap();
    let split = write_spec(
        &dir,
        "split.spock",
        r#"
struct State { x: Int, y: Int }
impl State {
    action init() -> State { State { x: 0, y: 0 } }
    action step(self) -> State { Self { ..self, x: self.y } }
    fn both(self) -> Bool { self.x >= 0 && self.y <= 10 }
}
model m {
    init = State::init;
    next = State::step;
    invariants = [State::both];
    deadlock = false;
}
"#,
    );
    let out = spock().args(["prove", "--ignore-expect", &split]).output().unwrap();
    assert_eq!(out.status.code(), Some(12));
    let stdout = String::from_utf8(out.stdout).unwrap();
    assert!(stdout.contains("--> "), "expected source span for split conjunct:\n{stdout}");
    assert!(stdout.contains("fn both"), "expected span on `fn both`:\n{stdout}");

    let liveness_only = write_spec(
        &dir,
        "live_only.spock",
        r#"
struct State {
    x: Int,
}

impl State {
    action init() -> State {
        State { x: 0 }
    }

    action step(self) -> State {
        Self {
            ..self,
            x: self.x + 1,
        }
    }

    fn reaches_five() -> Temporal {
        eventually(fn(s: State) { s.x == 5 })
    }
}

model m {
    init = State::init;
    next = State::step;
    properties = [State::reaches_five];
    deadlock = false;
}
"#,
    );
    let out = spock().args(["prove", "--ignore-expect", &liveness_only]).output().unwrap();
    assert_eq!(out.status.code(), Some(0));
    let stdout = String::from_utf8(out.stdout).unwrap();
    assert!(stdout.contains("nothing to prove (0 obligations"), "stdout:\n{stdout}");
    assert!(!stdout.contains("proved 0/0"), "stdout:\n{stdout}");
    assert!(
        stdout.contains("warning: not checked by `spock prove`: State::reaches_five"),
        "stdout:\n{stdout}"
    );
}

#[test]
fn prove_exits_10_on_contradictory_assumptions() {
    let dir = tempfile::tempdir().unwrap();
    let vacuous = write_spec(
        &dir,
        "vacuous.spock",
        r#"
const N: Int;
fn bad_a() -> Bool { N > 5 }
fn bad_b() -> Bool { N < 0 }
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State { self }
    fn ok(self) -> Bool { self.x >= 0 }
}
model m {
    init = State::init;
    next = State::next;
    assumptions = [bad_a, bad_b];
    invariants = [State::ok];
    deadlock = false;
}
"#,
    );
    let out = spock().args(["prove", "--ignore-expect", &vacuous]).output().unwrap();
    assert_eq!(
        out.status.code(),
        Some(10),
        "stdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn prove_triages_reachable_and_unreachable_ctis() {
    let dir = tempfile::tempdir().unwrap();

    // Unreachable CTI: y is always 0, so x_nonneg holds on all reachable states, but isn't
    // inductive without `y >= 0`.
    let weak = write_spec(
        &dir,
        "weak.spock",
        r#"
struct State { x: Int, y: Int }
impl State {
    action init() -> State { State { x: 0, y: 0 } }
    action step(self) -> State { Self { ..self, x: self.y } }
    fn x_nonneg(self) -> Bool { self.x >= 0 }
}
model m {
    init = State::init;
    next = State::step;
    invariants = [State::x_nonneg];
    deadlock = false;
}
"#,
    );
    let out = spock().args(["prove", "--ignore-expect", &weak]).output().unwrap();
    assert_eq!(out.status.code(), Some(12));
    let stdout = String::from_utf8(out.stdout).unwrap();
    assert!(
        stdout.contains("triage: pre-state is unreachable within 6 steps (strengthen `inductive`)"),
        "stdout:\n{stdout}"
    );
    let out_json = spock().args(["prove", "--ignore-expect", &weak, "--json"]).output().unwrap();
    assert_eq!(out_json.status.code(), Some(12));
    let v: Value = serde_json::from_slice(&out_json.stdout).unwrap();
    assert_eq!(v["failures"][0]["reachability"]["kind"], "unreachable");
    assert_eq!(v["failures"][0]["reachability"]["depth"], 6);

    // `--triage-depth 0` skips triage cleanly.
    let out_no_triage = spock()
        .args(["prove", "--ignore-expect", &weak, "--triage-depth", "0", "--json"])
        .output()
        .unwrap();
    assert_eq!(out_no_triage.status.code(), Some(12));
    let v_off: Value = serde_json::from_slice(&out_no_triage.stdout).unwrap();
    assert!(v_off["failures"][0].get("reachability").is_none());

    // Reachable CTI: real protocol bug reached in 1 step (`x = 0 -> 1`, then `step` yields `2`).
    let bug = write_spec(
        &dir,
        "bug.spock",
        r#"
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action step(self) -> State { Self { ..self, x: self.x + 1 } }
    fn small(self) -> Bool { self.x < 2 }
}
model m {
    init = State::init;
    next = State::step;
    invariants = [State::small];
    deadlock = false;
}
"#,
    );
    let out = spock().args(["prove", "--ignore-expect", &bug]).output().unwrap();
    assert_eq!(out.status.code(), Some(12));
    let stdout = String::from_utf8(out.stdout).unwrap();
    assert!(
        stdout.contains("triage: pre-state is reachable in 1 step (real bug):"),
        "stdout:\n{stdout}"
    );
    let out_json = spock().args(["prove", "--ignore-expect", &bug, "--json"]).output().unwrap();
    assert_eq!(out_json.status.code(), Some(12));
    let v: Value = serde_json::from_slice(&out_json.stdout).unwrap();
    assert_eq!(v["failures"][0]["reachability"]["kind"], "reachable");
    assert_eq!(v["failures"][0]["reachability"]["steps"], 1);
    assert_eq!(v["failures"][0]["reachability"]["witness"].as_array().unwrap().len(), 2);
}

#[test]
fn report_extended_safety_only_when_the_engine_checked_it() {
    let dir = tempfile::tempdir().unwrap();
    let spec = write_spec(
        &dir,
        "coverage.spock",
        r#"
struct State { x: Int }
impl State {
    action init() -> State { Self { x: 0 } }
    action next(self) -> State { self }
}
fn contract() -> Temporal {
    guarantees(fn(s: State) { true }, always(fn(s: State) { s.x == 0 }))
}
fn universal() -> Temporal {
    forall_var h: Bool { always(fn(s: State) { s.x == 0 || h }) }
}
fn hidden() -> Temporal {
    exists_var h: Bool { always(fn(s: State) { s.x == 0 && h }) }
}
fn invalid() -> Temporal {
    forall_var h: Bool { eventually(fn(s: State) { h }) }
}
fn partial() -> Temporal {
    forall_var h: Bool { always(fn(s: State) { s.x == 0 || h }) } &&
    eventually(fn(s: State) { s.x == 0 })
}
model both {
    init = State::init; next = State::next;
    properties = [contract, universal];
    deadlock = false;
}
model bounded { ..both; properties = [hidden]; }
model rejected { ..both; properties = [invalid]; }
model split { ..both; properties = [partial]; }
fn violated() -> Temporal {
    forall_var h: Bool { always(fn(s: State) { h }) }
}
model early { ..both; properties = [violated, hidden]; }
"#,
    );
    for (cmd, args) in [("prove", &[][..]), ("check", &["--symbolic", "--depth", "1"][..])] {
        let run = |model: &str| -> Value {
            let out = spock()
                .arg(cmd)
                .args(args)
                .args(["--json", "--no-cache", "--model", model, &spec])
                .output()
                .unwrap();
            serde_json::from_slice(&out.stdout).unwrap()
        };
        let both = run("both");
        assert_eq!(both["unchecked"], serde_json::json!([]), "{both}");
        assert_eq!(both["passed"], true, "{both}");
        let bounded = run("bounded");
        if cmd == "check" {
            assert_eq!(bounded["unchecked"], serde_json::json!([]), "{bounded}");
            assert_eq!(bounded["passed"], true, "{bounded}");
            let early = run("early");
            assert_eq!(early["outcome"]["kind"], "step_property", "{early}");
            assert_eq!(early["unchecked"], serde_json::json!(["hidden"]));
        } else {
            assert_eq!(bounded["outcome"]["kind"], "error", "{bounded}");
            assert_eq!(bounded["unchecked"], serde_json::json!(["hidden"]));
        }
        // An unsupported body is rejected. A skipped liveness conjunct
        // leaves the entire property unchecked despite its safety part.
        let rejected = run("rejected");
        assert_eq!(rejected["outcome"]["kind"], "error", "{rejected}");
        assert_eq!(rejected["unchecked"], serde_json::json!(["invalid"]));
        let partial = run("split");
        assert_eq!(partial["unchecked"], serde_json::json!(["partial"]));
        assert_eq!(partial["passed"], false, "{partial}");
    }
}
