//! `spock check` as a suite: discovers `.spock` models in files and directories, runs them in
//! parallel, and grades each against its `expect` setting (default `ok`). Bare `spock` is
//! `spock check` with the same arguments, and the removed `spock test` is a usage error.

use std::{fs, path::Path, process::Command};

struct Run {
    code: i32,
    stdout: String,
    stderr: String,
}

fn spock(dir: &Path, args: &[&str]) -> Run {
    let output = Command::new(env!("CARGO_BIN_EXE_spock"))
        .current_dir(dir)
        .env("SPOCK_CACHE_DIR", dir.join("cache"))
        .env("NO_COLOR", "1")
        .args(args)
        .output()
        .expect("spock runs");
    Run {
        code: output.status.code().unwrap_or(-1),
        stdout: String::from_utf8_lossy(&output.stdout).into_owned(),
        stderr: String::from_utf8_lossy(&output.stderr).into_owned(),
    }
}

fn rows(stdout: &str) -> Vec<serde_json::Value> {
    stdout.lines().map(|line| serde_json::from_str(line).expect("a JSON line")).collect()
}

/// Ignore only the elapsed times: JSON's top-level `seconds`, or a human report's `N s`.
/// Model evidence (including decimal numbers) and assessment fields must stay identical.
fn without_timings(text: &str) -> String {
    text.lines()
        .map(|line| {
            if let Ok(mut row) = serde_json::from_str::<serde_json::Value>(line)
                && let Some(row) = row.as_object_mut()
            {
                row.remove("seconds");
                return serde_json::to_string(row).unwrap();
            }
            let mut rest = line;
            let mut out = String::new();
            while let Some(end) = rest.find(" s") {
                let start = rest[..end]
                    .rfind(|c: char| !c.is_ascii_digit() && c != '.')
                    .map_or(0, |i| i + 1);
                out.push_str(&rest[..start]);
                if start < end {
                    out.push('#');
                }
                out.push_str(" s");
                rest = &rest[end + 2..];
            }
            out.push_str(rest);
            out
        })
        .collect::<Vec<_>>()
        .join("\n")
}

const SUITE_SPEC: &str = "const FIX: Bool;
const ALLOW_DEADLOCK: Bool;

struct State { x: Int }

impl State {
    action init() -> State { State { x: 0 } }

    action next(self) -> State {
        require self.x < 3;
        Self { ..self, x: self.x + if FIX { 1 } else { 2 } }
    }

    fn bounded(self) -> Bool { self.x <= 3 }

    fn reaches_three() -> Temporal {
        eventually(fn(s: State) { s.x == 3 })
    }
}

model fixed {
    const FIX = true;
    const ALLOW_DEADLOCK = false;
    init = State::init;
    next = State::next;
    invariants = [State::bounded];
    properties = [State::reaches_three];
    fairness = [weakly_fair(State::next)];
    deadlock = false;
}

model bug_invariant {
    ..fixed;
    const FIX = false;
    properties = [];
    expect = invariant(State::bounded);
}

model bug_property {
    ..fixed;
    fairness = [];
    expect = property(State::reaches_three);
}

model bug_deadlock {
    ..fixed;
    properties = [];
    deadlock = true;
    expect = deadlock;
}
";

/// An abstract model whose liveness property `spock prove` leaves unchecked.
const UNCHECKED_SPEC: &str = "type Node;
struct State { s: Set<Node>, done: Bool }
impl State {
    action init() -> State { State { s: {}, done: false } }
    action stay(self) -> State { self }
    fn ok(self) -> Bool { true }
    fn done(self) -> Bool { self.done }
}
model every {
    init = State::init;
    next = State::stay;
    deadlock = false;
    invariants = [State::ok];
    properties = [eventually(State::done)];
    expect = ok;
}";

#[test]
fn check_passes_when_every_model_matches_its_expect() {
    let dir = tempfile::tempdir().unwrap();
    let specs = dir.path().join("specs");
    fs::create_dir(&specs).unwrap();
    fs::write(specs.join("counter.spock"), SUITE_SPEC).unwrap();
    // A library file with no models is skipped when walking a directory.
    fs::write(specs.join("helper.spock"), "fn add(a: Int, b: Int) -> Int { a + b }\n").unwrap();

    let run = spock(dir.path(), &["check", "specs"]);
    assert_eq!(run.code, 0, "stdout:\n{}\nstderr:\n{}", run.stdout, run.stderr);
    assert!(run.stdout.contains("ok    specs/counter.spock fixed"), "{}", run.stdout);
    assert!(
        run.stdout.contains("ok    specs/counter.spock bug_invariant (invariant(State::bounded)"),
        "{}",
        run.stdout
    );
    assert!(
        run.stdout
            .contains("ok    specs/counter.spock bug_property (property(State::reaches_three)"),
        "{}",
        run.stdout
    );
    assert!(
        run.stdout.contains("ok    specs/counter.spock bug_deadlock (deadlock"),
        "{}",
        run.stdout
    );
    assert!(run.stdout.contains("4 models: 4 passed, 0 failed"), "{}", run.stdout);

    // A second run hits the cache and still passes, and --json reports one graded row a model.
    let cached = spock(dir.path(), &["check", "specs"]);
    assert_eq!(cached.code, 0, "{}", cached.stderr);
    assert_eq!(cached.stdout.matches(", cached)").count(), 4, "{}", cached.stdout);
    let json = spock(dir.path(), &["check", "specs", "--json"]);
    assert_eq!(json.code, 0, "{}", json.stderr);
    let rows = rows(&json.stdout);
    assert_eq!(rows.len(), 4);
    assert!(rows.iter().all(|r| r["passed"] == true && r["expectation_matched"] == true));
    assert_eq!(rows[1]["expected"], "invariant(State::bounded)");

    // --filter restricts which models run.
    let filtered = spock(dir.path(), &["check", "specs", "--filter", "bug_invariant"]);
    assert_eq!(filtered.code, 0, "{}", filtered.stderr);
    assert!(filtered.stdout.contains("1 model: 1 passed, 0 failed"), "{}", filtered.stdout);
}

#[test]
fn check_fails_when_a_model_misses_its_expect() {
    let dir = tempfile::tempdir().unwrap();
    let bad = SUITE_SPEC.replace("expect = invariant(State::bounded);", "expect = ok;");
    fs::write(dir.path().join("counter.spock"), bad).unwrap();

    let run = spock(dir.path(), &["check", "counter.spock"]);
    assert_eq!(run.code, 1, "stdout:\n{}\nstderr:\n{}", run.stdout, run.stderr);
    assert!(
        run.stdout.contains(
            "FAIL  counter.spock bug_invariant: expected ok, got invariant(State::bounded)"
        ),
        "{}",
        run.stdout
    );
    assert!(run.stdout.contains("4 models: 3 passed, 1 failed"), "{}", run.stdout);
}

#[test]
fn bare_spock_scans_spec_and_skips_ignored_dirs() {
    let dir = tempfile::tempdir().unwrap();
    fs::create_dir_all(dir.path().join("spec")).unwrap();
    fs::write(dir.path().join("spec/counter.spock"), SUITE_SPEC).unwrap();
    // Ignored directories with broken specs must be skipped.
    for ignored in [".git", "node_modules", "target", "dist"] {
        let p = dir.path().join("spec").join(ignored);
        fs::create_dir_all(&p).unwrap();
        fs::write(p.join("broken.spock"), "this is not valid spock {{{").unwrap();
    }

    // Bare `spock` (no args) scans `./spec` and runs all models.
    let run = spock(dir.path(), &[]);
    assert_eq!(run.code, 0, "stdout:\n{}\nstderr:\n{}", run.stdout, run.stderr);
    assert!(run.stdout.contains("4 models: 4 passed"), "{}", run.stdout);

    // `spock spec/` passes paths straight to check.
    let run = spock(dir.path(), &["spec"]);
    assert_eq!(run.code, 0, "stdout:\n{}\nstderr:\n{}", run.stdout, run.stderr);
    assert!(run.stdout.contains("4 models: 4 passed"), "{}", run.stdout);

    // `spock --filter fixed --json` passes flags straight to check: one JSON line a model.
    let run = spock(dir.path(), &["--filter", "fixed", "--json"]);
    assert_eq!(run.code, 0, "stdout:\n{}\nstderr:\n{}", run.stdout, run.stderr);
    let rows = rows(&run.stdout);
    assert_eq!(rows.len(), 1);
    assert_eq!(rows[0]["model"], "fixed");
    assert_eq!(rows[0]["passed"], true);

    // `--help` and `--version` still work.
    let help = spock(dir.path(), &["--help"]);
    assert_eq!(help.code, 0);
    assert!(help.stdout.contains("check") && help.stdout.contains("prove"), "{}", help.stdout);
    assert!(!help.stdout.lines().any(|line| line.starts_with("  test ")), "{}", help.stdout);
    let ver = spock(dir.path(), &["--version"]);
    assert_eq!(ver.code, 0);
    assert!(ver.stdout.starts_with("spock "), "{}", ver.stdout);
}

#[test]
fn bare_spock_is_check_with_the_same_arguments() {
    let dir = tempfile::tempdir().unwrap();
    for (path, source) in [
        ("spec/counter.spock", SUITE_SPEC.to_owned()),
        ("missed/counter.spock", SUITE_SPEC.replace("expect = invariant(State::bounded);", "")),
        ("unchecked/p0n.spock", UNCHECKED_SPEC.to_owned()),
    ] {
        fs::create_dir_all(dir.path().join(path).parent().unwrap()).unwrap();
        fs::write(dir.path().join(path), source).unwrap();
    }
    let cases: [(&[&str], i32); 16] = [
        (&[], 0),
        (&["--quiet"], 0),
        (&["--json"], 0),
        (&["--filter", "bug_invariant"], 0),
        (&["spec", "--model", "fixed", "--json"], 0),
        (&["--ignore-expect"], 12),
        (&["--json", "--ignore-expect"], 12),
        (&["--model", "bug_deadlock", "--ignore-expect", "--json"], 11),
        (&["--model", "bug_property", "--ignore-expect", "--quiet"], 13),
        (&["spec", "--model", "fixed", "--ir"], 0),
        (&["missed"], 1),
        (&["missed", "--json"], 1),
        (&["unchecked", "--quiet"], 15),
        (&["unchecked", "--json"], 15),
        (&["--max-distinct", "1", "--json"], 150),
        (&["absent.spock"], 150),
    ];
    for (args, code) in cases {
        let args = [args, &["--no-cache", "--workers", "1"]].concat();
        let bare = spock(dir.path(), &args);
        let check = spock(dir.path(), &[&["check"], args.as_slice()].concat());
        assert_eq!(bare.code, code, "{args:?}: {}{}", bare.stdout, bare.stderr);
        assert_eq!(check.code, code, "{args:?}: {}{}", check.stdout, check.stderr);
        assert_eq!(without_timings(&bare.stdout), without_timings(&check.stdout), "{args:?}");
        assert_eq!(without_timings(&bare.stderr), without_timings(&check.stderr), "{args:?}");
    }
}

#[test]
fn spock_test_was_removed_and_is_a_usage_error() {
    let dir = tempfile::tempdir().unwrap();
    fs::create_dir_all(dir.path().join("test")).unwrap();
    fs::write(dir.path().join("test/counter.spock"), SUITE_SPEC).unwrap();
    for args in [&["test"][..], &["test", "test", "--json"], &["test", "--help"]] {
        let run = spock(dir.path(), args);
        assert_eq!(run.code, 2, "{args:?}: {}", run.stdout);
        assert!(run.stdout.is_empty(), "{args:?}: {}", run.stdout);
        assert!(
            run.stderr
                .contains("`spock test` was removed; run `spock check` with the same arguments"),
            "{args:?}: {}",
            run.stderr
        );
    }
    // Only the command is gone: a directory named `test` is still a suite path.
    let run = spock(dir.path(), &["check", "test"]);
    assert_eq!(run.code, 0, "{}{}", run.stdout, run.stderr);
    assert!(run.stdout.contains("4 models: 4 passed"), "{}", run.stdout);
}

#[test]
fn load_error_does_not_claim_expected_ok() {
    let dir = tempfile::tempdir().unwrap();
    let bad = "struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State { self }
    fn other(self) -> Bool { true }
}
model m {
    init = State::init;
    next = State::next;
    expect = invariant(State::other);
}";
    fs::write(dir.path().join("bad.spock"), bad).unwrap();
    let run = spock(dir.path(), &["check", "bad.spock"]);
    assert_eq!(run.code, 150, "stdout:\n{}", run.stdout);
    assert!(!run.stdout.contains("expected ok"), "stdout:\n{}", run.stdout);
    assert!(
        run.stdout
            .contains("FAIL  bad.spock m: error: State::other isn't one of the model's invariants"),
        "stdout:\n{}",
        run.stdout
    );
}

#[test]
fn check_auto_proves_unbounded_models_alongside_finite_models() {
    let dir = tempfile::tempdir().unwrap();
    let spec = "type RM;
type RmState = | Working | Prepared | Committed | Aborted

struct State { rm: Map<RM, RmState>, flag: Bool }

impl State {
    action init() -> State {
        State { rm: { r -> Working for r: RM }, flag: true }
    }
    action prepare(self, r: RM) -> State {
        require self.rm[r] == Working;
        Self { ..self, rm: self.rm.update(r, Prepared) }
    }
    action commit(self, r: RM) -> State {
        require self.rm[r] == Prepared;
        require all o: RM { self.rm[o] == Prepared || self.rm[o] == Committed };
        Self { ..self, rm: self.rm.update(r, Committed) }
    }
    action abort(self, r: RM) -> State {
        require self.rm[r] == Working || self.rm[r] == Prepared;
        require all o: RM { self.rm[o] != Committed };
        Self { ..self, rm: self.rm.update(r, Aborted) }
    }
    action next(self) -> State {
        any r: RM {
            any { self.prepare(r), self.commit(r), self.abort(r) }
        }
    }
    fn consistent(self) -> Bool {
        all r1: RM, r2: RM { !(self.rm[r1] == Aborted && self.rm[r2] == Committed) }
    }
    fn ind_inv(self) -> Bool {
        self.consistent()
            && (all r: RM { self.rm[r] == Committed ==> all o: RM { self.rm[o] != Working } })
    }
    fn init_false(self) -> Bool {
        !self.flag
    }
}

model finite {
    type RM = {r1, r2};
    init = State::init;
    next = State::next;
    invariants = [State::consistent];
    deadlock = false;
}

model unbounded {
    init = State::init;
    next = State::next;
    invariants = [State::consistent];
    inductive = [State::ind_inv];
    deadlock = false;
}

model unbounded_init_bug {
    ..unbounded;
    inductive = [State::init_false];
    expect = invariant(State::init_false);
}";
    fs::write(dir.path().join("tcommit.spock"), spec).unwrap();

    let run = spock(dir.path(), &["check", "tcommit.spock"]);
    assert_eq!(run.code, 0, "stdout:\n{}\nstderr:\n{}", run.stdout, run.stderr);
    assert!(run.stdout.contains("ok    tcommit.spock finite ("), "{}", run.stdout);
    assert!(run.stdout.contains("ok    tcommit.spock unbounded (proved "), "{}", run.stdout);
    assert!(
        run.stdout
            .contains("ok    tcommit.spock unbounded_init_bug (invariant(State::init_false))"),
        "{}",
        run.stdout
    );
    assert!(run.stdout.contains("3 models: 3 passed, 0 failed"), "{}", run.stdout);

    let json_run = spock(dir.path(), &["check", "tcommit.spock", "--json"]);
    assert_eq!(json_run.code, 0, "stdout:\n{}\nstderr:\n{}", json_run.stdout, json_run.stderr);
    let rows = rows(&json_run.stdout);
    assert_eq!(rows.len(), 3);
    assert!(rows.iter().all(|r| r["passed"] == true), "{rows:?}");
    assert!(rows[1]["proved"].as_u64().unwrap() > 0);
}

#[test]
fn check_rejects_unchecked_abstract_ok_and_cti_as_violation() {
    let dir = tempfile::tempdir().unwrap();

    // P0-N: an abstract model with an unchecked liveness property must NOT pass `expect = ok`.
    fs::write(dir.path().join("p0n.spock"), UNCHECKED_SPEC).unwrap();
    // Unchecked work is incomplete, not a pass: 15.
    let run = spock(dir.path(), &["check", "p0n.spock"]);
    assert_eq!(run.code, 15, "stdout:\n{}\nstderr:\n{}", run.stdout, run.stderr);
    assert!(run.stdout.contains("FAIL  p0n.spock every:"), "{}", run.stdout);
    assert!(run.stdout.contains("unchecked:"), "{}", run.stdout);

    // P2-K: a counterexample to induction (not an initiation violation) must NOT pass
    // `expect = invariant(...)`.
    let cti_spec = "type Node;
struct State { x: Int, y: Int, s: Set<Node> }
impl State {
    action init() -> State { State { x: 0, y: 0, s: {} } }
    action step(self) -> State { require self.x < 3; Self { ..self, x: self.x + 1, y: self.x + 1 } }
    action stay(self) -> State { self }
    action next(self) -> State { any { self.step(), self.stay() } }
    fn y_nonneg(self) -> Bool { self.y >= 0 }
}
model every {
    init = State::init;
    next = State::next;
    deadlock = false;
    invariants = [State::y_nonneg];
    expect = invariant(State::y_nonneg);
}";
    fs::write(dir.path().join("p2k.spock"), cti_spec).unwrap();
    let run = spock(dir.path(), &["check", "p2k.spock"]);
    assert_eq!(run.code, 15, "stdout:\n{}\nstderr:\n{}", run.stdout, run.stderr);
    assert!(
        run.stdout.contains("counterexample to induction for State::y_nonneg"),
        "{}",
        run.stdout
    );
}

#[test]
fn check_handles_deep_expressions_without_stack_overflow() {
    let dir = tempfile::tempdir().unwrap();
    let n = 1_500usize;
    let terms = (0..n).map(|i| format!("self.x == {}", i % 2)).collect::<Vec<_>>().join(" || ");
    let spec = format!(
        "struct State {{ x: 0..=1, k: 0..=1 }}
impl State {{
    action init() -> State {{ State {{ x: 0, k: 0 }} }}
    action b(self) -> State {{ require self.k < 1; Self {{ ..self, k: 1 }} }}
    fn inv(self) -> Bool {{ {terms} }}
}}
model m {{ init = State::init; next = State::b; invariants = [State::inv]; deadlock = false; }}"
    );
    fs::write(dir.path().join("deep.spock"), spec).unwrap();
    let run = spock(dir.path(), &["check", "deep.spock"]);
    assert_eq!(run.code, 0, "stdout:\n{}\nstderr:\n{}", run.stdout, run.stderr);
    assert!(run.stdout.contains("ok    deep.spock m ("), "{}", run.stdout);

    // Beyond the nesting limit returns a clean diagnostic (exit 150), never a stack overflow.
    let terms_huge = vec!["self.x == 0"; 13_000].join(" || ");
    let spec_huge = format!(
        "struct State {{ x: 0..=1, k: 0..=1 }}
impl State {{
    action init() -> State {{ State {{ x: 0, k: 0 }} }}
    action b(self) -> State {{ require self.k < 1; Self {{ ..self, k: 1 }} }}
    fn inv(self) -> Bool {{ {terms_huge} }}
}}
model m {{ init = State::init; next = State::b; invariants = [State::inv]; deadlock = false; }}"
    );
    fs::write(dir.path().join("too_deep.spock"), spec_huge).unwrap();
    let run = spock(dir.path(), &["check", "too_deep.spock", "--no-cache"]);
    assert_eq!(run.code, 150, "stdout:\n{}\nstderr:\n{}", run.stdout, run.stderr);
    assert!(run.stderr.contains("expression is nested deeper than"), "stderr:\n{}", run.stderr);

    // P1-X residual: long `let` statement chains in actions (`steplets`) and functions (`lets`)
    // work up to the depth limit and return a clean diagnostic above it.
    let steplets_ok: String = (0..8_000).map(|i| format!("let v{i} = self.x;\n")).collect();
    let spec_ok = format!(
        "struct State {{ x: 0..=1, k: 0..=1 }}
impl State {{
    action init() -> State {{ State {{ x: 0, k: 0 }} }}
    action b(self) -> State {{
        require self.k < 1;
        {steplets_ok}
        Self {{ ..self, k: 1 }}
    }}
}}
model m {{ init = State::init; next = State::b; deadlock = false; }}"
    );
    fs::write(dir.path().join("steplets_ok.spock"), spec_ok).unwrap();
    let run = spock(dir.path(), &["check", "steplets_ok.spock", "--no-cache"]);
    assert_eq!(run.code, 0, "stdout:\n{}\nstderr:\n{}", run.stdout, run.stderr);

    let steplets_big: String = (0..13_000).map(|i| format!("let v{i} = self.x;\n")).collect();
    let spec_big = format!(
        "struct State {{ x: 0..=1, k: 0..=1 }}
impl State {{
    action init() -> State {{ State {{ x: 0, k: 0 }} }}
    action b(self) -> State {{
        {steplets_big}
        Self {{ ..self, k: 1 }}
    }}
}}
model m {{ init = State::init; next = State::b; deadlock = false; }}"
    );
    fs::write(dir.path().join("steplets_big.spock"), spec_big).unwrap();
    let run = spock(dir.path(), &["check", "steplets_big.spock", "--no-cache"]);
    assert_eq!(run.code, 150, "stdout:\n{}\nstderr:\n{}", run.stdout, run.stderr);
    assert!(run.stderr.contains("expression is nested deeper than"), "stderr:\n{}", run.stderr);
}
