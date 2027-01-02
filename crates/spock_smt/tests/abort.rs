//! Whole-proof deadline and cancellation (issue #123): `ProveOptions::deadline` and
//! `ProveOptions::cancel` stop a proof early and report a typed `ProveOutcome::Aborted`.

use std::sync::Mutex;
use std::time::{Duration, Instant};

use spock_ir::Program;
use spock_smt::{
    AbortReason, CancelToken, ObligationOutcome, ProveEvent, ProveOptions, ProveOutcome, Solver,
    prove, prove_with_progress,
};

const COUNTER: &str = r#"
struct State { x: Int, y: Int }
impl State {
    action init() -> State { State { x: 0, y: 0 } }
    action step(self) -> State {
        require self.x < 5;
        Self { x: self.x + 1, y: self.y + 2 }
    }
    fn bounded(self) -> Bool { self.x >= 0 && self.x <= 5 }
    fn doubled(self) -> Bool { self.y == 2 * self.x }
}
model m {
    init = State::init;
    next = State::step;
    deadlock = false;
    invariants = [State::bounded, State::doubled];
}
"#;

/// Nonlinear arithmetic that the built-in solver cannot decide: with no per-obligation limit
/// (`timeout = Duration::ZERO`) it runs until the whole-proof budget stops it.
const HARD: &str = r#"
struct State { x: Int, y: Int, z: Int }
impl State {
    action init() -> State { State { x: 1, y: 1, z: 1 } }
    action next(self) -> State { Self { x: self.x + 1, y: self.y + 2, z: self.z + 1 } }
    fn small(self) -> Bool { self.x <= 20 }
    fn fermat(self) -> Bool {
        self.x * self.x * self.x + self.y * self.y * self.y != self.z * self.z * self.z
            || self.x * self.y * self.z == 0
    }
}
model hard {
    init = State::init;
    next = State::next;
    deadlock = false;
    constraints = [State::small];
    invariants = [State::fermat];
}
"#;

fn load(source: &str, model: &str) -> Program {
    spock_types::load_all("abort.spock", source, Some(model)).expect("valid spec")
}

fn hard_options() -> ProveOptions {
    ProveOptions {
        solver: Solver::Native,
        timeout: Duration::ZERO,
        workers: 1,
        no_cache: true,
        ..ProveOptions::default()
    }
}

#[test]
fn a_past_deadline_aborts_before_solving_anything() {
    let program = load(COUNTER, "m");
    let options = ProveOptions {
        deadline: Some(Instant::now() - Duration::from_secs(1)),
        no_cache: true,
        ..ProveOptions::default()
    };
    let started = Instant::now();
    let report = prove(&program, &options);
    assert_eq!(report.outcome, ProveOutcome::Aborted { reason: AbortReason::DeadlineExceeded });
    assert_eq!(report.outcome.exit_code(), 15);
    assert_eq!(report.proved, 0);
    assert_eq!(report.failed, 0);
    assert_eq!(report.unknown, 0);
    assert!(started.elapsed() < Duration::from_secs(1), "{:?}", started.elapsed());
}

#[test]
fn a_pre_cancelled_token_aborts_before_solving_anything() {
    let program = load(COUNTER, "m");
    let cancel = CancelToken::new();
    cancel.cancel();
    let options = ProveOptions {
        cancel: Some(cancel.clone()),
        no_cache: true,
        ..ProveOptions::default()
    };
    let report = prove(&program, &options);
    assert_eq!(report.outcome, ProveOutcome::Aborted { reason: AbortReason::Cancelled });
    assert!(cancel.is_cancelled());
}

#[test]
fn a_deadline_stops_a_hard_proof_mid_run() {
    let program = load(HARD, "hard");
    let options = ProveOptions {
        deadline: Some(Instant::now() + Duration::from_millis(300)),
        ..hard_options()
    };
    let started = Instant::now();
    let report = prove(&program, &options);
    let elapsed = started.elapsed();
    assert_eq!(report.outcome, ProveOutcome::Aborted { reason: AbortReason::DeadlineExceeded });
    assert!(
        elapsed < Duration::from_secs(10),
        "deadline did not stop the proof promptly: {elapsed:?}"
    );
}

#[test]
fn cancelling_mid_run_interrupts_a_hard_proof() {
    let program = load(HARD, "hard");
    let cancel = CancelToken::new();
    let options = ProveOptions { cancel: Some(cancel.clone()), ..hard_options() };
    let canceller = cancel.clone();
    let started = Instant::now();
    let thread = std::thread::spawn(move || {
        std::thread::sleep(Duration::from_millis(200));
        canceller.cancel();
    });
    let report = prove(&program, &options);
    let elapsed = started.elapsed();
    thread.join().expect("canceller thread");
    assert_eq!(report.outcome, ProveOutcome::Aborted { reason: AbortReason::Cancelled });
    assert!(
        elapsed < Duration::from_secs(10),
        "cancellation did not interrupt the proof promptly: {elapsed:?}"
    );
}

#[test]
fn a_generous_deadline_and_uncancelled_token_do_not_change_a_proof() {
    let program = load(COUNTER, "m");
    let cancel = CancelToken::new();
    let options = ProveOptions {
        deadline: Some(Instant::now() + Duration::from_secs(60)),
        cancel: Some(cancel),
        no_cache: true,
        ..ProveOptions::default()
    };
    let report = prove(&program, &options);
    assert_eq!(report.outcome, ProveOutcome::Proved, "{report:#?}");
}

#[test]
fn a_per_obligation_timeout_is_still_an_unknown_not_an_abort() {
    let program = load(HARD, "hard");
    let options = ProveOptions {
        timeout: Duration::from_millis(200),
        ..hard_options()
    };
    let report = prove(&program, &options);
    assert!(
        matches!(report.outcome, ProveOutcome::Unknown { .. }),
        "per-obligation timeout must stay Unknown: {report:#?}"
    );
    assert!(report.unknowns.iter().all(|u| !u.reason.is_empty()));
}

#[test]
fn an_aborted_proof_reports_every_queued_obligation_as_aborted() {
    let program = load(HARD, "hard");
    let cancel = CancelToken::new();
    let options = ProveOptions { cancel: Some(cancel.clone()), ..hard_options() };
    let events = Mutex::new(Vec::new());
    // Cancel as soon as the plan is known, so every queued obligation is still to start.
    let report = prove_with_progress(&program, &options, &|event| {
        if matches!(event, ProveEvent::Planned(_)) {
            cancel.cancel();
        }
        events.lock().expect("recorder lock").push(event);
    });
    let events = events.into_inner().expect("recorder lock");
    assert_eq!(report.outcome, ProveOutcome::Aborted { reason: AbortReason::Cancelled });
    let mut started = 0usize;
    let mut aborted = 0usize;
    let mut plan = None;
    for event in &events {
        match event {
            ProveEvent::Planned(p) => plan = Some(*p),
            ProveEvent::ObligationStarted { .. } => started += 1,
            ProveEvent::ObligationFinished { outcome, .. } => {
                assert_eq!(
                    *outcome,
                    ObligationOutcome::Aborted { reason: AbortReason::Cancelled },
                    "{events:#?}"
                );
                aborted += 1;
            }
            _ => {}
        }
    }
    let plan = plan.expect("a plan");
    assert_eq!(plan.queued, started, "{events:#?}");
    assert_eq!(started, aborted, "{events:#?}");
    assert_eq!(report.proved, plan.statically_proved, "{report:#?}");
    assert_eq!(report.obligations, plan.obligations(), "{report:#?}");
}

#[test]
fn an_external_solver_honours_the_deadline_and_cancel_token() {
    if std::process::Command::new("z3").arg("--version").output().is_err() {
        return;
    }
    let program = load(COUNTER, "m");
    let options = ProveOptions {
        solver: Solver::Z3,
        deadline: Some(Instant::now() + Duration::from_secs(60)),
        no_cache: true,
        ..ProveOptions::default()
    };
    assert_eq!(prove(&program, &options).outcome, ProveOutcome::Proved);

    let cancel = CancelToken::new();
    cancel.cancel();
    let options = ProveOptions {
        solver: Solver::Z3,
        cancel: Some(cancel),
        no_cache: true,
        ..ProveOptions::default()
    };
    assert_eq!(
        prove(&program, &options).outcome,
        ProveOutcome::Aborted { reason: AbortReason::Cancelled }
    );
}
