//! Soundness regression tests for COI (`crates/spock_ir/src/coi.rs`) and POR
//! (`crates/spock_engine/src/por.rs`) covering GitHub issues #81, #82, #83, and #84.
//!
//! Every test verifies `exact == coi == por == (coi + por)` on BOTH `Backend::MachineCode` and
//! `Backend::Vm`.

use spock_engine::{Backend, Options, Outcome, check_on};

fn load(source: &str, model: &str) -> spock_ir::Program {
    spock_types::load("coi_por_soundness.spock", source, Some(model))
        .unwrap_or_else(|d| panic!("{}", d.render("coi_por_soundness.spock", source)))
}

/// Runs `source` under `exact`, `coi`-only, `por`-only, and `coi+por` on both `Backend::MachineCode`
/// and `Backend::Vm`, asserting every mode and backend produces the identical [`Outcome`].
fn assert_all_modes_agree(source: &str, model: &str) -> Outcome {
    let prog = load(source, model);
    let exact_opts = Options { workers: 1, ..Options::exact() };
    let coi_opts = Options { workers: 1, coi: true, por: false, ..Options::exact() };
    let por_opts = Options { workers: 1, coi: false, por: true, ..Options::exact() };
    let both_opts = Options { workers: 1, coi: true, por: true, ..Options::exact() };

    let mut reference: Option<Outcome> = None;
    for backend in [Backend::MachineCode, Backend::Vm] {
        let exact = check_on(&prog, &exact_opts, backend);
        let coi = check_on(&prog, &coi_opts, backend);
        let por = check_on(&prog, &por_opts, backend);
        let both = check_on(&prog, &both_opts, backend);

        assert_eq!(
            coi.outcome, exact.outcome,
            "{backend:?}: COI outcome differed from exact:\n  exact: {:?}\n  coi:   {:?}",
            exact.outcome, coi.outcome
        );
        assert_eq!(
            por.outcome, exact.outcome,
            "{backend:?}: POR outcome differed from exact:\n  exact: {:?}\n  por:   {:?}",
            exact.outcome, por.outcome
        );
        assert_eq!(
            both.outcome, exact.outcome,
            "{backend:?}: COI+POR outcome differed from exact:\n  exact: {:?}\n  both:  {:?}",
            exact.outcome, both.outcome
        );

        if let Some(prev) = &reference {
            assert_eq!(
                &exact.outcome, prev,
                "MachineCode and VM disagreed:\n  mc: {:?}\n  vm: {:?}",
                prev, exact.outcome
            );
        } else {
            reference = Some(exact.outcome);
        }
    }
    reference.expect("at least one backend ran")
}

#[test]
fn por_preserves_ghost_index_errors_before_a_disabled_guard() {
    // Growing #s first hides the error. The disabled arm can fail before its guard,
    // so the arm changing #g must also be explored from the initial state.
    let source = r#"
struct State {
    a: 0..=1,
    b: 0..=1,
    #s: Seq<Int>,
    #g: 0..=1,
}

impl State {
    action bad(self) -> State {
        State { ..self, #s: self.#s.update(self.#g, 1) }
    }

    action init() -> State {
        State { a: 0, b: 0, #s: [0], #g: 0 }
    }

    action next(self) -> State {
        any {
            { require self.a == 0; State { ..self, a: 1, #s: [0, 0] } },
            { let _ = self.bad(); require false; self },
            { require self.b == 0; State { ..self, b: 1, #g: 1 } },
        }
    }
}

model M {
    init = State::init;
    next = State::next;
    deadlock = false;
}
"#;
    let out = assert_all_modes_agree(source, "M");
    assert!(
        matches!(&out, Outcome::Error { message, .. }
            if message.contains("index 1 is out of range for a sequence of length 1")),
        "{out:?}"
    );
}

// ============================================================================
// Issue #81: i64::MIN must never panic in COI or POR small-int / range checks
// ============================================================================

#[test]
fn issue_81_coi_and_por_handle_i64_min_literal_without_panic() {
    // Non-overflowing arithmetic with `i64::MIN` across multi-arm `next` (exercises both COI and POR).
    let ok_src = r#"
struct State { a: 0..=1, b: 0..=1, dead: Int }
impl State {
    action init() -> State { State { a: 0, b: 0, dead: 0 } }
    action step_a(self) -> State {
        require self.a == 0;
        State { ..self, a: 1, dead: -9223372036854775808 + 1 }
    }
    action step_b(self) -> State {
        require self.b == 0;
        State { ..self, b: 1 }
    }
    action next(self) -> State { any { self.step_a(), self.step_b() } }
    fn inv(self) -> Bool { self.a <= 1 }
}
model m { init = State::init; next = State::next; invariants = [State::inv]; deadlock = false; }
"#;
    let out = assert_all_modes_agree(ok_src, "m");
    assert_eq!(out, Outcome::Ok, "expected Ok, got {out:?}");

    // Overflowing negation of `i64::MIN` on a dead field must not panic in COI/POR and must report Error.
    let neg_overflow_src = r#"
struct State { a: 0..=1, b: 0..=1, dead: Int }
impl State {
    action init() -> State { State { a: 0, b: 0, dead: 0 } }
    action step_a(self) -> State {
        require self.a == 0;
        State { ..self, a: 1, dead: -(-9223372036854775808) }
    }
    action step_b(self) -> State {
        require self.b == 0;
        State { ..self, b: 1 }
    }
    action next(self) -> State { any { self.step_a(), self.step_b() } }
    fn inv(self) -> Bool { self.a <= 1 }
}
model m { init = State::init; next = State::next; invariants = [State::inv]; deadlock = false; }
"#;
    let out = assert_all_modes_agree(neg_overflow_src, "m");
    assert!(
        matches!(&out, Outcome::Error { message, .. } if message.contains("overflow")),
        "expected integer overflow Error, got {out:?}"
    );
}

#[test]
fn issue_81_coi_and_por_handle_i64_min_const_and_range_bounds_without_panic() {
    let src = r#"
const LOW: Int = -9223372036854775808;
struct State { a: 0..=1, b: 0..=1, r: LOW..=0, dead: Int }
impl State {
    action init() -> State { State { a: 0, b: 0, r: LOW, dead: 0 } }
    action step_a(self) -> State {
        require self.a == 0;
        State { ..self, a: 1, dead: self.r + 1 }
    }
    action step_b(self) -> State {
        require self.b == 0;
        State { ..self, b: 1, dead: LOW + 2 }
    }
    action next(self) -> State { any { self.step_a(), self.step_b() } }
    fn inv(self) -> Bool { self.a <= 1 }
}
model m { init = State::init; next = State::next; invariants = [State::inv]; deadlock = false; }
"#;
    let out = assert_all_modes_agree(src, "m");
    assert_eq!(out, Outcome::Ok, "expected Ok, got {out:?}");

    // Negating a field whose range starts at `i64::MIN` overflows at runtime and must not panic
    // inside COI/POR range-bound analysis.
    let overflow_src = r#"
const LOW: Int = -9223372036854775808;
struct State { a: 0..=1, b: 0..=1, r: LOW..=0, dead: Int }
impl State {
    action init() -> State { State { a: 0, b: 0, r: LOW, dead: 0 } }
    action step_a(self) -> State {
        require self.a == 0;
        State { ..self, a: 1, dead: -self.r }
    }
    action step_b(self) -> State {
        require self.b == 0;
        State { ..self, b: 1 }
    }
    action next(self) -> State { any { self.step_a(), self.step_b() } }
    fn inv(self) -> Bool { self.a <= 1 }
}
model m { init = State::init; next = State::next; invariants = [State::inv]; deadlock = false; }
"#;
    let out = assert_all_modes_agree(overflow_src, "m");
    assert!(
        matches!(&out, Outcome::Error { message, .. } if message.contains("overflow")),
        "expected integer overflow Error, got {out:?}"
    );
}

// ============================================================================
// Issue #82: Never trust unchecked Range-typed expressions as small integers
// ============================================================================

#[test]
fn issue_82_unchecked_range_fn_param_overflow_preserved() {
    let src = r#"
struct State { x: 0..=1, dead: Int }
fn bump(n: 0..=1) -> Int { n + 1 }
impl State {
    action init() -> State { State { x: 0, dead: 0 } }
    action next(self) -> State {
        State { x: self.x, dead: bump(9223372036854775807) }
    }
    fn inv(self) -> Bool { self.x <= 1 }
}
model m { init = State::init; next = State::next; invariants = [State::inv]; deadlock = false; }
"#;
    let out = assert_all_modes_agree(src, "m");
    assert!(
        matches!(&out, Outcome::Error { message, .. } if message.contains("overflow")),
        "expected integer overflow Error, got {out:?}"
    );
}

#[test]
fn issue_82_temp_state_range_field_overflow_preserved() {
    let src = r#"
struct State { x: 0..=1, dead: Int }
impl State {
    action init() -> State { State { x: 0, dead: 0 } }
    action next(self) -> State {
        State { x: self.x, dead: State { x: 9223372036854775807, dead: 0 }.x + 1 }
    }
    fn inv(self) -> Bool { self.x <= 1 }
}
model m { init = State::init; next = State::next; invariants = [State::inv]; deadlock = false; }
"#;
    let out = assert_all_modes_agree(src, "m");
    assert!(
        matches!(&out, Outcome::Error { message, .. } if message.contains("overflow")),
        "expected integer overflow Error, got {out:?}"
    );
}

#[test]
fn issue_82_updated_state_range_field_overflow_preserved() {
    let src = r#"
struct State { x: 0..=1, dead: Int }
impl State {
    action init() -> State { State { x: 0, dead: 0 } }
    action next(self) -> State {
        State { x: self.x, dead: State { ..self, x: 9223372036854775807 }.x + 1 }
    }
    fn inv(self) -> Bool { self.x <= 1 }
}
model m { init = State::init; next = State::next; invariants = [State::inv]; deadlock = false; }
"#;
    let out = assert_all_modes_agree(src, "m");
    assert!(
        matches!(&out, Outcome::Error { message, .. } if message.contains("overflow")),
        "expected integer overflow Error, got {out:?}"
    );
}

#[test]
fn issue_82_por_preserves_overflow_from_unchecked_range_param_and_temp_state() {
    // Multi-arm model where an error-capable arm reads a `#ghost` field and passes it to an
    // unchecked `0..=1`-typed parameter; POR must mark that arm `can_error` and preserve its error.
    let src = r#"
struct State { a: 0..=1, b: 0..=1, c: 0..=1, #g: Int }
fn bump(n: 0..=1) -> Int { n + 1 }
impl State {
    action init() -> State { State { a: 0, b: 0, c: 0, #g: 9223372036854775807 } }
    action clear_g(self) -> State {
        require self.c == 0;
        State { ..self, c: 1, #g: 0 }
    }
    action step_a(self) -> State {
        require self.a == 0;
        State { ..self, a: 1 }
    }
    action trip(self) -> State {
        let v = bump(self.#g);
        require false;
        State { ..self, b: 1, #g: v }
    }
    action next(self) -> State { any { self.clear_g(), self.step_a(), self.trip() } }
    fn inv(self) -> Bool { self.a <= 1 }
}
model m { init = State::init; next = State::next; invariants = [State::inv]; deadlock = false; }
"#;
    let out = assert_all_modes_agree(src, "m");
    assert!(
        matches!(&out, Outcome::Error { message, .. } if message.contains("overflow")),
        "expected integer overflow Error, got {out:?}"
    );
}

// ============================================================================
// Issue #83: Dead fields of ANY State literal with fallible values must stay live
// ============================================================================

#[test]
fn issue_83_unyielded_state_literal_in_require_preserves_dead_field_error() {
    let src = r#"
struct State { x: 0..=1, dead: Int }
impl State {
    action init() -> State { State { x: 0, dead: 0 } }
    action next(self) -> State {
        require State { x: 0, dead: 1 / 0 }.x == 0;
        State { x: 1, dead: 0 }
    }
    fn inv(self) -> Bool { self.x <= 1 }
}
model m { init = State::init; next = State::next; invariants = [State::inv]; deadlock = false; }
"#;
    let out = assert_all_modes_agree(src, "m");
    assert!(
        matches!(&out, Outcome::Error { message, .. } if message.contains("division by zero")),
        "expected division by zero Error, got {out:?}"
    );

    // Also test an unyielded State update inside `require`.
    let upd_src = r#"
struct State { x: 0..=1, dead: Int }
impl State {
    action init() -> State { State { x: 0, dead: 0 } }
    action next(self) -> State {
        require State { ..self, dead: 1 / 0 }.x == self.x;
        State { x: 1, dead: 0 }
    }
    fn inv(self) -> Bool { self.x <= 1 }
}
model m { init = State::init; next = State::next; invariants = [State::inv]; deadlock = false; }
"#;
    let out = assert_all_modes_agree(upd_src, "m");
    assert!(
        matches!(&out, Outcome::Error { message, .. } if message.contains("division by zero")),
        "expected division by zero Error, got {out:?}"
    );
}

#[test]
fn issue_83_unyielded_state_literal_in_helper_without_state_param_preserves_error() {
    // Helper function with NO `State` parameter constructing a `State` literal in a `let` binding.
    let let_helper_src = r#"
struct State { x: 0..=1, dead: Int }
fn mk_boom() -> Int {
    let s = State { x: 0, dead: 1 / 0 };
    1
}
impl State {
    action init() -> State { State { x: 0, dead: 0 } }
    action next(self) -> State {
        require mk_boom() == 1;
        State { x: 1, dead: 0 }
    }
    fn inv(self) -> Bool { self.x <= 1 }
}
model m { init = State::init; next = State::next; invariants = [State::inv]; deadlock = false; }
"#;
    let out = assert_all_modes_agree(let_helper_src, "m");
    assert!(
        matches!(&out, Outcome::Error { message, .. } if message.contains("division by zero")),
        "expected division by zero Error, got {out:?}"
    );

    // Helper function with NO `State` parameter projecting a live field from a `State` literal
    // whose dead field overflows.
    let field_helper_src = r#"
struct State { x: 0..=1, dead: Int, other_dead: 0..=1 }
fn mk_overflow() -> Int {
    State { x: 0, dead: 9223372036854775807 + 1, other_dead: 0 }.x
}
impl State {
    action init() -> State { State { x: 0, dead: 0, other_dead: 0 } }
    action next(self) -> State {
        require mk_overflow() == 0;
        State { x: 1, dead: 0, other_dead: self.other_dead }
    }
    fn inv(self) -> Bool { self.x <= 1 }
}
model m { init = State::init; next = State::next; invariants = [State::inv]; deadlock = false; }
"#;
    let out = assert_all_modes_agree(field_helper_src, "m");
    assert!(
        matches!(&out, Outcome::Error { message, .. } if message.contains("overflow")),
        "expected integer overflow Error, got {out:?}"
    );
}

// ============================================================================
// Issue #84: Whole-State observation (equality, Map keys, Sets) pins all fields
// ============================================================================

#[test]
fn issue_84_state_equality_and_inequality_preserve_dead_fields() {
    // `State { x: 0, dead: 1 } == State { x: 0, dead: 2 }` must remain `false` (not become `true`
    // by projecting out `dead`).
    let eq_src = r#"
struct State { x: 0..=1, dead: 0..=2 }
impl State {
    action init() -> State { State { x: 0, dead: 0 } }
    action next(self) -> State {
        if (State { x: 0, dead: 1 } == State { x: 0, dead: 2 }) {
            State { x: 1, dead: 0 }
        } else {
            State { x: 0, dead: 0 }
        }
    }
    fn inv(self) -> Bool { self.x == 0 }
}
model m { init = State::init; next = State::next; invariants = [State::inv]; deadlock = false; }
"#;
    let out = assert_all_modes_agree(eq_src, "m");
    assert_eq!(out, Outcome::Ok, "expected Ok, got {out:?}");

    // And `!=` via a helper function taking two `State` values must stay `true`.
    let ne_helper_src = r#"
struct State { x: 0..=1, dead: 0..=2 }
fn differs(a: State, b: State) -> Bool { a != b }
impl State {
    action init() -> State { State { x: 0, dead: 0 } }
    action next(self) -> State {
        require differs(State { x: 0, dead: 1 }, State { x: 0, dead: 2 });
        State { x: 1, dead: 0 }
    }
    fn inv(self) -> Bool { self.x == 0 }
}
model m { init = State::init; next = State::next; invariants = [State::inv]; deadlock = false; }
"#;
    let out = assert_all_modes_agree(ne_helper_src, "m");
    assert!(
        matches!(&out, Outcome::InvariantViolated { name, .. } if name == "State::inv"),
        "expected State::inv violation, got {out:?}"
    );
}

#[test]
fn issue_84_state_as_map_key_preserves_key_identity() {
    // Two distinct `State` keys differing only in `dead` must NOT collide into a duplicate-key
    // error or overwrite each other under COI.
    let src = r#"
struct State { x: 0..=1, dead: 0..=2 }
fn lookup() -> Int {
    let m: Map<State, Int> = {
        State { x: 0, dead: 1 } -> 10,
        State { x: 0, dead: 2 } -> 20,
    };
    m[State { x: 0, dead: 2 }]
}
impl State {
    action init() -> State { State { x: 0, dead: 0 } }
    action next(self) -> State {
        if lookup() == 20 {
            State { x: 0, dead: 0 }
        } else {
            State { x: 1, dead: 0 }
        }
    }
    fn inv(self) -> Bool { self.x == 0 }
}
model m { init = State::init; next = State::next; invariants = [State::inv]; deadlock = false; }
"#;
    let out = assert_all_modes_agree(src, "m");
    assert_eq!(out, Outcome::Ok, "expected Ok, got {out:?}");
}

#[test]
fn issue_84_state_in_set_preserves_cardinality_and_membership() {
    let src = r#"
struct State { x: 0..=1, dead: 0..=2 }
impl State {
    action init() -> State { State { x: 0, dead: 0 } }
    action next(self) -> State {
        let s: Set<State> = { State { x: 0, dead: 1 }, State { x: 0, dead: 2 } };
        if s.len() == 2 && !(State { x: 0, dead: 0 } in s) {
            State { x: 0, dead: 0 }
        } else {
            State { x: 1, dead: 0 }
        }
    }
    fn inv(self) -> Bool { self.x == 0 }
}
model m { init = State::init; next = State::next; invariants = [State::inv]; deadlock = false; }
"#;
    let out = assert_all_modes_agree(src, "m");
    assert_eq!(out, Outcome::Ok, "expected Ok, got {out:?}");
}

// ============================================================================
// Positive regression check: COI still reduces ordinary dead-field specs cleanly
// ============================================================================

#[test]
fn coi_still_reduces_ordinary_dead_fields_cleanly() {
    let src = r#"
struct State { live: 0..=2, dead_ctr: 0..=10, dead_flag: Bool }
impl State {
    action init() -> State { State { live: 0, dead_ctr: 0, dead_flag: false } }
    action next(self) -> State {
        State {
            live: if self.live < 2 { self.live + 1 } else { 0 },
            dead_ctr: if self.dead_ctr < 10 { self.dead_ctr + 1 } else { 10 },
            dead_flag: !self.dead_flag,
        }
    }
    fn inv(self) -> Bool { self.live <= 2 }
}
model m { init = State::init; next = State::next; invariants = [State::inv]; deadlock = false; }
"#;
    let prog = load(src, "m");
    let coi_prog = spock_ir::coi::project_dead_fields(&prog)
        .expect("COI should still project ordinary dead fields");
    assert_eq!(coi_prog.dead_fields, vec!["dead_ctr", "dead_flag"]);
    assert_eq!(coi_prog.live_fields, vec![0]);
    coi_prog.program.validate().expect("projected COI program must validate");

    let exact_opts = Options { workers: 1, ..Options::exact() };
    let coi_opts = Options { workers: 1, coi: true, por: false, ..Options::exact() };
    for backend in [Backend::MachineCode, Backend::Vm] {
        let exact = check_on(&prog, &exact_opts, backend);
        let coi = check_on(&prog, &coi_opts, backend);
        assert_eq!(exact.outcome, Outcome::Ok);
        assert_eq!(coi.outcome, Outcome::Ok);
        assert_eq!(coi.distinct, 3, "{backend:?}: COI should collapse state space to 3 states");
        assert!(
            coi.distinct < exact.distinct,
            "{backend:?}: COI ({}) should strictly reduce exact ({})",
            coi.distinct,
            exact.distinct
        );
    }

    let out = assert_all_modes_agree(src, "m");
    assert_eq!(out, Outcome::Ok);
}

#[test]
fn ghost_erasure_must_not_make_an_external_fair_action_a_next_step() {
    // Every step toggles x, so losing the ghost does not introduce a stutter.
    // It does merge the fair action's output into Next's output. In the full
    // graph ack is continuously enabled and impossible, so no fair run exists.
    let src = r#"
struct State { x: Bool, #g: Bool }
impl State {
    action init() -> State { State { x: false, #g: false } }
    action next(self) -> State { State { x: !self.x, #g: false } }
    action ack(self) -> State { State { x: !self.x, #g: true } }
    fn never(self) -> Bool { self.x && !self.x }
    fn liveness() -> Temporal { eventually(State::never) }
}
model weak {
    init = State::init;
    next = State::next;
    fairness = [weakly_fair(State::ack)];
    properties = [State::liveness];
}
model strong { ..weak; fairness = [strongly_fair(State::ack)]; }
model own { ..weak; fairness = [weakly_fair(State::next)]; }
"#;
    for model in ["weak", "strong"] {
        assert_eq!(assert_all_modes_agree(src, model), Outcome::Ok);
    }

    // Fairness on Next itself still permits the reduction and a fair cycle.
    let projected = spock_ir::coi::project_dead_fields(&load(src, "own")).unwrap();
    assert_eq!(projected.dead_fields, ["#g"]);
    assert!(matches!(assert_all_modes_agree(src, "own"), Outcome::TemporalViolated { .. }));
}
