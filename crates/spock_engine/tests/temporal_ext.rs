//! Comprehensive CPU/VM/JIT engine tests for RFD0027:
//! - Phase 1 safety `guarantees(F, G)` (1-bit `env_ok` monitor)
//! - Phase 2 general LTL `guarantees(F, G)` (safety-closure powerset DFA)
//! - Phase 1 safety `exists_var` (belief-set tracking: history, prophecy, stuttering, `refines .. hiding`)
//! - Phase 2 liveness `exists_var` (NBA projection + weak Miyano–Hayashi & general rank-based complementation)
//! - `forall_var` safety & liveness (`S x T` product graph with hidden stutter transitions & fairness)
//! - Full backend parity: Cranelift JIT (`Backend::MachineCode`) == VM loop (`Backend::Vm`), 1 & 4 workers.

mod common;

use common::load;
use spock_engine::{Backend, Ending, Options, Outcome, Report, check_on};

fn run_both_backends(src: &str, model: &str) -> Report {
    let program = load(src, model);
    program.validate().expect("program must validate");

    let mut last: Option<Report> = None;
    for backend in [Backend::MachineCode, Backend::Vm] {
        for workers in [1, 4] {
            let options = Options { workers, ..Options::default() };
            let report = check_on(&program, &options, backend);
            if let Some(prev) = &last {
                assert_eq!(
                    prev.outcome, report.outcome,
                    "backend/worker mismatch on model `{model}` ({backend:?}, workers={workers})"
                );
                assert_eq!(
                    prev.unchecked, report.unchecked,
                    "unchecked mismatch on model `{model}` ({backend:?}, workers={workers})"
                );
            }
            last = Some(report);
        }
    }
    last.expect("ran at least once")
}

// ============================================================================================
// 1. Phase 1: Safety `guarantees(F, G)`
// ============================================================================================

#[test]
fn guarantees_safety_pass_and_env_breaks_first_and_fail_while_env_holds() {
    let src = r#"
        struct State { step: Int, env_ok: Bool, sys_ok: Bool }

        impl State {
            action init() -> State {
                State { step: 0, env_ok: true, sys_ok: true }
            }

            // Both env and sys always hold.
            action next_both_ok(self) -> State {
                require self.step < 3;
                State { step: self.step + 1, env_ok: true, sys_ok: true }
            }

            // Env breaks at step 1 while sys still holds; sys breaks at step 2.
            action next_env_breaks_first(self) -> State {
                require self.step < 2;
                if self.step == 0 {
                    State { step: 1, env_ok: false, sys_ok: true }
                } else {
                    State { step: 2, env_ok: false, sys_ok: false }
                }
            }

            // Env holds through step 1, then sys breaks on step 1 -> 2 while env holds.
            action next_sys_breaks_while_env_holds(self) -> State {
                require self.step < 2;
                if self.step == 0 {
                    State { step: 1, env_ok: true, sys_ok: true }
                } else {
                    State { step: 2, env_ok: true, sys_ok: false }
                }
            }
        }

        fn env_spec() -> Temporal {
            (fn(s: State) { s.env_ok })
                && always(fn(s: State, next: State) { next.env_ok })
        }

        fn sys_spec() -> Temporal {
            (fn(s: State) { s.sys_ok })
                && always(fn(s: State, next: State) { next.sys_ok })
        }

        fn prop() -> Temporal {
            guarantees(env_spec(), sys_spec())
        }

        model both_ok {
            init = State::init;
            next = State::next_both_ok;
            deadlock = false;
            properties = [prop];
        }

        model env_breaks_first {
            init = State::init;
            next = State::next_env_breaks_first;
            deadlock = false;
            properties = [prop];
        }

        model sys_breaks {
            init = State::init;
            next = State::next_sys_breaks_while_env_holds;
            deadlock = false;
            properties = [prop];
        }
    "#;

    let r1 = run_both_backends(src, "both_ok");
    assert_eq!(r1.outcome, Outcome::Ok);

    let r2 = run_both_backends(src, "env_breaks_first");
    assert_eq!(r2.outcome, Outcome::Ok);

    let r3 = run_both_backends(src, "sys_breaks");
    match r3.outcome {
        Outcome::TemporalViolated { name, trace, ending } => {
            assert_eq!(name, "prop");
            assert_eq!(ending, Ending::Prefix);
            assert_eq!(trace.len(), 3, "shortest trace should be step 0 -> 1 -> 2");
        }
        other => panic!("expected TemporalViolated, got {other:?}"),
    }
}

#[test]
fn guarantees_safety_simultaneous_break_strictly_stronger_than_implies() {
    // Exact litmus from `guarantees_strict_vs_imp_witness` in `TemporalOps.lean`:
    // On step 0 -> 1, BOTH env and sys break simultaneously.
    // `env ==> sys` holds vacuously, while `guarantees(env, sys)` MUST FAIL!
    let src = r#"
        struct State { b: Bool }

        impl State {
            action init() -> State { State { b: false } }
            action next(self) -> State { State { b: true } }
        }

        fn env_spec() -> Temporal {
            (fn(s: State) { !s.b }) && always(fn(s: State, next: State) { false })
        }

        fn sys_spec() -> Temporal {
            (fn(s: State) { !s.b }) && always(fn(s: State, next: State) { false })
        }

        fn imp_prop() -> Temporal {
            env_spec() ==> sys_spec()
        }

        fn guar_prop() -> Temporal {
            guarantees(env_spec(), sys_spec())
        }

        model imp_only {
            init = State::init;
            next = State::next;
            properties = [imp_prop];
        }

        model guar_only {
            init = State::init;
            next = State::next;
            properties = [guar_prop];
        }
    "#;

    assert_eq!(run_both_backends(src, "imp_only").outcome, Outcome::Ok);
    match run_both_backends(src, "guar_only").outcome {
        Outcome::TemporalViolated { name, trace, ending } => {
            assert_eq!(name, "guar_prop");
            assert_eq!(ending, Ending::Prefix);
            assert_eq!(trace.len(), 2, "must fail on step 0 -> 1");
        }
        other => panic!("expected TemporalViolated, got {other:?}"),
    }
}

#[test]
fn guarantees_safety_initial_edge_cases_and_vacuous_unsat_env() {
    let src = r#"
        struct State { b: Bool }

        impl State {
            action init() -> State { State { b: false } }
            action next(self) -> State { self }
        }

        // InitE is satisfiable (`s.b == true`), even though model starts at `s.b == false`.
        // Since PrefExt E sigma 0 holds, PrefExt M sigma 1 (`InitM(s0)`) MUST hold -> FAIL at depth 0!
        fn fail_at_init() -> Temporal {
            guarantees(
                fn(s: State) { s.b },
                fn(s: State) { s.b }
            )
        }

        // InitE is constant `false` -> unsatisfiable -> vacuous PASS!
        fn vacuous_const_false() -> Temporal {
            guarantees(
                fn(s: State) { false },
                fn(s: State) { s.b }
            )
        }

        // InitE is unsatisfiable on finite `State { b: Bool }` (`s.b && !s.b`) -> vacuous PASS!
        fn vacuous_finite_unsat() -> Temporal {
            guarantees(
                fn(s: State) { s.b && !s.b },
                fn(s: State) { false }
            )
        }

        model m_fail_init {
            init = State::init;
            next = State::next;
            properties = [fail_at_init];
        }

        model m_vacuous_const {
            init = State::init;
            next = State::next;
            properties = [vacuous_const_false];
        }

        model m_vacuous_finite {
            init = State::init;
            next = State::next;
            properties = [vacuous_finite_unsat];
        }
    "#;

    match run_both_backends(src, "m_fail_init").outcome {
        Outcome::TemporalViolated { name, trace, ending } => {
            assert_eq!(name, "fail_at_init");
            assert_eq!(ending, Ending::Prefix);
            assert_eq!(trace.len(), 1, "depth-0 violation trace");
        }
        other => panic!("expected depth-0 violation, got {other:?}"),
    }
    assert_eq!(run_both_backends(src, "m_vacuous_const").outcome, Outcome::Ok);
    assert_eq!(run_both_backends(src, "m_vacuous_finite").outcome, Outcome::Ok);
}

#[test]
fn guarantees_safety_state_invariants_stuttering_and_mutual_composition() {
    let src = r#"
        struct State { req: Bool, ack: Bool }

        impl State {
            action init() -> State { State { req: false, ack: false } }
            action next(self) -> State {
                any {
                    // Stutter explicitly.
                    self,
                    // Env raises req when ack is false.
                    { require !self.req && !self.ack; State { req: true, ack: false } },
                    // Sys raises ack when req is true.
                    { require self.req && !self.ack; State { req: true, ack: true } },
                    // Env lowers req when ack is true.
                    { require self.req && self.ack; State { req: false, ack: true } },
                    // Sys lowers ack when req is false.
                    { require !self.req && self.ack; State { req: false, ack: false } },
                }
            }
        }

        fn env_c() -> Temporal {
            (fn(s: State) { !s.req })
                && always(fn(s: State, next: State) {
                    (next.req && !s.req ==> !s.ack) && (!next.req && s.req ==> s.ack)
                })
        }

        fn sys_c() -> Temporal {
            (fn(s: State) { !s.ack })
                && always(fn(s: State, next: State) {
                    (next.ack && !s.ack ==> s.req) && (!next.ack && s.ack ==> !s.req)
                })
        }

        fn mutual() -> Temporal {
            guarantees(env_c(), sys_c()) && guarantees(sys_c(), env_c())
        }

        model handshake {
            init = State::init;
            next = State::next;
            properties = [mutual];
        }
    "#;

    assert_eq!(run_both_backends(src, "handshake").outcome, Outcome::Ok);
}

#[test]
fn guarantees_safety_state_invariants_only_simultaneous_vs_delayed() {
    let src = r#"
        struct State { a: Bool, b: Bool }

        impl State {
            action init() -> State { State { a: true, b: true } }
            // Step 0 -> 1 breaks `a` only; step 1 -> 2 breaks `b`.
            action next_delayed(self) -> State {
                if self.a && self.b {
                    State { a: false, b: true }
                } else {
                    State { a: false, b: false }
                }
            }
            // Step 0 -> 1 breaks BOTH `a` and `b`.
            action next_simul(self) -> State {
                State { a: false, b: false }
            }
        }

        fn p() -> Temporal {
            guarantees(always(fn(s: State) { s.a }), always(fn(s: State) { s.b }))
        }

        model delayed {
            init = State::init;
            next = State::next_delayed;
            properties = [p];
        }

        model simul {
            init = State::init;
            next = State::next_simul;
            properties = [p];
        }
    "#;

    assert_eq!(run_both_backends(src, "delayed").outcome, Outcome::Ok);
    match run_both_backends(src, "simul").outcome {
        Outcome::TemporalViolated { name, trace, ending } => {
            assert_eq!(name, "p");
            assert_eq!(ending, Ending::Prefix);
            assert_eq!(trace.len(), 2);
        }
        other => panic!("expected simultaneous state-invariant violation, got {other:?}"),
    }
}

// ============================================================================================
// 2. Phase 2: General LTL `guarantees(F, G)`
// ============================================================================================

#[test]
fn guarantees_ltl_liveness_in_lhs_and_rhs_and_combined_contract() {
    let src = r#"
        struct State { x: Int, env_ok: Bool, sys_ok: Bool, done: Bool }

        impl State {
            action init() -> State { State { x: 0, env_ok: true, sys_ok: true, done: false } }

            // `env_ok` breaks at step 1, `sys_ok` breaks at step 2; `done` never happens.
            action next_delayed(self) -> State {
                if self.x == 0 {
                    State { x: 1, env_ok: false, sys_ok: true, done: false }
                } else if self.x == 1 {
                    State { x: 2, env_ok: false, sys_ok: false, done: false }
                } else {
                    self
                }
            }

            // `env_ok` and `sys_ok` break together at step 1.
            action next_simul(self) -> State {
                if self.x == 0 {
                    State { x: 1, env_ok: false, sys_ok: false, done: false }
                } else {
                    self
                }
            }

            // Both safety hold forever, `done` holds at step 1.
            action next_live_ok(self) -> State {
                if self.x == 0 {
                    State { x: 1, env_ok: true, sys_ok: true, done: true }
                } else {
                    self
                }
            }

            // Safety holds forever, `done` never becomes true (breaks liveness `F ==> G`!).
            action next_live_bad(self) -> State {
                self
            }
        }

        // Liveness assumption in F (`leads_to`), safety + liveness in G (`eventually`):
        // By `guarantees_eq_closures`, C(F) = always(env_ok) and C(G) = always(sys_ok).
        fn f_ltl() -> Temporal {
            always(fn(s: State) { s.env_ok })
                && leads_to(fn(s: State) { s.x == 0 }, fn(s: State) { s.x == 1 })
        }

        fn g_ltl() -> Temporal {
            always(fn(s: State) { s.sys_ok }) && eventually(fn(s: State) { s.done })
        }

        fn guar_only() -> Temporal {
            guarantees(f_ltl(), g_ltl())
        }

        // Full Abadi-Lamport assume-guarantee contract with liveness:
        // `guarantees(F, G) && (F ==> G)`
        fn full_ag() -> Temporal {
            guarantees(f_ltl(), g_ltl()) && (f_ltl() ==> g_ltl())
        }

        // Fair-liveness assumption only (`C(always(eventually(P))) = true`).
        fn fair_assume_guar() -> Temporal {
            guarantees(
                always(eventually(fn(s: State) { s.x == 1 })),
                always(fn(s: State) { s.sys_ok })
            )
        }

        model m_delayed {
            init = State::init;
            next = State::next_delayed;
            properties = [guar_only];
        }

        model m_simul {
            init = State::init;
            next = State::next_simul;
            properties = [guar_only];
        }

        model m_full_ok {
            init = State::init;
            next = State::next_live_ok;
            fairness = [weakly_fair(State::next_live_ok)];
            properties = [full_ag];
        }

        model m_full_bad {
            init = State::init;
            next = State::next_live_bad;
            properties = [guar_only];
        }

        model m_fair_assume_fail {
            init = State::init;
            next = State::next_simul;
            properties = [fair_assume_guar];
        }
    "#;

    // C(F) fails before C(G) -> PASS (even though `done` never holds!).
    assert_eq!(run_both_backends(src, "m_delayed").outcome, Outcome::Ok);
    // C(F) and C(G) fail simultaneously -> FAIL!
    assert!(matches!(
        run_both_backends(src, "m_simul").outcome,
        Outcome::TemporalViolated { ref name, ending: Ending::Prefix, .. } if name == "guar_only"
    ));
    // Full AG with fairness -> PASS!
    assert_eq!(run_both_backends(src, "m_full_ok").outcome, Outcome::Ok);
    // `guarantees` alone passes when `sys_ok` holds forever even if `done` never happens!
    assert_eq!(run_both_backends(src, "m_full_bad").outcome, Outcome::Ok);
    // `C(always(eventually(P))) = true`, so `sys_ok` breaking MUST FAIL!
    assert!(matches!(
        run_both_backends(src, "m_fair_assume_fail").outcome,
        Outcome::TemporalViolated { ref name, ending: Ending::Prefix, .. } if name == "fair_assume_guar"
    ));
}

#[test]
fn guarantees_ltl_disjunction_of_always_in_rhs() {
    // `always(x >= 0) || always(x <= 0)` is NOT a single SafetySpec; tests Phase 2 DFA subset tracking!
    let src = r#"
        struct State { x: Int }

        impl State {
            action init() -> State { State { x: 0 } }
            action next_ok(self) -> State {
                if self.x == 0 {
                    any { State { x: 1 }, State { x: -1 } }
                } else {
                    self
                }
            }
            action next_bad(self) -> State {
                if self.x == 0 {
                    State { x: 1 }
                } else if self.x == 1 {
                    State { x: -1 }
                } else {
                    self
                }
            }
        }

        fn p() -> Temporal {
            guarantees(
                always(fn(s: State) { true }),
                always(fn(s: State) { s.x >= 0 }) || always(fn(s: State) { s.x <= 0 })
            )
        }

        model ok {
            init = State::init;
            next = State::next_ok;
            properties = [p];
        }

        model bad {
            init = State::init;
            next = State::next_bad;
            properties = [p];
        }
    "#;

    assert_eq!(run_both_backends(src, "ok").outcome, Outcome::Ok);
    match run_both_backends(src, "bad").outcome {
        Outcome::TemporalViolated { name, trace, ending } => {
            assert_eq!(name, "p");
            assert_eq!(ending, Ending::Prefix);
            assert_eq!(trace.len(), 3, "0 -> 1 -> -1 kills both disjuncts");
        }
        other => panic!("expected TemporalViolated, got {other:?}"),
    }
}

// ============================================================================================
// 3. Phase 1 & Phase 2: `exists_var` (History, Prophecy, Stuttering, Refines Hiding, Liveness)
// ============================================================================================

#[test]
fn exists_var_history_variable_refinement() {
    // Concrete state only tracks `x: 0..=2` cycling 0 -> 1 -> 2 -> 0 -> 2 (wait: 0 -> 1 -> 2 -> 2).
    // Hidden history variable `seen_one: Bool` records whether `x == 1` was ever visited,
    // required to allow reaching `x == 2`.
    let src = r#"
        struct State { x: Int }

        impl State {
            action init() -> State { State { x: 0 } }
            action next_ok(self) -> State {
                if self.x == 0 {
                    State { x: 1 }
                } else if self.x == 1 {
                    State { x: 2 }
                } else {
                    self
                }
            }
            // Jumps directly 0 -> 2 without visiting 1!
            action next_bad(self) -> State {
                if self.x == 0 {
                    State { x: 2 }
                } else {
                    self
                }
            }
        }

        fn history_prop() -> Temporal {
            exists_var seen_one: Bool {
                (fn(s: State) { s.x == 0 && !seen_one })
                    && always(fn(s: State) { s.x == 2 ==> seen_one })
                    && always(fn(s: State, next: State) {
                        after(seen_one) == (seen_one || next.x == 1)
                    })
            }
        }

        model ok {
            init = State::init;
            next = State::next_ok;
            properties = [history_prop];
        }

        model bad {
            init = State::init;
            next = State::next_bad;
            properties = [history_prop];
        }
    "#;

    assert_eq!(run_both_backends(src, "ok").outcome, Outcome::Ok);
    match run_both_backends(src, "bad").outcome {
        Outcome::TemporalViolated { name, trace, ending } => {
            assert_eq!(name, "history_prop");
            assert_eq!(ending, Ending::Prefix);
            assert_eq!(trace.len(), 2, "0 -> 2 violates history requirement at step 1");
        }
        other => panic!("expected TemporalViolated, got {other:?}"),
    }
}

#[test]
fn exists_var_prophecy_variable_refinement() {
    // Exact Abadi-Lamport prophecy witness (`prophecy_existsVar_witness` in `TemporalOps.lean`):
    // Visible `out` starts at `None`, nondeterministically picks `Some(false)` or `Some(true)`.
    // Hidden prophecy variable `guess: Bool` MUST be constant from step 0 and match `out` when chosen!
    let src = r#"
        struct State { out: Option<Bool> }

        impl State {
            action init() -> State { State { out: None } }

            // Valid prophecy spec: once chosen, `out` stays fixed.
            action next_ok(self) -> State {
                if self.out == None {
                    any b: Bool { State { out: Some(b) } }
                } else {
                    self
                }
            }

            // Broken: after picking `Some(false)`, flips to `Some(true)` -> NO single prophecy works!
            action next_bad(self) -> State {
                if self.out == None {
                    State { out: Some(false) }
                } else if self.out == Some(false) {
                    State { out: Some(true) }
                } else {
                    self
                }
            }
        }

        fn prophecy_prop() -> Temporal {
            exists_var guess: Bool {
                (fn(s: State) { s.out == None })
                    && always(fn(s: State, next: State) {
                        (s.out == None && next.out == Some(guess) && after(guess) == guess)
                            || (next.out == s.out && after(guess) == guess)
                    })
            }
        }

        model ok {
            init = State::init;
            next = State::next_ok;
            properties = [prophecy_prop];
        }

        model bad {
            init = State::init;
            next = State::next_bad;
            properties = [prophecy_prop];
        }
    "#;

    assert_eq!(run_both_backends(src, "ok").outcome, Outcome::Ok);
    match run_both_backends(src, "bad").outcome {
        Outcome::TemporalViolated { name, trace, ending } => {
            assert_eq!(name, "prophecy_prop");
            assert_eq!(ending, Ending::Prefix);
            assert_eq!(trace.len(), 3, "None -> Some(false) -> Some(true) empties belief set");
        }
        other => panic!("expected TemporalViolated, got {other:?}"),
    }
}

#[test]
fn exists_var_stuttering_variable_closure() {
    // Concrete jumps `v: 0 -> 2` in ONE step.
    // Abstract requires TWO hidden transitions: `(v=0, h=0) -> (v=0, h=1) -> (v=2, h=1)`.
    // Tests `StutterReach` hidden-step closure in Phase 1 belief-set tracking!
    let src = r#"
        struct State { v: Int }

        impl State {
            action init() -> State { State { v: 0 } }
            action next_ok(self) -> State {
                if self.v == 0 { State { v: 2 } } else { self }
            }
            action next_bad(self) -> State {
                if self.v == 0 { State { v: 3 } } else { self }
            }
        }

        fn stutter_prop() -> Temporal {
            exists_var h in {0, 1} {
                (fn(s: State) { s.v == 0 && h == 0 })
                    && always(fn(s: State, next: State) {
                        (s.v == 0 && next.v == 0 && h == 0 && after(h) == 1)
                            || (s.v == 0 && next.v == 2 && h == 1 && after(h) == 1)
                            || (next.v == s.v && after(h) == h)
                    })
            }
        }

        model ok {
            init = State::init;
            next = State::next_ok;
            properties = [stutter_prop];
        }

        model bad {
            init = State::init;
            next = State::next_bad;
            properties = [stutter_prop];
        }
    "#;

    assert_eq!(run_both_backends(src, "ok").outcome, Outcome::Ok);
    match run_both_backends(src, "bad").outcome {
        Outcome::TemporalViolated { name, trace, ending } => {
            assert_eq!(name, "stutter_prop");
            assert_eq!(ending, Ending::Prefix);
            assert_eq!(trace.len(), 2);
        }
        other => panic!("expected TemporalViolated, got {other:?}"),
    }
}

#[test]
fn exists_var_refines_hiding_sugar_pass_and_fail() {
    let src = r#"
        type Val;

        struct AbsState { out: Option<Val>, prophecy: Val }
        impl AbsState {
            action init() -> AbsState {
                any g: Val { AbsState { out: None, prophecy: g } }
            }
            action next(self) -> AbsState {
                require self.out == None;
                AbsState { out: Some(self.prophecy), prophecy: self.prophecy }
            }
        }
        spec abs_choice {
            init = AbsState::init;
            next = AbsState::next;
        }

        struct State { out: Option<Val> }
        impl State {
            action init() -> State { State { out: None } }
            action next_ok(self) -> State {
                if self.out == None {
                    any v: Val { State { out: Some(v) } }
                } else {
                    self
                }
            }
            // Changes `out` to a different Val after already choosing one!
            action next_bad(self) -> State {
                any v: Val { State { out: Some(v) } }
            }
            fn as_abs(self, guess: Val) -> AbsState {
                AbsState { out: self.out, prophecy: guess }
            }
        }

        model refine_ok {
            type Val = {v1, v2, v3};
            init = State::init;
            next = State::next_ok;
            refines = [abs_choice via State::as_abs hiding guess: Val];
        }

        model refine_bad {
            type Val = {v1, v2};
            init = State::init;
            next = State::next_bad;
            refines = [abs_choice via State::as_abs hiding guess: Val];
        }
    "#;

    assert_eq!(run_both_backends(src, "refine_ok").outcome, Outcome::Ok);
    match run_both_backends(src, "refine_bad").outcome {
        Outcome::TemporalViolated { name, trace, ending } => {
            assert!(name.contains("refines abs_choice via State::as_abs hiding guess"), "{name}");
            assert_eq!(ending, Ending::Prefix);
            assert_eq!(trace.len(), 3, "None -> Some(v1) -> Some(v2) breaks prophecy refinement");
        }
        other => panic!("expected TemporalViolated, got {other:?}"),
    }
}

#[test]
fn exists_var_nested_and_multi_binder() {
    let src = r#"
        struct State { x: Int }

        impl State {
            action init() -> State { State { x: 0 } }
            action next(self) -> State {
                if self.x < 3 { State { x: self.x + 1 } } else { self }
            }
        }

        // Explicitly nested `exists_var a { exists_var b { ... } }` encoding `x == 2*a + b`.
        fn nested_ok() -> Temporal {
            exists_var a: Bool {
                exists_var b: Bool {
                    always(fn(s: State) {
                        s.x == (if a { 2 } else { 0 }) + (if b { 1 } else { 0 })
                    })
                }
            }
        }

        // Impossible: `x` reaches 3, which cannot equal `a + b` when both are in `{0, 1}`!
        fn nested_bad() -> Temporal {
            exists_var a in {0, 1}, b in {0, 1} {
                always(fn(s: State) { s.x == a + b })
            }
        }

        model m_ok {
            init = State::init;
            next = State::next;
            properties = [nested_ok];
        }

        model m_bad {
            init = State::init;
            next = State::next;
            properties = [nested_bad];
        }
    "#;

    assert_eq!(run_both_backends(src, "m_ok").outcome, Outcome::Ok);
    match run_both_backends(src, "m_bad").outcome {
        Outcome::TemporalViolated { name, trace, ending } => {
            assert_eq!(name, "nested_bad");
            assert_eq!(ending, Ending::Prefix);
            assert_eq!(trace.len(), 4, "x = 0 -> 1 -> 2 -> 3 fails when x reaches 3");
        }
        other => panic!("expected TemporalViolated, got {other:?}"),
    }
}

#[test]
fn exists_var_state_labels_share_one_tuple_per_letter() {
    let src = r#"
        struct State { x: Int }
        impl State {
            action init() -> State { Self { x: 0 } }
            action next(self) -> State { Self { x: (self.x + 1) % 8 } }
        }
        fn match_last() -> Temporal {
            exists_var h in 0..2048 {
                eventually(fn(s: State) { h == 2047 && s.x == 0 })
            }
        }
        fn alternating() -> Temporal {
            exists_var h in 0..2 {
                always(eventually(fn(s: State) { h == 0 })) &&
                always(eventually(fn(s: State) { h == 1 }))
            }
        }
        fn incompatible() -> Temporal {
            exists_var h in 0..2 {
                always(fn(s: State) { h == 0 }) &&
                eventually(fn(s: State) { h == 1 })
            }
        }
        fn must_change() -> Temporal {
            exists_var h in 0..2 {
                always(fn(s: State, t: State) { h == after(h) }) &&
                always(eventually(fn(s: State) { h == 0 })) &&
                always(eventually(fn(s: State) { h == 1 }))
            }
        }
        model large { init = State::init; next = State::next; properties = [match_last]; }
        model vary { ..large; properties = [alternating]; }
        model conflict { ..large; properties = [incompatible]; }
        model coupled { ..large; properties = [must_change]; }
    "#;
    // The last hidden value satisfies the first label. Storing a separate
    // control for each tuple would exceed the projected-state limit.
    assert_eq!(run_both_backends(src, "large").outcome, Outcome::Ok);
    // A tuple may change between letters, including on a visible stutter.
    assert_eq!(run_both_backends(src, "vary").outcome, Outcome::Ok);
    // It cannot change between literals, or across a step requiring equality.
    for model in ["conflict", "coupled"] {
        assert!(matches!(run_both_backends(src, model).outcome, Outcome::TemporalViolated { .. }));
    }
}

#[test]
fn exists_var_liveness_weak_eventually_phase2() {
    // Phase 2 weak NBA path (Miyano-Hayashi breakpoint complementation):
    // Hidden prophecy `target: Bool` is constant and must eventually match `s.out == Some(target)`.
    let src = r#"
        struct State { out: Option<Bool> }

        impl State {
            action init() -> State { State { out: None } }
            action pick(self) -> State {
                require self.out == None;
                any b: Bool { State { out: Some(b) } }
            }
            action next(self) -> State { self.pick() }
        }

        fn prophecy_live() -> Temporal {
            exists_var target: Bool {
                always(fn(s: State, next: State) { after(target) == target })
                    && eventually(fn(s: State) { s.out == Some(target) })
            }
        }

        // With weak fairness of `pick`, every fair run eventually picks `Some(b)` -> PASS!
        model fair_ok {
            init = State::init;
            next = State::next;
            deadlock = false;
            fairness = [weakly_fair(State::pick)];
            properties = [prophecy_live];
        }

        // Without fairness, the run can stutter at `None` forever -> FAIL with lasso!
        model unfair_bad {
            init = State::init;
            next = State::next;
            deadlock = false;
            properties = [prophecy_live];
        }
    "#;

    assert_eq!(run_both_backends(src, "fair_ok").outcome, Outcome::Ok);
    match run_both_backends(src, "unfair_bad").outcome {
        Outcome::TemporalViolated { name, trace, ending } => {
            assert_eq!(name, "prophecy_live");
            assert_eq!(trace.len(), 1);
            assert_eq!(ending, Ending::Stutters);
        }
        other => panic!("expected stuttering lasso violation, got {other:?}"),
    }
}

#[test]
fn exists_var_liveness_non_weak_recurrence_phase2() {
    // Phase 2 general (non-weak!) Büchi complementation via rank-based KV/Schewe construction:
    // Concrete toggles `flag: false <-> true` under fairness; hidden `h: Bool` stays constant
    // and must match `s.flag` infinitely often (`always(eventually(s.flag == h))`).
    let src = r#"
        struct State { flag: Bool }

        impl State {
            action init() -> State { State { flag: false } }
            action toggle(self) -> State { State { flag: !self.flag } }
            action next_toggle(self) -> State { self.toggle() }
            action next_stuck_false(self) -> State { State { flag: false } }
        }

        // Constant `h` must equal `true` AND match `flag` infinitely often!
        fn recur_true() -> Temporal {
            exists_var h: Bool {
                (fn(s: State) { h })
                    && always(fn(s: State, next: State) { after(h) == h })
                    && always(eventually(fn(s: State) { s.flag == h }))
            }
        }

        // Fair toggling visits `flag == true` infinitely often -> PASS!
        model fair_toggle_ok {
            init = State::init;
            next = State::next_toggle;
            fairness = [weakly_fair(State::toggle)];
            properties = [recur_true];
        }

        // Stuck at `flag == false` -> NEVER visits `flag == true` -> FAIL!
        model stuck_bad {
            init = State::init;
            next = State::next_stuck_false;
            properties = [recur_true];
        }
    "#;

    assert_eq!(run_both_backends(src, "fair_toggle_ok").outcome, Outcome::Ok);
    match run_both_backends(src, "stuck_bad").outcome {
        Outcome::TemporalViolated { name, trace, ending } => {
            assert_eq!(name, "recur_true");
            assert_eq!(trace.len(), 1);
            assert_eq!(ending, Ending::Stutters);
        }
        other => panic!("expected TemporalViolated, got {other:?}"),
    }
}

#[test]
fn exists_var_refines_hiding_with_abstract_fairness_phase2() {
    // End-to-end Phase 2 test: `refines ... hiding` where the abstract spec has `weakly_fair`!
    let src = r#"
        struct AbsState { done: Bool, hidden: Bool }
        impl AbsState {
            action init() -> AbsState {
                any h: Bool { AbsState { done: false, hidden: h } }
            }
            action finish(self) -> AbsState {
                require !self.done;
                AbsState { done: true, hidden: self.hidden }
            }
            action next(self) -> AbsState { self.finish() }
        }
        spec abs_live {
            init = AbsState::init;
            next = AbsState::next;
            fairness = [weakly_fair(AbsState::finish)];
        }

        struct State { done: Bool }
        impl State {
            action init() -> State { State { done: false } }
            action finish(self) -> State {
                require !self.done;
                State { done: true }
            }
            action next(self) -> State { self.finish() }
            fn as_abs(self, h: Bool) -> AbsState {
                AbsState { done: self.done, hidden: h }
            }
        }

        model ok_fair {
            init = State::init;
            next = State::next;
            deadlock = false;
            fairness = [weakly_fair(State::finish)];
            refines = [abs_live via State::as_abs hiding h: Bool];
        }

        model bad_unfair {
            init = State::init;
            next = State::next;
            deadlock = false;
            refines = [abs_live via State::as_abs hiding h: Bool];
        }
    "#;

    assert_eq!(run_both_backends(src, "ok_fair").outcome, Outcome::Ok);
    match run_both_backends(src, "bad_unfair").outcome {
        Outcome::TemporalViolated { name, ending, .. } => {
            assert!(name.contains("refines abs_live via State::as_abs hiding h"), "{name}");
            assert_eq!(ending, Ending::Stutters);
        }
        other => panic!("expected unfair refinement violation, got {other:?}"),
    }
}

#[test]
fn exists_var_liveness_multi_recurrence_counter_degen_phase2() {
    // Exercises per-SCC multi-acceptance counter degeneralization (`k >= 2` active sets in one SCC)
    // AND general non-weak rank-based complementation with nontrivial hidden prophecy choice:
    // constant `h in {0, 1}` must satisfy BOTH `always(eventually(x == h))` AND
    // `always(eventually(x == 2))`.
    let src = r#"
        struct State { x: Int }

        impl State {
            action init() -> State { State { x: 0 } }
            // Cycles 0 -> 1 -> 2 -> 0 -> ... (visits 0, 1, and 2 infinitely often under fairness).
            action step_cycle(self) -> State {
                State { x: (self.x + 1) % 3 }
            }
            // Oscillates 0 <-> 1, never reaching 2!
            action step_no_two(self) -> State {
                State { x: 1 - self.x }
            }
            // Jumps 0 -> 2 and stays at 2 forever (never revisits 0 or 1!).
            action step_only_two(self) -> State {
                State { x: 2 }
            }
        }

        fn both_recur() -> Temporal {
            exists_var h in {0, 1} {
                always(fn(s: State, next: State) { after(h) == h })
                    && always(eventually(fn(s: State) { s.x == h }))
                    && always(eventually(fn(s: State) { s.x == 2 }))
            }
        }

        model ok_cycle {
            init = State::init;
            next = State::step_cycle;
            fairness = [weakly_fair(State::step_cycle)];
            properties = [both_recur];
        }

        model bad_no_two {
            init = State::init;
            next = State::step_no_two;
            fairness = [weakly_fair(State::step_no_two)];
            properties = [both_recur];
        }

        model bad_only_two {
            init = State::init;
            next = State::step_only_two;
            fairness = [weakly_fair(State::step_only_two)];
            properties = [both_recur];
        }
    "#;

    assert_eq!(run_both_backends(src, "ok_cycle").outcome, Outcome::Ok);
    assert!(matches!(
        run_both_backends(src, "bad_no_two").outcome,
        Outcome::TemporalViolated { ref name, .. } if name == "both_recur"
    ));
    assert!(matches!(
        run_both_backends(src, "bad_only_two").outcome,
        Outcome::TemporalViolated { ref name, .. } if name == "both_recur"
    ));
}

// ============================================================================================
// 4. `forall_var` (Safety, Stuttering Adversarial Choice, Liveness, Nesting, De Morgan)
// ============================================================================================

#[test]
fn quantified_strong_fairness_keeps_the_nearest_accepting_subcomponent() {
    // Removing states where ack is enabled leaves two fair singleton SCCs.
    // DFS reaches 4 first, but the shortest fair prefix leads to 5.
    let src = r#"
        struct State { x: Int }
        impl State {
            action init() -> State { Self { x: 0 } }
            action goto(self, x: Int) -> State { Self { x: x } }
            action next(self) -> State {
                if self.x == 0 { any { self.goto(1), self.goto(2) } }
                else if self.x == 1 { self.goto(3) }
                else if self.x == 3 { self.goto(4) }
                else if self.x == 2 { self.goto(5) }
                else { self.goto(0) }
            }
            action ack(self) -> State { require self.x < 4; self.goto(99) }
            fn progress() -> Temporal { forall_var h in 0..1 { eventually(fn(s: State) { s.x == 99 && h == 0 }) } }
        }
        model m {
            init = State::init;
            next = State::next;
            fairness = [strongly_fair(State::ack)];
            properties = [State::progress];
        }
    "#;
    let report = run_both_backends(src, "m");
    let Outcome::TemporalViolated { trace, ending, .. } = report.outcome else {
        panic!("expected a lasso");
    };
    assert_eq!(trace.len(), 3);
    assert_eq!(ending.back_to(trace.len()), Some(2));
    assert_eq!(trace[2].fields, vec![spock_engine::Value::Int(5)]);
}

#[test]
fn forall_var_safety_pass_fail_and_adversarial_stutter() {
    let src = r#"
        struct State { x: Int }

        impl State {
            action init() -> State { State { x: 0 } }
            action next_const(self) -> State { self }
            action next_inc(self) -> State {
                if self.x < 2 { State { x: self.x + 1 } } else { self }
            }
        }

        // Always holds for every hidden `h: Bool` and every step.
        fn safe_ok() -> Temporal {
            forall_var h: Bool {
                always(fn(s: State) { s.x >= 0 && (h || !h) })
            }
        }

        // Fails because adversarial `h` can be `false` while `s.x == 1`.
        fn safe_bad() -> Temporal {
            forall_var h: Bool {
                always(fn(s: State) { s.x == 1 ==> h })
            }
        }

        // Adversarial hidden change during a visible stutter!
        // Visible state `s` never changes (`x == 0`), yet `(s, false) -> (s, true)` MUST violate
        // `always(after(h) == h)`!
        fn stutter_adversary() -> Temporal {
            forall_var h: Bool {
                always(fn(s: State, next: State) { after(h) == h })
            }
        }

        model m_ok {
            init = State::init;
            next = State::next_inc;
            properties = [safe_ok];
        }

        model m_bad {
            init = State::init;
            next = State::next_inc;
            properties = [safe_bad];
        }

        model m_stutter {
            init = State::init;
            next = State::next_const;
            properties = [stutter_adversary];
        }
    "#;

    assert_eq!(run_both_backends(src, "m_ok").outcome, Outcome::Ok);
    match run_both_backends(src, "m_bad").outcome {
        Outcome::TemporalViolated { name, trace, ending } => {
            assert_eq!(name, "safe_bad");
            assert_eq!(ending, Ending::Prefix);
            assert_eq!(trace.len(), 2, "0 -> 1 fails with adversarial h = false");
        }
        other => panic!("expected TemporalViolated, got {other:?}"),
    }
    match run_both_backends(src, "m_stutter").outcome {
        Outcome::TemporalViolated { name, trace, ending } => {
            assert_eq!(name, "stutter_adversary");
            assert_eq!(ending, Ending::Prefix);
            assert_eq!(trace.len(), 2, "visible stutter (x=0, false) -> (x=0, true) caught");
        }
        other => panic!("expected stutter adversary violation, got {other:?}"),
    }
}

#[test]
fn forall_var_projects_whole_labels_with_independent_hidden_letters() {
    let src = r#"
        struct State { x: Int }
        impl State {
            action init() -> State { Self { x: 0 } }
            action idle(self) -> State { self }
            action advance(self) -> State { Self { x: 1 } }
        }
        fn shared() -> Temporal {
            forall_var h: Bool {
                eventually(fn(s: State) { h }) || eventually(fn(s: State) { !h })
            }
        }
        fn changing() -> Temporal {
            forall_var h: Bool {
                eventually(always(fn(s: State) { h })) || eventually(always(fn(s: State) { !h }))
            }
        }
        fn coupled() -> Temporal {
            forall_var h: Bool {
                always(fn(s: State,t: State) { h == after(h) }) ==>
                (eventually(always(fn(s: State) { h })) || eventually(always(fn(s: State) { !h })))
            }
        }
        fn guarded() -> Temporal {
            forall_var h in 0..2 { eventually(fn(s: State) { 1 / (1-h) == 0 }) }
        }
        fn delayed() -> Temporal {
            forall_var h in 0..8 { eventually(fn(s: State) { s.x == 1 && h < 8 }) }
        }
        fn last() -> Temporal {
            forall_var h in 0..8 { eventually(fn(s: State) { s.x == 1 && h < 7 }) }
        }
        model stable { init = State::init; next = State::idle; properties = [shared, coupled]; }
        model flips { ..stable; properties = [changing]; }
        model partial { ..stable; properties = [guarded]; }
        model fair { ..stable; next = State::advance; fairness = [weakly_fair(State::advance)]; properties = [delayed]; }
        model permitted { ..fair; fairness = []; }
        model violated { ..fair; properties = [last]; }
    "#;
    // The two literals must share a witness. A step predicate may also
    // couple consecutive values, in which case projection is unsound.
    for model in ["stable", "fair"] {
        assert_eq!(run_both_backends(src, model).outcome, Outcome::Ok);
    }
    // Alternating h refutes eventual stability on a constant visible
    // behavior. Model fairness, however, cannot be taken by changing h.
    for (model, len) in [("flips", 1), ("permitted", 1), ("violated", 2)] {
        let r = run_both_backends(src, model);
        assert!(
            matches!(r.outcome, Outcome::TemporalViolated { ref trace, ref ending, .. }
            if trace.len() == len && ending.back_to(len) == Some(len - 1)),
            "{model}: {:?}",
            r.outcome
        );
    }
    // h = 0 witnesses the negated label, but h = 1 is undefined.
    assert!(matches!(run_both_backends(src, "partial").outcome,
        Outcome::Error { ref message, .. } if message.contains("division by zero")));
}

#[test]
fn forall_var_liveness_pass_and_fail_with_model_fairness() {
    let src = r#"
        struct State { x: Int }

        impl State {
            action init() -> State { State { x: 0 } }
            action step(self) -> State {
                require self.x < 2;
                State { x: self.x + 1 }
            }
            action next(self) -> State { self.step() }
        }

        // Under model weak fairness, `s.x` MUST eventually reach 2 regardless of hidden `h`.
        fn live_ok() -> Temporal {
            forall_var h: Bool {
                eventually(fn(s: State) { s.x == 2 && (h || !h) })
            }
        }

        // Adversarial `h` can stay `false` forever, so `eventually(s.x == 2 && h)` MUST FAIL!
        fn live_bad() -> Temporal {
            forall_var h: Bool {
                eventually(fn(s: State) { s.x == 2 && h })
            }
        }

        // Conditional liveness: if `h` eventually becomes true, then `s.x == 2` is reached.
        fn leads_to_ok() -> Temporal {
            forall_var h: Bool {
                always(fn(s: State) { h }) ==> eventually(fn(s: State) { s.x == 2 && h })
            }
        }

        model m_ok {
            init = State::init;
            next = State::next;
            deadlock = false;
            fairness = [weakly_fair(State::step)];
            properties = [live_ok, leads_to_ok];
        }

        model m_bad {
            init = State::init;
            next = State::next;
            deadlock = false;
            fairness = [weakly_fair(State::step)];
            properties = [live_bad];
        }

        model m_unfair {
            init = State::init;
            next = State::next;
            deadlock = false;
            properties = [live_ok];
        }
    "#;

    assert_eq!(run_both_backends(src, "m_ok").outcome, Outcome::Ok);
    assert!(matches!(
        run_both_backends(src, "m_bad").outcome,
        Outcome::TemporalViolated { ref name, .. } if name == "live_bad"
    ));
    assert!(matches!(
        run_both_backends(src, "m_unfair").outcome,
        Outcome::TemporalViolated { ref name, ending: Ending::Stutters, .. } if name == "live_ok"
    ));
}

#[test]
fn quantified_mixed_step_conjunction_keeps_one_stutter_bracket() {
    let src = r#"
        struct State { x: Int }
        impl State {
            action init() -> State { Self { x: 0 } }
            action idle(self) -> State { self }
            action advance(self) -> State { Self { x: 1 } }
        }
        fn guarded() -> Temporal {
            exists_var h in 0..1 {
                always(fn(s: State, t: State) { h != 0 } && fn(s: State) { 1 / h == 1 })
            }
        }
        fn mixed() -> Temporal {
            forall_var h in 0..1 {
                always(fn(s: State) { h != 0 } && fn(s: State, t: State) { s.x != t.x })
            }
        }
        fn separate() -> Temporal {
            forall_var h in 0..1 {
                always(fn(s: State) { h != 0 }) && always(fn(s: State, t: State) { s.x != t.x })
            }
        }
        model idle { init = State::init; next = State::idle; properties = [mixed, guarded]; }
        model fair { ..idle; fairness = [weakly_fair(State::idle)]; }
        model progress { ..idle; next = State::advance; properties = [guarded]; }
        model invariant { ..idle; properties = [separate]; }
    "#;
    for model in ["idle", "fair"] {
        assert_eq!(run_both_backends(src, model).outcome, Outcome::Ok);
    }
    // A real step fails the left guard without evaluating the division.
    for (model, depth) in [("progress", 2), ("invariant", 1)] {
        assert!(matches!(
            run_both_backends(src, model).outcome,
            Outcome::TemporalViolated { ending: Ending::Prefix, ref trace, .. } if trace.len() == depth
        ));
    }
}

#[test]
fn quantified_safety_checks_fair_prefixes_and_hidden_stutters() {
    // From 0 there is a fair continuation via 2. From 1 no continuation
    // can take the continuously enabled ack. Hidden steps cannot take it.
    let src = r#"
        struct State { x: Int }
        impl State {
            action init() -> State { Self { x: 0 } }
            action bad_init() -> State { Self { x: 1 } }
            action go(self, n: Int) -> State { Self { x: n } }
            action next(self) -> State {
                if self.x == 0 { any { self.go(1), self.go(2) } } else { self }
            }
            action ack(self) -> State { require self.x != 2; self.go(2) }
        }
        fn all_good() -> Temporal {
            forall_var a: Bool { always(fn(s: State) { s.x != 1 || a }) }
        }
        fn some_good() -> Temporal {
            exists_var h: Bool { always(fn(s: State) { s.x != 1 && h }) }
        }
        fn nested() -> Temporal {
            forall_var a: Bool {
                exists_var h: Bool { always(fn(s: State) { s.x != 1 && h == a }) }
            }
        }
        fn empty() -> Temporal {
            exists_var h in 0..0 { always(fn(s: State) { h == 0 }) }
        }
        fn stutter() -> Temporal {
            forall_var a: Bool { always(fn(s: State, t: State) { after(a) == a }) }
        }
        fn failed() -> Temporal {
            exists_var h: Bool { always(fn(s: State) { s.x != 2 && h }) }
        }
        model fair { init = State::init; next = State::next; fairness = [strongly_fair(State::ack)]; properties = [all_good, some_good, nested]; }
        model stuck { ..fair; init = State::bad_init; properties = [empty, all_good, some_good, nested]; }
        model counter { ..fair; properties = [stutter]; }
        model failed_m { ..fair; properties = [failed]; }
        model empty_m { ..fair; properties = [empty]; }
    "#;
    for model in ["fair", "stuck"] {
        assert_eq!(run_both_backends(src, model).outcome, Outcome::Ok);
    }
    for (model, depth) in [("counter", 2), ("failed_m", 2), ("empty_m", 1)] {
        assert!(matches!(
            run_both_backends(src, model).outcome,
            Outcome::TemporalViolated { ending: Ending::Prefix, ref trace, .. } if trace.len() == depth
        ));
    }
}

#[test]
fn forall_var_nested_and_de_morgan_duality() {
    let src = r#"
        struct State { x: Int }

        impl State {
            action init() -> State { State { x: 0 } }
            action next(self) -> State {
                if self.x == 0 { State { x: 1 } } else { self }
            }
        }

        fn nested_ok() -> Temporal {
            forall_var a: Bool {
                forall_var b in {0, 1} {
                    always(fn(s: State) { (s.x == 0 || s.x == 1) && (b == 0 || b == 1) && (a || !a) })
                }
            }
        }

        fn nested_bad() -> Temporal {
            forall_var a: Bool {
                forall_var b in {0, 1} {
                    always(fn(s: State) { !(a && b == 1 && s.x == 1) })
                }
            }
        }

        // De Morgan: `!exists_var h: Bool { always(s.x == 99 && h) }` == `forall_var h: Bool { !always(false) }` -> PASS!
        fn neg_exists_ok() -> Temporal {
            !exists_var h: Bool {
                always(fn(s: State) { s.x == 99 && h })
            }
        }

        // De Morgan: `!forall_var h: Bool { always(s.x == 0 && h) }` == `exists_var h: Bool { eventually(!(s.x == 0 && h)) }` -> PASS!
        fn neg_forall_ok() -> Temporal {
            !forall_var h: Bool {
                always(fn(s: State) { s.x == 0 && h })
            }
        }

        model m_ok {
            init = State::init;
            next = State::next;
            properties = [nested_ok, neg_exists_ok, neg_forall_ok];
        }

        model m_bad {
            init = State::init;
            next = State::next;
            properties = [nested_bad];
        }
    "#;

    assert_eq!(run_both_backends(src, "m_ok").outcome, Outcome::Ok);
    match run_both_backends(src, "m_bad").outcome {
        Outcome::TemporalViolated { name, trace, ending } => {
            assert_eq!(name, "nested_bad");
            assert_eq!(ending, Ending::Prefix);
            assert_eq!(trace.len(), 2);
        }
        other => panic!("expected TemporalViolated, got {other:?}"),
    }
}

#[test]
fn forall_var_safety_checks_every_hidden_value_at_later_visible_states() {
    let src = r#"
        struct State { pos: Int }
        impl State {
            action init() -> State { Self { pos: 0 } }
            action next(self) -> State { Self { pos: (self.pos + 1) % 4 } }
        }

        fn bound() -> Temporal {
            forall_var x in 0..128 {
                always(fn(s: State) { s.pos + x < 130 })
            }
        }

        model m { init = State::init; next = State::next; properties = [bound]; }
    "#;
    // Only the final hidden assignment at pos = 3 violates the invariant.
    assert!(matches!(
        run_both_backends(src, "m").outcome,
        Outcome::TemporalViolated { ending: Ending::Prefix, ref trace, .. } if trace.len() == 4
    ));
    assert_eq!(run_both_backends(&src.replace("< 130", "< 131"), "m").outcome, Outcome::Ok);
}

#[test]
fn guarantees_observes_only_prefixes_with_a_fair_continuation() {
    let src = r#"
        struct State { x: Int }
        impl State {
            action init() -> State { Self { x: 0 } }
            action bad_init() -> State { Self { x: 1 } }
            action move(self, dest: Int) -> State { Self { x: dest } }
            action next(self) -> State {
                if self.x == 0 { any { self.move(1), self.move(2) } } else { self }
            }
            // At 1, Next can never take ack. At 0 a fair continuation exists via 2.
            action ack(self) -> State { require self.x != 2; self.move(2) }
        }

        fn safety() -> Temporal {
            guarantees(fn(s: State) { true }, always(fn(s: State) { s.x != 1 }))
        }
        fn ltl() -> Temporal {
            guarantees(fn(s: State) { true },
                always(fn(s: State) { s.x != 1 }) && eventually(fn(s: State) { true }))
        }
        fn hidden() -> Temporal {
            forall_var h: Bool {
                guarantees(fn(s: State) { true }, always(fn(s: State) { h || s.x != 1 }))
            }
        }
        fn fair_bad() -> Temporal {
            guarantees(fn(s: State) { true }, always(fn(s: State) { s.x != 2 }))
        }
        fn fair_bad_ltl() -> Temporal {
            guarantees(fn(s: State) { true },
                always(fn(s: State) { s.x != 2 }) && eventually(fn(s: State) { true }))
        }
        model fair {
            init = State::init;
            next = State::next;
            fairness = [weakly_fair(State::ack)];
            properties = [safety, ltl];
        }
        model no_suffix { ..fair; init = State::bad_init; }
        model fair_hidden { ..fair; properties = [hidden]; }
        model unrestricted { ..fair; fairness = []; }
        model m_bad { ..fair; properties = [fair_bad]; }
        model m_bad_ltl { ..fair; properties = [fair_bad_ltl]; }
    "#;

    for model in ["fair", "no_suffix", "fair_hidden"] {
        let report = run_both_backends(src, model);
        assert_eq!(report.outcome, Outcome::Ok);
        assert!(report.unchecked.is_empty());
    }
    for model in ["unrestricted", "m_bad", "m_bad_ltl"] {
        assert!(matches!(
            run_both_backends(src, model).outcome,
            Outcome::TemporalViolated { ending: Ending::Prefix, ref trace, .. } if trace.len() == 2
        ));
    }
}

#[test]
fn guarantees_rejects_impossible_eventuality_under_forall_var() {
    let src = r#"
        struct State { b: Bool }
        impl State {
            action init() -> State { Self { b: false } }
            action next(self) -> State { self }
        }

        fn impossible() -> Temporal {
            forall_var h: Bool {
                guarantees(always(fn(s: State) { true }), eventually(fn(s: State) { h && !h }))
            }
        }

        fn possible() -> Temporal {
            forall_var h: Bool {
                guarantees(always(fn(s: State) { true }), eventually(fn(s: State) { h }))
            }
        }

        model bad { init = State::init; next = State::next; properties = [impossible]; }
        model ok { ..bad; properties = [possible]; }
    "#;

    // The hidden value can change in the future, but it cannot be both true and false.
    assert_eq!(run_both_backends(src, "ok").outcome, Outcome::Ok);
    assert!(matches!(
        run_both_backends(src, "bad").outcome,
        Outcome::TemporalViolated { ending: Ending::Prefix, ref trace, .. } if trace.len() == 1
    ));
}

#[test]
fn guarantees_uses_the_full_declared_integer_range() {
    let src = r#"
        struct State { x: 0..=2 }
        impl State {
            action init() -> State { Self { x: 0 } }
            action next(self) -> State { self }
        }
        fn impossible() -> Temporal {
            guarantees(fn(s: State) { true }, eventually(fn(s: State) { s.x == 3 }))
        }
        fn vacuous() -> Temporal {
            guarantees(fn(s: State) { s.x == 3 }, fn(s: State) { false })
        }
        fn possible() -> Temporal {
            guarantees(fn(s: State) { true }, eventually(fn(s: State) { s.x == 2 }))
        }
        fn wrong_end() -> Temporal {
            guarantees(fn(s: State) { true }, eventually(fn(s: State, t: State) { t.x == 3 }))
        }
        model bad { init = State::init; next = State::next; properties = [impossible]; }
        model empty_env { ..bad; properties = [vacuous]; }
        model ok { ..bad; properties = [possible]; }
        model bad_step { ..bad; properties = [wrong_end]; }
    "#;
    for ty in ["0..=2", "0..3", "-1..=2", "0..N"] {
        let src = format!("const N: Int = 3;\n{}", src.replace("0..=2", ty));
        for model in ["empty_env", "ok"] {
            assert_eq!(run_both_backends(&src, model).outcome, Outcome::Ok, "{ty} {model}");
        }
        for model in ["bad", "bad_step"] {
            assert!(
                matches!(
                    run_both_backends(&src, model).outcome,
                    Outcome::TemporalViolated { ending: Ending::Prefix, .. }
                ),
                "{ty} {model}"
            );
        }
    }
}

#[test]
fn guarantees_step_constants_respect_stuttering_and_both_endpoints() {
    let src = r#"
        struct State { b: Bool }
        impl State {
            action init() -> State { Self { b: false } }
            action next(self) -> State { self }
        }
        fn env() -> Temporal { always(fn(s: State) { true }) }
        fn impossible() -> Temporal {
            guarantees(env(), eventually(fn(s: State, t: State) { false }))
        }
        fn only_stutters() -> Temporal {
            guarantees(env(), eventually(fn(s: State, t: State) { s.b == t.b }))
        }
        fn vacuous() -> Temporal {
            guarantees(eventually(fn(s: State, t: State) { s.b == t.b }), always(fn(s: State) { false }))
        }
        fn possible() -> Temporal {
            guarantees(env(), eventually(fn(s: State, t: State) { t.b }))
        }
        fn stuttering() -> Temporal {
            guarantees(env(), always(fn(s: State, t: State) { false }) &&
                              eventually(fn(s: State) { true }))
        }
        model bad { init = State::init; next = State::next; properties = [impossible]; }
        model equal { ..bad; properties = [only_stutters]; }
        model ok { ..bad; properties = [possible, stuttering, vacuous]; }
    "#;

    // A continuation may leave the reachable graph. On the actual stuttering
    // behavior an always-step is satisfied, unlike an eventually-step.
    assert_eq!(run_both_backends(src, "ok").outcome, Outcome::Ok);
    assert!(matches!(
        run_both_backends(src, "equal").outcome,
        Outcome::TemporalViolated { ending: Ending::Prefix, ref trace, .. } if trace.len() == 1
    ));
    assert!(matches!(
        run_both_backends(src, "bad").outcome,
        Outcome::TemporalViolated { ending: Ending::Prefix, ref trace, .. } if trace.len() == 1
    ));
}

#[test]
fn guarantees_step_continuations_share_concrete_endpoints() {
    let src = r#"
        struct State { b: Bool }
        impl State {
            action off() -> State { Self { b: false } }
            action on() -> State { Self { b: true } }
            action next(self) -> State { self }
        }
        fn env() -> Temporal { always(fn(s: State) { true }) }
        fn one_way() -> Temporal {
            always(fn(s: State, t: State) { !s.b && t.b })
        }
        fn repeats() -> Temporal {
            one_way() && always(eventually(fn(s: State, t: State) { !s.b && t.b }))
        }
        fn impossible() -> Temporal { guarantees(env(), repeats()) }
        fn vacuous() -> Temporal { guarantees(repeats(), always(fn(s: State) { false })) }
        fn once_only() -> Temporal {
            guarantees(env(), one_way() && eventually(fn(s: State, t: State) { !s.b && t.b }))
        }
        fn alternating() -> Temporal {
            guarantees(env(), always(eventually(fn(s: State, t: State) { !s.b && t.b })))
        }
        model ok { init = State::off; next = State::next; properties = [once_only, alternating, vacuous]; }
        model no_chain { ..ok; properties = [impossible]; }
        model wrong_start { ..ok; init = State::on; properties = [once_only]; }
    "#;
    // Extensions can leave the reachable graph, but must begin at the
    // observed state. After the one-way edge only stutters are possible.
    assert_eq!(run_both_backends(src, "ok").outcome, Outcome::Ok);
    for model in ["no_chain", "wrong_start"] {
        assert!(matches!(
            run_both_backends(src, model).outcome,
            Outcome::TemporalViolated { ending: Ending::Prefix, ref trace, .. } if trace.len() == 1
        ));
    }
}

#[test]
fn guarantees_continuations_recheck_the_last_observed_state() {
    let src = r#"
        struct State { locked: Bool, done: Bool }
        impl State {
            action init() -> State { Self { locked: false, done: false } }
            action next(self) -> State { Self { locked: true, done: false } }
        }
        fn prop() -> Temporal {
            guarantees(always(fn(s: State) { true }),
                always(fn(s: State, t: State) { !s.locked }) &&
                eventually(fn(s: State) { s.done }))
        }
        model m { init = State::init; next = State::next; properties = [prop]; }
    "#;
    // At index zero, a continuation could set done. The first actual
    // transition is legal but makes progress impossible from index one.
    assert!(matches!(
        run_both_backends(src, "m").outcome,
        Outcome::TemporalViolated { ending: Ending::Prefix, ref trace, .. } if trace.len() == 2
    ));
}

#[test]
fn guarantees_hidden_continuations_use_both_step_endpoints() {
    let src = r#"
        struct State { b: Bool }
        impl State {
            action init() -> State { Self { b: false } }
            action stay(self) -> State { self }
            action lock(self) -> State { Self { b: true } }
        }
        fn env() -> Temporal { always(fn(s: State) { true }) }
        fn full_stutter() -> Temporal {
            forall_var h: Bool {
                guarantees(env(), eventually(fn(s: State, t: State) { s.b == t.b && h == after(h) }))
            }
        }
        fn hidden_only() -> Temporal {
            forall_var h: Bool {
                guarantees(env(), eventually(fn(s: State, t: State) { s.b == t.b && h != after(h) }))
            }
        }
        fn visible_only() -> Temporal {
            forall_var h: Bool {
                guarantees(env(), eventually(fn(s: State, t: State) { s.b != t.b && h == after(h) }))
            }
        }
        fn mixed() -> Temporal {
            forall_var h: Bool {
                guarantees(env(), eventually(fn(s: State, t: State) { s.b != t.b && h != after(h) }))
            }
        }
        fn one_way() -> Temporal {
            forall_var h: Bool {
                guarantees(env(), always(fn(s: State, t: State) { !h && after(h) }) &&
                    always(eventually(fn(s: State, t: State) { !h && after(h) })))
            }
        }
        fn blocked() -> Temporal {
            forall_var h: Bool {
                guarantees(env(), always(fn(s: State, t: State) { !s.b || h }) &&
                    eventually(fn(s: State) { s.b && h }))
            }
        }
        fn partial() -> Temporal {
            forall_var h: Bool {
                guarantees(env(), always(fn(s: State, t: State) { s.b == t.b || 1 / 0 == 0 }) &&
                    eventually(fn(s: State) { true }))
            }
        }
        model ok {
            init = State::init;
            next = State::stay;
            properties = [hidden_only, visible_only, mixed, blocked, partial];
        }
        model equal { ..ok; properties = [full_stutter]; }
        model no_chain { ..ok; properties = [one_way]; }
        model locked { ..ok; next = State::lock; properties = [blocked]; }
    "#;
    assert_eq!(run_both_backends(src, "ok").outcome, Outcome::Ok);
    // Every initial hidden value works for blocked. Only after entering
    // (b=true, h=false) can the prefix no longer extend to b && h.
    for (model, depth) in [("equal", 1), ("no_chain", 1), ("locked", 2)] {
        assert!(
            matches!(
                run_both_backends(src, model).outcome,
                Outcome::TemporalViolated { ending: Ending::Prefix, ref trace, .. } if trace.len() == depth
            ),
            "{model}"
        );
    }
}

#[test]
fn guarantees_bounds_hidden_pairs_before_tabulation() {
    let src = r#"
        struct State { a: Bool, b: Bool, c: Bool, d: Bool, e: Bool, f: Bool, g: Bool, i: Bool }
        impl State {
            action init() -> State {
                Self { a: false, b: false, c: false, d: false, e: false, f: false, g: false, i: false }
            }
            action next(self) -> State { self }
        }
        fn prop() -> Temporal {
            forall_var h in 0..16 {
                guarantees(always(fn(s: State) { true }),
                    eventually(fn(s: State, t: State) { s.a != t.a && h != after(h) }))
            }
        }
        model m { init = State::init; next = State::next; properties = [prop]; }
    "#;
    // One reachable visible state, but 256 * 16 concrete valuations.
    assert!(matches!(
        run_both_backends(src, "m").outcome,
        Outcome::Error { ref message, .. } if message.contains("continuation truth tables")
    ));

    // A uniform step needs neither a pair table nor a dense product.
    let uniform = src.replace("s.a != t.a && h != after(h)", "true");
    assert_eq!(run_both_backends(&uniform, "m").outcome, Outcome::Ok);
}

#[test]
fn guarantees_uniform_steps_share_one_stutter_decision() {
    let src = r#"
        struct State { x: 0..=0 }
        impl State {
            action init() -> State { Self { x: 0 } }
            action next(self) -> State { self }
        }
        fn must_move() -> Temporal {
            guarantees(always(fn(s: State) { true }), eventually(fn(s: State, t: State) { true }))
        }
        fn conflict() -> Temporal {
            guarantees(always(fn(s: State) { true }), always(fn(s: State, t: State) { false }) &&
                       eventually(fn(s: State, t: State) { true }))
        }
        model m { init = State::init; next = State::next; properties = [must_move]; }
        model incompatible { ..m; properties = [conflict]; }
    "#;
    assert!(matches!(run_both_backends(src, "m").outcome, Outcome::TemporalViolated { .. }));
    // A negated predicate is still one step atom. It needs two
    // different valuations to witness the eventuality.
    let negated = src.replace(
        "eventually(fn(s: State, t: State) { true })",
        "eventually(!fn(s: State, t: State) { t.x != t.x })",
    );
    assert!(matches!(run_both_backends(&negated, "m").outcome, Outcome::TemporalViolated { .. }));
    let two = src.replace("0..=0", "0..=1");
    assert_eq!(run_both_backends(&two, "m").outcome, Outcome::Ok);
    assert!(matches!(
        run_both_backends(&two, "incompatible").outcome,
        Outcome::TemporalViolated { .. }
    ));
}

#[test]
fn guarantees_checks_finite_state_atoms_over_unrestricted_continuations() {
    let src = r#"
        struct State { b: Bool }
        impl State {
            action init() -> State { Self { b: false } }
            action next(self) -> State { self }
        }

        fn env() -> Temporal { always(fn(s: State) { true }) }
        fn impossible() -> Temporal {
            guarantees(env(), eventually(fn(s: State) { s.b && !s.b }))
        }
        fn possible() -> Temporal {
            guarantees(env(), eventually(fn(s: State) { s.b }))
        }
        fn vacuous() -> Temporal {
            guarantees(eventually(fn(s: State) { s.b && !s.b }), always(fn(s: State) { false }))
        }
        fn hidden() -> Temporal {
            forall_var h: Bool {
                guarantees(env(), eventually(fn(s: State) { h && s.b }))
            }
        }

        model bad { init = State::init; next = State::next; properties = [impossible]; }
        model ok { ..bad; properties = [possible, vacuous, hidden]; }
    "#;

    // The only reachable state has b = false, but the type also admits b = true.
    assert_eq!(run_both_backends(src, "ok").outcome, Outcome::Ok);
    assert!(matches!(
        run_both_backends(src, "bad").outcome,
        Outcome::TemporalViolated { ending: Ending::Prefix, ref trace, .. } if trace.len() == 1
    ));
}

#[test]
fn guarantees_skips_oversized_probes_and_discards_partial_hidden_rows() {
    let src = r#"
        struct State { b: Bool, x: 0..=127 }
        impl State {
            action init() -> State { Self { b: false, x: 0 } }
            action stay(self) -> State { self }
        }
        fn env() -> Temporal { always(fn(s: State) { true }) }
        fn over_budget() -> Temporal {
            forall_var h in 0..16 {
                guarantees(env(), always(fn(s: State, t: State) { s.b == t.b || h == after(h) || 1 / 0 == 0 }) &&
                    eventually(fn(s: State) { true }))
            }
        }
        fn partial_hidden() -> Temporal {
            forall_var h: Bool {
                guarantees(env(), eventually(fn(s: State) { !h || 1 / 0 == 0 }))
            }
        }
        fn partial_pair() -> Temporal {
            forall_var h: Bool {
                guarantees(env(), always(fn(s: State, t: State) { !h || 1 / 0 == 0 }) &&
                    eventually(fn(s: State) { true }))
            }
        }
        model ok { init = State::init; next = State::stay; properties = [over_budget]; }
        model state_error { ..ok; properties = [partial_hidden]; }
        model step_error { ..ok; properties = [partial_pair]; }
    "#;
    // 4,096 rows need 16,777,216 pair entries. Optional evidence cannot
    // exhaust the mandatory table budget. Observed changes affect h only.
    assert_eq!(run_both_backends(src, "ok").outcome, Outcome::Ok);
    let small = src.replace("0..=127", "0..=0");
    // The first hidden assignment always succeeds. On the second the
    // observed evaluation must still report the original failure.
    for model in ["state_error", "step_error"] {
        assert!(
            matches!(
                run_both_backends(&small, model).outcome,
                Outcome::Error { ref message, .. } if message.contains("division by zero")
            ),
            "{model}"
        );
    }
}

#[test]
fn guarantees_only_evaluates_partial_predicates_on_demand() {
    let src = r#"
        struct State { b: Bool }
        impl State {
            action init() -> State { Self { b: false } }
            action next(self) -> State { self }
        }

        fn env() -> Temporal { always(fn(s: State) { true }) }
        fn off_graph() -> Temporal {
            guarantees(env(), eventually(fn(s: State) { !s.b || 1 / 0 == 0 }))
        }
        fn on_graph() -> Temporal {
            guarantees(env(), eventually(fn(s: State) { s.b || 1 / 0 == 0 }))
        }
        fn stuttering() -> Temporal {
            guarantees(env(), always(fn(s: State, t: State) { 1 / 0 == 0 }) &&
                              eventually(fn(s: State) { true }))
        }

        model ok { init = State::init; next = State::next; properties = [off_graph, stuttering]; }
        model bad { ..ok; properties = [on_graph]; }
    "#;

    assert_eq!(run_both_backends(src, "ok").outcome, Outcome::Ok);
    assert!(matches!(
        run_both_backends(src, "bad").outcome,
        Outcome::Error { ref message, .. } if message.contains("division by zero")
    ));
}

#[test]
fn guarantees_requires_a_joint_witness_for_finite_state_literals() {
    let src = r#"
        struct State { b: Bool }
        impl State {
            action init() -> State { Self { b: false } }
            action next(self) -> State { self }
        }

        fn env() -> Temporal { always(fn(s: State) { true }) }
        fn conflicting() -> Temporal {
            always(fn(s: State) { !s.b }) && eventually(fn(s: State) { s.b })
        }
        fn impossible() -> Temporal { guarantees(env(), conflicting()) }
        fn vacuous() -> Temporal { guarantees(conflicting(), always(fn(s: State) { false })) }
        fn hidden_only() -> Temporal {
            forall_var h: Bool {
                guarantees(always(fn(s: State) { h }) && eventually(fn(s: State) { !h }),
                           always(fn(s: State) { false }))
            }
        }
        fn hidden_vacuous() -> Temporal {
            forall_var h: Bool {
                guarantees(always(fn(s: State) { s.b == h }) && eventually(fn(s: State) { s.b != h }),
                           always(fn(s: State) { false }))
            }
        }
        fn successive() -> Temporal {
            guarantees(env(), eventually(fn(s: State) { s.b }) && eventually(fn(s: State) { !s.b }))
        }
        fn alternative() -> Temporal {
            guarantees(env(), conflicting() || eventually(fn(s: State) { s.b }))
        }

        model bad { init = State::init; next = State::next; properties = [impossible]; }
        model ok { ..bad; properties = [vacuous, hidden_only, hidden_vacuous, successive, alternative]; }
    "#;
    assert!(matches!(
        run_both_backends(src, "bad").outcome,
        Outcome::TemporalViolated { ending: Ending::Prefix, ref trace, .. } if trace.len() == 1
    ));
    assert_eq!(run_both_backends(src, "ok").outcome, Outcome::Ok);
}

#[test]
fn existential_safety_respects_fair_extensions() {
    // Only stuttering is possible at 1. It is unfair since ack stays enabled.
    // The branch to 2 has a fair infinite extension.
    let src = r#"
        struct State { x: Int }
        impl State {
            action init() -> State { Self { x: 0 } }
            action go(self, n: Int) -> State { Self { x: n } }
            action next(self) -> State {
                if self.x == 0 { any { self.go(1), self.go(2) } } else { self }
            }
            action ack(self) -> State { require self.x == 1; self.go(2) }
        }
        fn safe() -> Temporal {
            exists_var h: Bool { always(fn(s: State) { s.x != 1 && h }) }
        }
        fn nested() -> Temporal {
            forall_var a: Bool {
                exists_var h: Bool { always(fn(s: State) { s.x != 1 && h == a }) }
            }
        }
        model fair {
            init = State::init; next = State::next;
            fairness = [weakly_fair(State::ack)];
            properties = [safe, nested];
        }
        model unrestricted { ..fair; fairness = []; }
    "#;
    assert_eq!(run_both_backends(src, "fair").outcome, Outcome::Ok);
    assert!(matches!(
        run_both_backends(src, "unrestricted").outcome,
        Outcome::TemporalViolated { .. }
    ));
}

#[test]
fn guarantees_distinguishes_contradictory_and_unobserved_integer_orderings() {
    let src = r#"
        struct State { x: Int, y: Int }
        impl State {
            action init() -> State { Self { x: 0, y: 0 } }
            action next(self) -> State { self }
        }
        fn empty_env() -> Temporal {
            guarantees(fn(s: State) { s.x < 0 && s.x >= 0 }, fn(s: State) { false })
        }
        fn impossible() -> Temporal {
            guarantees(fn(s: State) { true }, eventually(fn(s: State) { s.x < 0 && s.x >= 0 }))
        }
        fn reversed() -> Temporal {
            guarantees(fn(s: State) { true },
                       eventually(fn(s: State) { (s.x < s.y || s.y < s.x) && s.x == s.y }))
        }
        fn possible() -> Temporal {
            guarantees(fn(s: State) { true }, eventually(fn(s: State) { s.x < 0 && s.y >= 0 }))
        }
        fn different_bounds() -> Temporal {
            guarantees(fn(s: State) { true }, eventually(fn(s: State) { s.x < 2 && s.x >= 1 }))
        }
        model ok { init = State::init; next = State::next; properties = [empty_env, possible, different_bounds]; }
        model bad { ..ok; properties = [impossible]; }
        model swapped { ..ok; properties = [reversed]; }
    "#;
    assert_eq!(run_both_backends(src, "ok").outcome, Outcome::Ok);
    for model in ["bad", "swapped"] {
        assert!(matches!(
            run_both_backends(src, model).outcome,
            Outcome::TemporalViolated { ending: Ending::Prefix, .. }
        ));
    }
}

#[test]
fn guarantees_uses_declared_bounds_even_when_the_full_state_is_infinite() {
    let src = r#"
        struct Limits { x: 0..=999, y: -3..1 }
        struct State { n: Nat, limits: Limits, free: Int }
        impl State {
            action init() -> State { Self { n: 0, limits: Limits { x: 0, y: 0 }, free: 0 } }
            action next(self) -> State { self }
        }
        fn vacuous() -> Temporal {
            guarantees(fn(s: State) { s.n < 0 }, fn(s: State) { false })
        }
        fn unseen() -> Temporal {
            guarantees(fn(s: State) { true }, eventually(fn(s: State) { s.limits.x == 999 }))
        }
        fn negative() -> Temporal {
            guarantees(fn(s: State) { true }, eventually(fn(s: State) { s.n < 0 }))
        }
        fn mixed() -> Temporal {
            guarantees(fn(s: State) { true },
                eventually(fn(s: State) { 0 < s.limits.y || s.limits.x == 1000 }))
        }
        fn across() -> Temporal {
            guarantees(fn(s: State) { true },
                eventually(fn(s: State, t: State) { s.n < t.limits.y }))
        }
        fn gap() -> Temporal {
            guarantees(fn(s: State) { true }, eventually(fn(s: State) {
                s.n < 0 || (s.n >= 1 && s.n < 2 && s.n != 1)
            }))
        }
        model ok { init=State::init; next=State::next; properties=[vacuous, unseen]; }
        model below { ..ok; properties=[negative]; }
        model outside { ..ok; properties=[mixed]; }
        model step { ..ok; properties=[across]; }
        model hole { ..ok; properties=[gap]; }
    "#;
    assert_eq!(run_both_backends(src, "ok").outcome, Outcome::Ok);
    for m in ["below", "outside", "step", "hole"] {
        let result = run_both_backends(src, m).outcome;
        assert!(
            matches!(&result,Outcome::TemporalViolated { ending: Ending::Prefix, trace, .. } if trace.len()==1),
            "{m}: {result:?}"
        );
    }
}

#[test]
fn guarantees_intersects_integer_predicates_only_within_a_single_letter() {
    let src = r#"
        struct State { n: Nat, other: Int }
        impl State {
            action init() -> State { Self { n: 0, other: 0 } }
            action next(self) -> State { self }
        }
        fn vacuous() -> Temporal {
            guarantees(fn(s: State) { s.n < 6 } && fn(s: State) { 6 <= s.n }, fn(s: State) { false })
        }
        fn incompatible() -> Temporal {
            guarantees(fn(s: State) { true },
                       always(fn(s: State) { s.n < 6 }) && eventually(fn(s: State) { s.n >= 6 }))
        }
        fn excluded() -> Temporal {
            guarantees(fn(s: State) { true }, always(fn(s: State) { s.n < 2 }) &&
                always(fn(s: State) { s.n != 1 }) && eventually(fn(s: State) { s.n > 0 }))
        }
        fn separate_times() -> Temporal {
            guarantees(fn(s: State) { true },
                       eventually(fn(s: State) { s.n < 6 }) && eventually(fn(s: State) { s.n >= 6 }))
        }
        fn separate_fields() -> Temporal {
            guarantees(fn(s: State) { true },
                       always(fn(s: State) { s.n < 6 }) && eventually(fn(s: State) { s.other >= 6 }))
        }
        fn overlap() -> Temporal {
            guarantees(fn(s: State) { true },
                       always(fn(s: State) { s.n <= 6 }) && eventually(fn(s: State) { s.n >= 6 }))
        }
        model ok { init=State::init; next=State::next; properties=[vacuous,separate_times,separate_fields,overlap]; }
        model bad { ..ok; properties=[incompatible]; }
        model gap { ..ok; properties=[excluded]; }
    "#;
    assert_eq!(run_both_backends(src, "ok").outcome, Outcome::Ok);
    for m in ["bad", "gap"] {
        let result = run_both_backends(src, m).outcome;
        assert!(
            matches!(&result,Outcome::TemporalViolated { ending: Ending::Prefix, trace, .. } if trace.len()==1),
            "{m}: {result:?}"
        );
    }
}

#[test]
fn integer_guards_preserve_boolean_structure_across_closures_and_fields() {
    let src = r#"
        struct State { n: Nat, x: Int }
        impl State {
            action init() -> State { Self { n: 0, x: 0 } }
            action next(self) -> State { self }
        }
        fn impossible() -> Temporal {
            guarantees(fn(s: State){true}, eventually(fn(s: State){s.n<2} && fn(s: State){s.n>=2}))
        }
        fn not_implies() -> Temporal {
            guarantees(fn(s: State){true}, eventually(!(fn(s: State){s.n<2} ==> fn(s: State){s.n<=2})))
        }
        fn fields() -> Temporal {
            guarantees(fn(s: State){true}, eventually(fn(s: State){
                (s.n<2 && s.n>=2) || (s.x<0 && s.x>=0)
            }))
        }
        fn restricted() -> Temporal {
            guarantees(fn(s: State){true}, always(fn(s: State){s.n==0} || fn(s: State){s.n==2}) &&
                eventually(fn(s: State){s.n==1}))
        }
        fn vacuous() -> Temporal {
            guarantees(!(fn(s: State){s.n<2} || fn(s: State){s.n>=2}), fn(s: State){false})
        }
        fn different() -> Temporal {
            guarantees(fn(s: State){true}, eventually(fn(s: State){s.n<2} && fn(s: State){s.x>=2}))
        }
        fn move_later() -> Temporal {
            guarantees(fn(s: State){true}, eventually(fn(s: State,t: State){s.n<2 && t.n>=2}))
        }
        model ok { init=State::init; next=State::next; properties=[vacuous,different,move_later]; }
        model bad { ..ok; properties=[impossible]; }
        model multiple { ..ok; properties=[fields]; }
        model negated { ..ok; properties=[not_implies]; }
        model gap { ..ok; properties=[restricted]; }
    "#;
    assert_eq!(run_both_backends(src, "ok").outcome, Outcome::Ok);
    for model in ["bad", "multiple", "negated", "gap"] {
        let r = run_both_backends(src, model);
        assert!(
            matches!(r.outcome, Outcome::TemporalViolated { ending: Ending::Prefix, .. }),
            "{model}: {:?}",
            r.outcome
        );
    }
}

#[test]
fn integer_guard_keeps_the_last_bit_of_a_full_partition() {
    // The lower endpoint plus 63 singleton cuts fill the entire mask.
    let src = r#"
        struct State { n: Nat }
        impl State {
            action init() -> State { Self { n: 0 } }
            action next(self) -> State { self }
        }
        fn tail() -> Temporal {
            guarantees(fn(s: State) { true }, eventually(fn(s: State) { CONDITION }))
        }
        model m { init=State::init; next=State::next; properties=[tail]; }
    "#;
    let guard = (0..63).map(|k| format!("s.n != {k}")).collect::<Vec<_>>().join(" && ");
    let possible = src.replace("CONDITION", &guard);
    assert_eq!(run_both_backends(&possible, "m").outcome, Outcome::Ok);
    let impossible = src.replace("CONDITION", &format!("{guard} && s.n <= 62"));
    assert!(matches!(
        run_both_backends(&impossible, "m").outcome,
        Outcome::TemporalViolated { .. }
    ));
}

#[test]
fn guarantees_checks_multiple_integer_bounds_on_one_projection() {
    let src = r#"
        struct State { x: Int, y: Int }
        impl State {
            action init() -> State { Self { x: 0, y: 0 } }
            action next(self) -> State { self }
        }
        fn empty_env() -> Temporal {
            guarantees(fn(s: State) { s.x < 0 && s.x >= 1 }, fn(s: State) { false })
        }
        fn impossible() -> Temporal {
            guarantees(fn(s: State) { true }, eventually(fn(s: State) { s.x < 0 && s.x >= 1 }))
        }
        fn adjacent() -> Temporal {
            guarantees(fn(s: State) { true }, eventually(fn(s: State) { 0 < s.x && 1 > s.x }))
        }
        fn excluded() -> Temporal {
            guarantees(fn(s: State) { true },
                eventually(fn(s: State) { !(s.x < -2 || s.x >= -1) && s.x != -2 }))
        }
        fn singleton() -> Temporal {
            guarantees(fn(s: State) { true }, eventually(fn(s: State) { 1 <= s.x && s.x < 2 }))
        }
        fn mixed() -> Temporal {
            guarantees(fn(s: State) { true }, eventually(fn(s: State) { s.x < 0 && s.y >= 1 }))
        }
        fn inhabited() -> Temporal {
            guarantees(fn(s: State) { 0 < s.x && 2 > s.x }, fn(s: State) { false })
        }

        model ok { init = State::init; next = State::next; properties = [empty_env, singleton, mixed]; }
        model bad { ..ok; properties = [impossible]; }
        model gap { ..ok; properties = [adjacent]; }
        model missing { ..ok; properties = [excluded]; }
        model witness { ..ok; properties = [inhabited]; }
    "#;
    assert_eq!(run_both_backends(src, "ok").outcome, Outcome::Ok);
    for model in ["bad", "gap", "missing", "witness"] {
        assert!(matches!(
            run_both_backends(src, model).outcome,
            Outcome::TemporalViolated { ending: Ending::Prefix, ref trace, .. } if trace.len() == 1
        ));
    }
}

#[test]
fn impossible_integer_projection_matters_on_both_sides_of_guarantees() {
    let src = r#"
        struct State { x: Int, y: Int }
        impl State {
            action init() -> State { Self { x: 0, y: 0 } }
            action next(self) -> State { self }
        }
        fn empty_env() -> Temporal {
            guarantees(fn(s: State) { s.x < s.x }, fn(s: State) { false })
        }
        fn possible() -> Temporal {
            guarantees(fn(s: State) { true }, eventually(fn(s: State) { s.x < s.y }))
        }
        fn impossible() -> Temporal {
            guarantees(fn(s: State) { true }, eventually(fn(s: State) { s.x < s.x }))
        }
        model ok { init = State::init; next = State::next; properties = [empty_env, possible]; }
        model bad { ..ok; properties = [impossible]; }
    "#;
    assert_eq!(run_both_backends(src, "ok").outcome, Outcome::Ok);
    assert!(matches!(
        run_both_backends(src, "bad").outcome,
        Outcome::TemporalViolated { ending: Ending::Prefix, .. }
    ));
}

#[test]
fn existential_siblings_cannot_alias_a_product_slot() {
    use spock_ir::Temporal::{And, ExistsVar, Not};

    let src = r#"
        struct State { x: Int }
        impl State {
            action init() -> State { Self { x: 0 } }
            action next(self) -> State { self }
        }
        fn p() -> Temporal {
            exists_var x: Bool {
                (exists_var x: Bool { fn(s: State) { x } }) &&
                (exists_var x: Bool { fn(s: State) { !x } })
            }
        }
        model m { init = State::init; next = State::next; properties = [p]; }
    "#;
    // Reusing the source name is fine. Each sibling has its own witness.
    assert_eq!(run_both_backends(src, "m").outcome, Outcome::Ok);

    // The equivalent hand-built IR may reuse the first sibling's local IDs
    // for the second. Reject this unsupported product before checking x && !x.
    let mut program = load(src, "m");
    let ExistsVar { body, .. } = &mut program.model.properties[0].formula else { panic!() };
    let And(parts) = body.as_mut() else { panic!() };
    let mut sibling = parts[0].clone();
    let ExistsVar { body, .. } = &mut sibling else { panic!() };
    **body = Not(body.clone());
    parts[1] = sibling;
    program.validate().unwrap();
    for backend in [Backend::Vm, Backend::MachineCode] {
        assert!(matches!(
            check_on(&program, &Options::default(), backend).outcome,
            Outcome::Error { ref message, .. } if message.contains("distinct local IDs")
        ));
    }
}

#[test]
fn existential_conjuncts_observe_their_own_stutter_tuples() {
    let src = r#"
        struct State { x: Int }
        impl State {
            action init() -> State { Self { x: 0 } }
            action next(self) -> State { self }
        }
        fn outer() -> Temporal {
            exists_var h in 0..1 {
                eventually(fn(s: State, t: State) { h == 0 })
            }
        }
        fn nested() -> Temporal {
            exists_var h in 0..1 {
                eventually(fn(s: State, t: State) { h == 0 }) &&
                exists_var y: Bool { always(fn(s: State) { y || !y }) }
            }
        }
        fn dual() -> Temporal {
            exists_var h in 0..1 {
                always(fn(s: State, t: State) { h != 0 }) &&
                exists_var y: Bool {
                    eventually(fn(s: State, t: State) { after(y) != y })
                }
            }
        }
        model single { init = State::init; next = State::next; properties = [outer]; }
        model paired { ..single; properties = [nested]; }
        model negative { ..single; properties = [dual]; }
    "#;
    // Adding an irrelevant hidden Bool cannot make the outer eventual step real.
    for model in ["single", "paired"] {
        assert!(matches!(run_both_backends(src, model).outcome, Outcome::TemporalViolated { .. }));
    }
    // A required hidden-only move still stutters for the outer safety conjunct.
    assert_eq!(run_both_backends(src, "negative").outcome, Outcome::Ok);
}

#[test]
fn existential_safety_allows_inner_steps_before_visible_progress() {
    let src = r#"
        struct State { x: Int }
        impl State {
            action init() -> State { Self { x: 0 } }
            action next(self) -> State { Self { x: 1 } }
        }
        fn safety() -> Temporal {
            exists_var h in 0..1 {
                always(fn(s: State,t: State) { s.x != t.x }) &&
                exists_var y: Bool {
                    fn(s: State) { !y } &&
                    always(fn(s: State,t: State) { s.x == t.x || y })
                }
            }
        }
        model safe { init = State::init; next = State::next; properties = [safety]; }
    "#;
    // Flip y while x and h stutter, then take the visible transition with y set.
    assert_eq!(run_both_backends(src, "safe").outcome, Outcome::Ok);
}

#[test]
fn guarantees_share_all_integer_fields_at_each_instant() {
    let src = r#"
        struct State { n: Nat, i: Int }
        impl State {
            action init() -> State { Self { n: 0, i: 0 } }
            action next(self) -> State { self }
            fn allowed(self) -> Bool { self.n < 2 || self.i < 0 }
            fn outside(self) -> Bool { self.i >= 1 && self.n >= 3 }
        }
        fn impossible() -> Temporal {
            guarantees(fn(s: State) { true }, always(State::allowed) && eventually(State::outside))
        }
        fn split() -> Temporal {
            guarantees(fn(s: State) { true }, always(State::allowed) &&
                always(fn(s: State) { s.i >= 0 }) && eventually(fn(s: State) { s.n >= 2 }))
        }
        fn negative() -> Temporal {
            guarantees(fn(s: State) { true }, always(State::allowed) && !always(State::allowed))
        }
        fn empty() -> Temporal {
            guarantees(State::allowed && State::outside, fn(s: State) { false })
        }
        fn later() -> Temporal {
            guarantees(fn(s: State) { true }, eventually(State::allowed) && eventually(State::outside))
        }
        fn overlap() -> Temporal {
            guarantees(fn(s: State) { true }, always(State::allowed) &&
                eventually(fn(s: State) { s.i <= 0 && s.n >= 2 }))
        }
        model bad { init = State::init; next = State::next; properties = [impossible]; deadlock = false; }
        model many { ..bad; properties = [split]; }
        model neg { ..bad; properties = [negative]; }
        model vacuous { ..bad; properties = [empty]; }
        model separate { ..bad; properties = [later]; }
        model compatible { ..bad; properties = [overlap]; }
    "#;
    for model in ["bad", "many", "neg"] {
        assert!(matches!(run_both_backends(src, model).outcome, Outcome::TemporalViolated { .. }));
    }
    // The last case has a witness at (2, -1), outside the model's reachable states.
    for model in ["vacuous", "separate", "compatible"] {
        assert_eq!(run_both_backends(src, model).outcome, Outcome::Ok);
    }
}

#[test]
fn integer_guards_check_exclusions_beyond_one_machine_word() {
    let excluded = (0..65).map(|k| format!("s.n != {k}")).collect::<Vec<_>>().join(" && ");
    let src = r#"
        struct State { n: Nat, done: Bool }
        impl State {
            action init() -> State { Self { n: 0, done: false } }
            action next(self) -> State { self }
        }
        fn impossible() -> Temporal {
            guarantees(fn(s: State) { true }, eventually(fn(s: State) { EXCLUDE && s.n <= 64 }))
        }
        fn empty() -> Temporal {
            guarantees(fn(s: State) { EXCLUDE && s.n <= 64 }, fn(s: State) { false })
        }
        fn possible() -> Temporal {
            guarantees(fn(s: State) { true }, eventually(fn(s: State) {
                (s.n == 0 || s.n == 65) && EXCLUDE
            }))
        }
        fn mixed() -> Temporal {
            guarantees(fn(s: State) { true }, always(fn(s: State) { s.done || s.n < 1 }) &&
                eventually(fn(s: State) { !s.done && s.n >= 1 }))
        }
        model bad { init=State::init; next=State::next; properties=[impossible]; }
        model flag { ..bad; properties=[mixed]; }
        model good { ..bad; properties=[empty,possible]; }
    "#
    .replace("EXCLUDE", &excluded);
    assert_eq!(run_both_backends(&src, "good").outcome, Outcome::Ok);
    for model in ["bad", "flag"] {
        assert!(matches!(
            run_both_backends(&src, model).outcome,
            Outcome::TemporalViolated { ending: Ending::Prefix, .. }
        ));
    }
}

#[test]
fn integer_guards_intersect_more_than_4096_joint_profiles() {
    // 14 independent binary decisions would take 16,384 rows. With n
    // positive the first guard requires x0 == 0, ruling out the bad goal.
    let join = |f: fn(usize) -> String, sep: &str| (0..13).map(f).collect::<Vec<_>>().join(sep);
    let src = r#"
        struct State { n: Nat, FIELDS }
        impl State {
            action init() -> State { Self { n: 0, VALUES } }
            action next(self) -> State { self }
        }
        fn witness() -> Temporal {
            guarantees(fn(s: State) { true }, CONDITIONS && eventually(fn(s: State) { s.n > 0 && s.x0 == 0 }))
        }
        fn impossible() -> Temporal {
            guarantees(fn(s: State) { true }, CONDITIONS && eventually(fn(s: State) { s.n > 0 && s.x0 > 0 }))
        }
        model good { init=State::init; next=State::next; properties=[witness]; }
        model bad { ..good; properties=[impossible]; }
    "#
    .replace("FIELDS",&join(|i| format!("x{i}: Nat"),", "))
    .replace("VALUES",&join(|i| format!("x{i}: 0"),", "))
    .replace("CONDITIONS",&join(|i| format!("always(fn(s: State) {{ s.n == 0 || s.x{i} == 0 }})")," && "));
    assert_eq!(run_both_backends(&src, "good").outcome, Outcome::Ok);
    assert!(matches!(
        run_both_backends(&src, "bad").outcome,
        Outcome::TemporalViolated { ending: Ending::Prefix, .. }
    ));
}

#[test]
fn guarantees_only_requires_an_initial_witness_when_it_matters() {
    let src = r#"
        struct State { x: Int }
        impl State {
            action init() -> State { Self { x: 0 } }
            action next(self) -> State { self }
        }
        fn unknown() -> Temporal {
            guarantees(fn(s: State) { s.x * s.x == 2 }, fn(s: State) { false })
        }
        fn unreachable_witness() -> Temporal {
            guarantees(fn(s: State) { s.x > 100 }, fn(s: State) { false })
        }
        fn unused() -> Temporal {
            guarantees(fn(s: State) { s.x * s.x == 2 }, fn(s: State) { true })
        }
        model uncertain { init = State::init; next = State::next; properties = [unknown]; }
        model bad { ..uncertain; properties = [unreachable_witness]; }
        model ok { ..uncertain; properties = [unused]; }
    "#;
    let report = run_both_backends(src, "uncertain");
    assert!(
        matches!(report.outcome, Outcome::Error { ref message, .. } if message.contains("inconclusive"))
    );
    assert!(matches!(run_both_backends(src, "bad").outcome, Outcome::TemporalViolated { .. }));
    assert_eq!(run_both_backends(src, "ok").outcome, Outcome::Ok);
}

#[test]
fn guarantees_keeps_joint_truth_tables_for_large_hidden_products() {
    // 256 typed states times 32 hidden values, but only 32 observed rows.
    let src = r#"
        struct State { b: Bool, x: 0..=127 }
        impl State {
            action init() -> State { Self { b: false, x: 0 } }
            action stay(self) -> State { self }
        }
        fn env() -> Temporal { always(fn(s: State) { true }) }
        fn impossible() -> Temporal {
            forall_var h in 0..32 {
                guarantees(env(), always(fn(s: State){s.b == (h == 0)}) && eventually(fn(s: State){s.b != (h == 0)}))
            }
        }
        fn possible() -> Temporal {
            forall_var h in 0..32 {
                guarantees(env(), eventually(fn(s: State){s.b == (h == 0)}) && eventually(fn(s: State){s.b != (h == 0)}))
            }
        }
        fn contradiction() -> Temporal {
            forall_var h in 0..32 {
                guarantees(always(fn(s: State){s.b == (h == 0)}) && eventually(fn(s: State){s.b != (h == 0)}),
                    always(fn(s: State){false}))
            }
        }
        fn no_joint() -> Temporal {
            forall_var h in 0..32 {
                guarantees(env(), always(fn(s: State){!s.b}) && eventually(fn(s: State){s.b}))
            }
        }
        model bad { init=State::init; next=State::stay; properties=[impossible]; }
        model ok { ..bad; properties=[possible]; }
        model vacuous { ..bad; properties=[contradiction]; }
        model bad_visible { ..bad; properties=[no_joint]; }
    "#;
    for model in ["bad", "bad_visible"] {
        assert!(matches!(run_both_backends(src, model).outcome, Outcome::TemporalViolated { .. }));
    }
    for model in ["ok", "vacuous"] {
        assert_eq!(run_both_backends(src, model).outcome, Outcome::Ok);
    }
}
#[test]
fn integer_state_orders_share_bounds_and_exclusions() {
    // "holes" requires x == y == 4. Alternating excluded values can force
    // more than two rounds of propagation across two fields.
    // "branch" must discard the x < y alternative of != and try x > y.
    let src = r#"
        struct State { x: Int, y: Int, z: Int }
        impl State {
            action init() -> State { Self { x: 0, y: 0, z: 0 } }
            action next(self) -> State { self }
        }
        fn cycle() -> Temporal {
            guarantees(fn(s: State) { true }, always(fn(s: State) { s.x <= s.y }) &&
                always(fn(s: State) { s.y <= s.z }) && eventually(fn(s: State) { s.z < s.x }))
        }
        fn empty() -> Temporal {
            guarantees(fn(s: State) { s.x <= s.y } && fn(s: State) { s.y <= s.z } &&
                fn(s: State) { s.z < s.x }, fn(s: State) { false })
        }
        fn tied() -> Temporal {
            guarantees(fn(s: State) { true }, always(fn(s: State) { s.x == s.y }) &&
                eventually(fn(s: State) { s.x != s.y }))
        }
        fn holes() -> Temporal {
            guarantees(fn(s: State) { true }, eventually(fn(s: State) {
                s.x == s.y && s.x >= 0 && s.x <= 4 && s.x != 1 && s.x != 3 && s.y != 0 && s.y != 2
            }))
        }
        fn exhausted() -> Temporal {
            guarantees(fn(s: State) { true }, eventually(fn(s: State) {
                s.x == s.y && s.x >= 0 && s.x <= 3 && s.x != 1 && s.x != 3 && s.y != 0 && s.y != 2
            }))
        }
        fn branch() -> Temporal {
            guarantees(fn(s: State) { true }, always(fn(s: State) { s.x >= s.y }) &&
                eventually(fn(s: State) { s.x != s.y }))
        }
        model good { init=State::init; next=State::next; properties=[empty,holes,branch]; }
        model strict { ..good; properties=[cycle]; }
        model equal { ..good; properties=[tied]; }
        model capped { ..good; properties=[exhausted]; }
    "#;
    assert_eq!(run_both_backends(src, "good").outcome, Outcome::Ok);
    for model in ["strict", "equal", "capped"] {
        assert!(
            matches!(
                run_both_backends(src, model).outcome,
                Outcome::TemporalViolated { ending: Ending::Prefix, .. }
            ),
            "{model}"
        );
    }
}

#[test]
fn guarantees_integer_steps_preserve_changes_and_shared_endpoints() {
    let src = r#"
        struct State { x: Int }
        impl State {
            action init() -> State { Self { x: 0 } }
            action next(self) -> State { self }
        }
        fn one_way() -> Temporal {
            always(fn(s: State, t: State) { s.x == 0 && t.x == 1 }) &&
                always(eventually(fn(s: State, t: State) { s.x == 0 && t.x == 1 }))
        }
        fn empty() -> Temporal { guarantees(one_way(), fn(s: State) { false }) }
        fn impossible() -> Temporal { guarantees(fn(s: State) { true }, one_way()) }
        fn same() -> Temporal { guarantees(fn(s: State) { true },
            eventually(fn(s: State, t: State) { s.x == t.x })) }
        fn fixed() -> Temporal { guarantees(fn(s: State) { true },
            always(fn(s: State) { s.x == 0 }) && eventually(fn(s: State, t: State) { true })) }
        fn possible() -> Temporal { guarantees(fn(s: State) { true },
            always(fn(s: State) { s.x >= 0 }) &&
                always(eventually(fn(s: State, t: State) { s.x != t.x }))) }
        model good { init = State::init; next = State::next; properties = [empty,possible]; }
        model bad { ..good; properties = [impossible]; }
        model equal { ..good; properties = [same]; }
        model zero { ..good; properties = [fixed]; }
    "#;
    let spare = src.replace("x: Int", "x: Int, spare: Bool").replace("x: 0", "x: 0, spare: false");
    for spec in [src, spare.as_str()] {
        assert_eq!(run_both_backends(spec, "good").outcome, Outcome::Ok);
        assert!(matches!(
            run_both_backends(spec, "bad").outcome,
            Outcome::TemporalViolated { ending: Ending::Prefix, .. }
        ));
    }
    for model in ["equal", "zero"] {
        assert!(matches!(
            run_both_backends(src, model).outcome,
            Outcome::TemporalViolated { ending: Ending::Prefix, .. }
        ));
        // Keeping x fixed can still be a genuine step if spare changes.
        assert_eq!(run_both_backends(&spare, model).outcome, Outcome::Ok);
    }
}
#[test]
fn guarantees_remainder_guards_respect_sign_and_partial_periods() {
    // The reachable values are multiples of each divisor. A continuation
    // can still choose any typed state. The signed remainders of a and b
    // are {-1,0,-4} and {4,0,1}, respectively.
    let src = r#"
        struct State { x: Int, n: Nat, a: -6..=-4, b: 4..=6 }
        impl State {
            action init() -> State { Self { x: 0, n: 0, a: -5, b: 5 } }
            action next(self) -> State { self }
        }
        fn yes() -> Temporal { fn(s: State) { true } }
        fn no() -> Temporal { fn(s: State) { false } }
        fn invalid() -> Temporal { guarantees(yes(), eventually(fn(s: State) { s.x % 2 == 3 })) }
        fn empty() -> Temporal { guarantees(always(fn(s: State) { s.x % 2 == 3 }), no()) }
        fn vacuous() -> Temporal { guarantees(eventually(fn(s: State) { s.x % 2 == 3 }), no()) }
        fn odd() -> Temporal { guarantees(yes(), eventually(fn(s: State) { s.x % 2 == 1 })) }
        fn negative() -> Temporal { guarantees(yes(), eventually(fn(s: State) { -1 == s.x % 2 })) }
        fn nonnegative() -> Temporal { guarantees(yes(), eventually(fn(s: State) { 0 > s.n % 2 })) }
        fn present() -> Temporal { guarantees(yes(), eventually(fn(s: State) { !(-4 != s.a % 5) })) }
        fn absent() -> Temporal { guarantees(yes(), eventually(fn(s: State) { s.a % 5 == -2 })) }
        fn wrapped() -> Temporal { guarantees(yes(), eventually(fn(s: State) { s.b % 5 == 2 })) }
        model good { init=State::init; next=State::next; properties=[empty,vacuous,odd,negative,present]; }
        model bad { ..good; properties=[invalid]; }
        model nat { ..good; properties=[nonnegative]; }
        model left { ..good; properties=[absent]; }
        model right { ..good; properties=[wrapped]; }
    "#;
    let finite = src.replace("x: Int, n: Nat", "x: -2..=2, n: 0..=2");
    for spec in [src, finite.as_str()] {
        assert_eq!(run_both_backends(spec, "good").outcome, Outcome::Ok);
        for model in ["bad", "nat", "left", "right"] {
            assert!(
                matches!(
                    run_both_backends(spec, model).outcome,
                    Outcome::TemporalViolated { ending: Ending::Prefix, .. }
                ),
                "{model}"
            );
        }
    }
}

#[test]
fn guarantees_accepts_a_probe_only_after_every_finite_input_succeeds() {
    let src = r#"
        struct State { b: Bool }
        impl State {
            action init() -> State { Self { b: false } }
            action stay(self) -> State { self }
            action flip(self) -> State { Self { b: !self.b } }
        }
        fn env() -> Temporal { always(fn(s: State) { true }) }
        fn reject() -> Temporal { always(fn(s: State) { false }) }
        fn impossible() -> Temporal {
            eventually(fn(s: State) { s.b && !s.b && 1 / 0 == 0 })
        }
        // Equal pairs use the signed stutter value, never the step body.
        fn never_changes() -> Temporal {
            eventually(fn(s: State, t: State) { s.b == t.b && 1 / 0 == 0 })
        }
        fn bad_state() -> Temporal { guarantees(env(), impossible()) }
        fn bad_step() -> Temporal { guarantees(env(), never_changes()) }
        fn empty_state() -> Temporal { guarantees(impossible(), reject()) }
        fn empty_step() -> Temporal { guarantees(never_changes(), reject()) }
        fn move_off_graph() -> Temporal {
            guarantees(env(), eventually(fn(s: State, t: State) {
                s.b != t.b || 1 / 0 == 0
            }))
        }
        fn joint() -> Temporal {
            guarantees(env(), always(fn(s: State) { !s.b }) &&
                eventually(fn(s: State) { s.b || (s.b && 1 / 0 == 0) }))
        }
        fn demanded() -> Temporal {
            guarantees(env(), always(fn(s: State, t: State) { s.b || 1 / 0 == 0 }) &&
                eventually(fn(s: State) { true }))
        }
        model ok {
            init = State::init; next = State::stay;
            properties = [empty_state, empty_step, move_off_graph];
        }
        model bad1 { ..ok; properties = [bad_state]; }
        model bad2 { ..ok; properties = [bad_step]; }
        model bad3 { ..ok; properties = [joint]; }
        model error { ..ok; next = State::flip; properties = [demanded]; }
    "#;
    assert_eq!(run_both_backends(src, "ok").outcome, Outcome::Ok);
    for model in ["bad1", "bad2", "bad3"] {
        assert!(
            matches!(
                run_both_backends(src, model).outcome,
                Outcome::TemporalViolated { ending: Ending::Prefix, ref trace, .. } if trace.len() == 1
            ),
            "{model}"
        );
    }
    // An unsuccessful probe must not mask an error on the observed edge.
    assert!(matches!(
        run_both_backends(src, "error").outcome,
        Outcome::Error { ref message, .. } if message.contains("division by zero")
    ));
}

#[test]
fn guarantees_requires_evidence_for_both_prefix_verdicts() {
    let src = r#"
        struct State { x: Int }
        impl State {
            action init() -> State { Self { x: 0 } }
            action stay(self) -> State { self }
            action move_x(self) -> State { Self { x: 1 } }
        }
        fn env() -> Temporal { always(fn(s: State) { true }) }
        fn pending() -> Temporal { eventually(fn(s: State) { s.x * s.x == 2 }) }
        fn rhs() -> Temporal { guarantees(env(), pending()) }
        fn lhs() -> Temporal { guarantees(pending(), always(fn(s: State) { false })) }
        fn impossible_joint() -> Temporal {
            guarantees(env(), always(fn(s: State) { s.x == 0 }) &&
                eventually(fn(s: State) { s.x % 2 == 1 }))
        }
        fn later() -> Temporal {
            guarantees(env(), always(fn(s: State) { s.x == 0 }) && pending())
        }
        fn witnessed() -> Temporal {
            guarantees(env(), eventually(fn(s: State) { s.x * s.x == 0 }))
        }
        fn unused() -> Temporal { guarantees(pending(), env()) }
        model ok { init=State::init; next=State::stay; properties=[witnessed,unused]; }
        model need_f { ..ok; properties=[lhs]; }
        model need_g { ..ok; properties=[rhs]; }
        model joint { ..ok; properties=[impossible_joint]; }
        model fail { ..ok; next=State::move_x; properties=[later]; }
        model unfair { ..ok; fairness=[weakly_fair(State::move_x)]; properties=[rhs,lhs]; }
    "#;
    for model in ["ok", "unfair"] {
        assert_eq!(run_both_backends(src, model).outcome, Outcome::Ok);
    }
    for model in ["need_f", "need_g", "joint"] {
        assert!(
            matches!(run_both_backends(src, model).outcome, Outcome::Error { ref message, .. }
            if message.contains("inconclusive")),
            "{model}"
        );
    }
    assert!(matches!(run_both_backends(src, "fail").outcome,
        Outcome::TemporalViolated { ending: Ending::Prefix, ref trace, .. } if trace.len() == 2));
}

#[test]
fn guarantees_cannot_extend_a_prefix_beyond_checked_integer_limits() {
    let src = r#"
        struct State { x: Int, n: Nat }
        impl State {
            action init() -> State { Self { x: 0, n: 0 } }
            action next(self) -> State { self }
        }
        fn env() -> Temporal { always(fn(s: State) { true }) }
        fn overflow() -> Temporal {
            guarantees(env(), eventually(fn(s: State) { s.x > 9223372036854775807 }))
        }
        fn underflow() -> Temporal {
            guarantees(env(), eventually(fn(s: State) { s.x < -9223372036854775808 }))
        }
        fn empty_env() -> Temporal {
            guarantees(fn(s: State) { s.n > 9223372036854775807 }, fn(s: State) { false })
        }
        fn beyond() -> Temporal {
            guarantees(env(), eventually(fn(s: State, t: State) { t.x > 9223372036854775807 }))
        }
        fn endpoints() -> Temporal {
            guarantees(env(), eventually(fn(s: State) {
                s.x < -9223372036854775807 && s.n > 9223372036854775806
            }))
        }
        fn ordered() -> Temporal {
            guarantees(env(), eventually(fn(s: State) { s.x >= 9223372036854775807 && s.n > s.x }))
        }
        model ok { init=State::init; next=State::next; properties=[empty_env,endpoints]; }
        model above { ..ok; properties=[overflow]; }
        model below { ..ok; properties=[underflow]; }
        model edge { ..ok; properties=[beyond]; }
        model order { ..ok; properties=[ordered]; }
    "#;
    assert_eq!(run_both_backends(src, "ok").outcome, Outcome::Ok);
    for model in ["above", "below", "edge", "order"] {
        assert!(
            matches!(
                run_both_backends(src, model).outcome,
                Outcome::TemporalViolated { ending: Ending::Prefix, .. }
            ),
            "{model}"
        );
    }
}
