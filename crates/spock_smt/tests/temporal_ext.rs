//! Soundness, exactness, and shortest-counterexample tests for RFD0027 temporal operators
//! (`guarantees`, `forall_var`, `exists_var`, and `refines ... hiding ...`) in `spock_smt`.
//!
//! Every test runs against both `Solver::Native` and `Solver::Z3` (when `z3` is available).

use std::process::Command;
use std::time::Duration;

use spock_ir::{Domain, Program, Temporal, Type};
use spock_smt::{
    ProveOptions, ProveOutcome, Solver, SymbolicOptions, SymbolicOutcome, check_symbolic, prove,
};

fn solvers() -> Vec<Solver> {
    let mut out = vec![Solver::Native];
    if Command::new("z3").arg("--version").output().is_ok_and(|o| o.status.success()) {
        out.push(Solver::Z3);
    }
    out
}

fn load(src: &str) -> Program {
    load_model(src, None, false)
}

fn load_abstract(src: &str) -> Program {
    load_model(src, None, true)
}

fn load_model(src: &str, model: Option<&str>, abstract_consts: bool) -> Program {
    let res = if abstract_consts {
        spock_types::load_abstract("temporal_ext.spock", src, model)
    } else {
        spock_types::load_all("temporal_ext.spock", src, model)
    };
    let prog = res.unwrap_or_else(|e| panic!("failed to load spec:\n{src}\nerror: {e:?}"));
    prog.validate().unwrap_or_else(|e| panic!("IR validation failed: {e}"));
    prog
}

fn sym_opts(solver: Solver, depth: usize) -> SymbolicOptions {
    SymbolicOptions { solver, depth, timeout: Duration::from_secs(15), dump_smt: false }
}

fn prove_opts(solver: Solver) -> ProveOptions {
    ProveOptions {
        solver,
        timeout: Duration::from_secs(15),
        workers: 1,
        check_vacuity: true,
        dump_smt: false,
        no_cache: true,
        cache_dir: None,
        ..ProveOptions::default()
    }
}

// ============================================================================
// 1. Temporal::Guarantees(F, G)
// ============================================================================

#[test]
fn guarantees_env_breaks_before_sys_passes_bmc_and_prove() {
    // Environment invariant `s.x >= 0`; system invariant `s.y >= 0`.
    // In each step, `x` may drop below 0 (environment breaks), while `y` stays >= 0 for THAT
    // step and only breaks on the FOLLOWING step (after `env_ok` has become false).
    // By Abadi-Lamport `-+->` semantics, this MUST pass both BMC and inductive `prove`.
    let src = r#"
        struct State { x: Int, y: Int }
        impl State {
            action init() -> State { State { x: 0, y: 0 } }
            action next(self) -> State {
                any dx in {-1, 0, 1} {
                    State {
                        x: self.x + dx,
                        y: if self.x >= 0 { self.y + 1 } else { -1 },
                    }
                }
            }
            fn env_ok(self) -> Bool { self.x >= 0 }
            fn sys_ok(self) -> Bool { self.y >= 0 }
        }
        fn ag() -> Temporal {
            guarantees(always(State::env_ok), always(State::sys_ok))
        }
        model m {
            init = State::init;
            next = State::next;
            properties = [ag()];
            deadlock = false;
        }
    "#;
    let p = load(src);
    for solver in solvers() {
        let sym = check_symbolic(&p, &sym_opts(solver, 5));
        assert_eq!(sym.outcome, SymbolicOutcome::Ok, "[{solver:?}] expected Ok, got {sym:#?}");
        let pr = prove(&p, &prove_opts(solver));
        assert_eq!(pr.outcome, ProveOutcome::Proved, "[{solver:?}] expected Proved, got {pr:#?}");
    }
}

#[test]
fn guarantees_simultaneous_env_and_sys_break_fails_depth_1_and_prove() {
    // `guarantees_strict_vs_imp_witness` from TemporalOps.lean:
    // Both env (`x >= 0`) and sys (`y >= 0`) break simultaneously on step 0 -> 1.
    // Ordinary implication `F ==> G` would hold vacuously, but `guarantees(F, G)` MUST fail
    // at exact shortest counterexample depth 1 (trace length 2) and fail in `prove` with a CTI!
    let src = r#"
        struct State { x: Int, y: Int }
        impl State {
            action init() -> State { State { x: 0, y: 0 } }
            action next(self) -> State {
                any dx in {-1, 1} {
                    let nx = self.x + dx;
                    State {
                        x: nx,
                        y: if nx >= 0 { self.y + 1 } else { -1 },
                    }
                }
            }
            fn env_ok(self) -> Bool { self.x >= 0 }
            fn sys_ok(self) -> Bool { self.y >= 0 }
        }
        fn ag() -> Temporal {
            guarantees(always(State::env_ok), always(State::sys_ok))
        }
        model m {
            init = State::init;
            next = State::next;
            properties = [ag()];
            deadlock = false;
        }
    "#;
    let p = load(src);
    for solver in solvers() {
        let sym = check_symbolic(&p, &sym_opts(solver, 4));
        match &sym.outcome {
            SymbolicOutcome::PropertyViolated { trace, .. } => {
                assert_eq!(
                    trace.len(),
                    2,
                    "[{solver:?}] expected exact shortest counterexample depth 1 (2 states), got {trace:#?}"
                );
            }
            other => panic!("[{solver:?}] expected PropertyViolated at depth 1, got {other:#?}"),
        }
        let pr = prove(&p, &prove_opts(solver));
        assert!(
            matches!(pr.outcome, ProveOutcome::Failed { ref failures } if !failures.is_empty()),
            "[{solver:?}] expected Failed with CTI, got {pr:#?}"
        );
    }
}

#[test]
fn guarantees_sys_breaks_while_env_holds_finds_exact_shortest_depth() {
    // Environment stays valid throughout; system breaks at step 3 (`step: 0 -> 1 -> 2 -> 3`).
    let src = r#"
        struct State { step: Int, env_good: Bool, sys_good: Bool }
        impl State {
            action init() -> State { State { step: 0, env_good: true, sys_good: true } }
            action next(self) -> State {
                State {
                    step: self.step + 1,
                    env_good: true,
                    sys_good: self.step < 2,
                }
            }
        }
        fn ag() -> Temporal {
            guarantees(
                fn(s: State) { s.env_good } && always(fn(s: State, next: State) { next.env_good }),
                fn(s: State) { s.sys_good } && always(fn(s: State) { s.sys_good }),
            )
        }
        model m {
            init = State::init;
            next = State::next;
            properties = [ag()];
            deadlock = false;
        }
    "#;
    let p = load(src);
    for solver in solvers() {
        let sym_short = check_symbolic(&p, &sym_opts(solver, 2));
        assert_eq!(
            sym_short.outcome,
            SymbolicOutcome::Ok,
            "[{solver:?}] should pass up to depth 2, got {sym_short:#?}"
        );
        let sym = check_symbolic(&p, &sym_opts(solver, 5));
        match &sym.outcome {
            SymbolicOutcome::PropertyViolated { trace, .. } => {
                assert_eq!(
                    trace.len(),
                    4,
                    "[{solver:?}] expected exact shortest depth 3 (4 states), got {trace:#?}"
                );
            }
            other => panic!("[{solver:?}] expected PropertyViolated at depth 3, got {other:#?}"),
        }
        let pr = prove(&p, &prove_opts(solver));
        assert!(
            matches!(pr.outcome, ProveOutcome::Failed { .. }),
            "[{solver:?}] expected Failed in prove, got {pr:#?}"
        );
    }
}

#[test]
fn guarantees_depth_0_violation_when_init_env_satisfiable_even_if_false_at_s0() {
    // `InitE` (`!s.req`) is satisfiable over `State`, so `PrefExt F σ 0` is true, requiring
    // `InitM(s_0)` (`!s.ack`) at depth 0 even though `InitE(s_0)` is false on `s_0`.
    let src = r#"
        struct State { req: Bool, ack: Bool }
        impl State {
            action init() -> State { State { req: true, ack: true } }
            action next(self) -> State { self }
        }
        fn ag() -> Temporal {
            guarantees(fn(s: State) { !s.req }, fn(s: State) { !s.ack })
        }
        model m {
            init = State::init;
            next = State::next;
            properties = [ag()];
            deadlock = false;
        }
    "#;
    let p = load(src);
    for solver in solvers() {
        let sym = check_symbolic(&p, &sym_opts(solver, 2));
        match &sym.outcome {
            SymbolicOutcome::PropertyViolated { trace, .. } => {
                assert_eq!(
                    trace.len(),
                    1,
                    "[{solver:?}] expected depth 0 violation (1 state), got {trace:#?}"
                );
            }
            other => panic!("[{solver:?}] expected PropertyViolated at depth 0, got {other:#?}"),
        }
        let pr = prove(&p, &prove_opts(solver));
        assert!(
            matches!(pr.outcome, ProveOutcome::Failed { .. }),
            "[{solver:?}] expected Failed in prove, got {pr:#?}"
        );
    }
}

#[test]
fn guarantees_vacuous_when_init_env_unsatisfiable() {
    // When `InitE` is unsatisfiable (`false`), `PrefExt F σ 0` is false so `guarantees` holds
    // vacuously in both BMC and `prove`.
    let src = r#"
        struct State { x: Int }
        impl State {
            action init() -> State { State { x: 0 } }
            action next(self) -> State { State { x: self.x + 1 } }
        }
        fn ag() -> Temporal {
            guarantees(fn(s: State) { s.x < s.x }, fn(s: State) { s.x == 999 })
        }
        model m {
            init = State::init;
            next = State::next;
            properties = [ag()];
            deadlock = false;
        }
    "#;
    let p = load(src);
    for solver in solvers() {
        let sym = check_symbolic(&p, &sym_opts(solver, 3));
        assert_eq!(sym.outcome, SymbolicOutcome::Ok, "[{solver:?}] expected vacuous Ok");
        let pr = prove(&p, &prove_opts(solver));
        assert_eq!(pr.outcome, ProveOutcome::Proved, "[{solver:?}] expected vacuous Proved");
    }
}

#[test]
fn guarantees_handshake_step_contract_passes_and_mutation_fails() {
    let valid = r#"
        struct State { req: Bool, ack: Bool }
        impl State {
            action init() -> State { State { req: false, ack: false } }
            action env_req(self) -> State {
                State { req: true, ack: self.ack }
            }
            action sys_ack(self) -> State {
                require self.req;
                State { req: self.req, ack: true }
            }
            action next(self) -> State {
                any { self.env_req(), self.sys_ack() }
            }
            fn ack_implies_req(self) -> Bool { self.ack ==> self.req }
        }
        fn handshake_ag() -> Temporal {
            guarantees(
                fn(s: State) { !s.req } && always(fn(s: State, next: State) { !s.ack ==> next.req == s.req || next.req }),
                fn(s: State) { !s.ack } && always(fn(s: State, next: State) { next.ack ==> s.req }),
            )
        }
        model m {
            init = State::init;
            next = State::next;
            inductive = [State::ack_implies_req];
            properties = [handshake_ag()];
            deadlock = false;
        }
    "#;
    let p_valid = load(valid);
    for solver in solvers() {
        let sym = check_symbolic(&p_valid, &sym_opts(solver, 4));
        assert_eq!(sym.outcome, SymbolicOutcome::Ok, "[{solver:?}] valid handshake BMC failed");
        let pr = prove(&p_valid, &prove_opts(solver));
        assert_eq!(pr.outcome, ProveOutcome::Proved, "[{solver:?}] valid handshake prove failed");
    }

    // Drop `require self.req;` (and remove `inductive` so `guarantees` itself is what refutes it).
    let buggy =
        valid.replace("require self.req;", "").replace("inductive = [State::ack_implies_req];", "");
    let p_buggy = load(&buggy);
    for solver in solvers() {
        let sym = check_symbolic(&p_buggy, &sym_opts(solver, 4));
        match &sym.outcome {
            SymbolicOutcome::PropertyViolated { trace, .. } => {
                assert_eq!(trace.len(), 2, "[{solver:?}] expected depth-1 handshake violation");
            }
            other => panic!("[{solver:?}] expected PropertyViolated, got {other:#?}"),
        }
        let pr = prove(&p_buggy, &prove_opts(solver));
        assert!(
            matches!(pr.outcome, ProveOutcome::Failed { .. }),
            "[{solver:?}] buggy handshake must fail prove, got {pr:#?}"
        );
    }
}

#[test]
fn guarantees_init_env_unreachable_from_model_init_still_checks_init_m_only() {
    // `InitE` (`s.x == 1`) is satisfiable over `State` (so `InitM(s_0)` MUST hold),
    // but `M.init` only produces `x == 0`, so `env_ok_0` is ALWAYS false on reachable traces,
    // meaning `StepM` (`false`) holds vacuously at every step `k >= 1`!
    let src = r#"
        struct State { x: Int, ok: Bool }
        impl State {
            action init() -> State { State { x: 0, ok: true } }
            action next(self) -> State { State { x: self.x + 1, ok: false } }
        }
        fn ag() -> Temporal {
            guarantees(
                fn(s: State) { s.x == 1 },
                fn(s: State) { s.ok } && always(fn(s: State, next: State) { next.ok }),
            )
        }
        model m {
            init = State::init;
            next = State::next;
            properties = [ag()];
            deadlock = false;
        }
    "#;
    let p = load(src);
    for solver in solvers() {
        let sym = check_symbolic(&p, &sym_opts(solver, 3));
        assert_eq!(sym.outcome, SymbolicOutcome::Ok, "[{solver:?}] expected Ok, got {sym:#?}");
        let pr = prove(&p, &prove_opts(solver));
        assert_eq!(pr.outcome, ProveOutcome::Proved, "[{solver:?}] expected Proved, got {pr:#?}");
    }
}

#[test]
fn guarantees_mutual_composition_pair_passes_bmc_and_prove() {
    // Abadi-Lamport mutual assume-guarantee pair: both `guarantees(A, B)` and `guarantees(B, A)`
    // in one model, each relying on the other's previous-step invariant!
    let src = r#"
        struct State { a: Int, b: Int }
        impl State {
            action init() -> State { State { a: 0, b: 0 } }
            action next(self) -> State {
                State {
                    a: if self.b >= 0 { self.a + 1 } else { -1 },
                    b: if self.a >= 0 { self.b + 1 } else { -1 },
                }
            }
            fn a_ok(self) -> Bool { self.a >= 0 }
            fn b_ok(self) -> Bool { self.b >= 0 }
        }
        fn ab() -> Temporal { guarantees(always(State::a_ok), always(State::b_ok)) }
        fn ba() -> Temporal { guarantees(always(State::b_ok), always(State::a_ok)) }
        model m {
            init = State::init;
            next = State::next;
            properties = [ab(), ba()];
            deadlock = false;
        }
    "#;
    let p = load(src);
    for solver in solvers() {
        let sym = check_symbolic(&p, &sym_opts(solver, 5));
        assert_eq!(sym.outcome, SymbolicOutcome::Ok, "[{solver:?}] mutual AG BMC failed");
        let pr = prove(&p, &prove_opts(solver));
        assert_eq!(pr.outcome, ProveOutcome::Proved, "[{solver:?}] mutual AG prove failed");
    }
}

#[test]
fn guarantees_liveness_returns_clean_encode_error() {
    let src_lhs = r#"
        struct State { x: Int }
        impl State {
            action init() -> State { State { x: 0 } }
            action next(self) -> State { State { x: self.x + 1 } }
        }
        fn bad_ag() -> Temporal {
            guarantees(eventually(fn(s: State) { s.x == 1 }), always(fn(s: State) { s.x >= 0 }))
        }
        model m {
            init = State::init;
            next = State::next;
            properties = [bad_ag()];
            deadlock = false;
        }
    "#;
    let src_rhs = src_lhs.replace(
        "guarantees(eventually(fn(s: State) { s.x == 1 }), always(fn(s: State) { s.x >= 0 }))",
        "guarantees(always(fn(s: State) { s.x >= 0 }), eventually(fn(s: State) { s.x == 1 }))",
    );
    for src in [src_lhs, src_rhs.as_str()] {
        let p = load(src);
        for solver in solvers() {
            let sym = check_symbolic(&p, &sym_opts(solver, 3));
            assert!(
                matches!(sym.outcome, SymbolicOutcome::Error { .. }),
                "[{solver:?}] liveness guarantees must return Error in BMC, got {sym:#?}"
            );
            let pr = prove(&p, &prove_opts(solver));
            assert!(
                matches!(pr.outcome, ProveOutcome::Error { .. }),
                "[{solver:?}] liveness guarantees must return Error in prove, got {pr:#?}"
            );
        }
    }
}

// ============================================================================
// 2. Temporal::ForallVar
// ============================================================================

#[test]
fn forall_var_finite_domain_pass_and_exact_shortest_fail() {
    let valid = r#"
        struct State { n: 0..=3 }
        impl State {
            action init() -> State { State { n: 0 } }
            action next(self) -> State {
                if self.n < 3 { State { n: self.n + 1 } } else { self }
            }
        }
        fn prop() -> Temporal {
            forall_var x: 0..=3 {
                fn(s: State) { s.n <= x }
                    && always(fn(s: State) { s.n + x <= 6 })
                    && always(fn(s: State, next: State) { (after(x) >= x) ==> (next.n + after(x) >= s.n + x) })
            }
        }
        model m {
            init = State::init;
            next = State::next;
            properties = [prop()];
            deadlock = false;
        }
    "#;
    let p_valid = load(valid);
    for solver in solvers() {
        let sym = check_symbolic(&p_valid, &sym_opts(solver, 4));
        assert_eq!(sym.outcome, SymbolicOutcome::Ok, "[{solver:?}] expected Ok, got {sym:#?}");
        let pr = prove(&p_valid, &prove_opts(solver));
        assert_eq!(pr.outcome, ProveOutcome::Proved, "[{solver:?}] expected Proved, got {pr:#?}");
    }

    // Violates `s.n != x || s.n < 2` at exact depth 2 (`n = 0 -> 1 -> 2` with witness `x = 2`).
    let buggy = r#"
        struct State { n: 0..=3 }
        impl State {
            action init() -> State { State { n: 0 } }
            action next(self) -> State {
                if self.n < 3 { State { n: self.n + 1 } } else { self }
            }
        }
        fn prop() -> Temporal {
            forall_var x: 0..=3 {
                always(fn(s: State) { s.n != x || s.n < 2 })
            }
        }
        model m {
            init = State::init;
            next = State::next;
            properties = [prop()];
            deadlock = false;
        }
    "#;
    let p_buggy = load(buggy);
    for solver in solvers() {
        let sym = check_symbolic(&p_buggy, &sym_opts(solver, 4));
        match &sym.outcome {
            SymbolicOutcome::PropertyViolated { trace, .. } => {
                assert_eq!(
                    trace.len(),
                    3,
                    "[{solver:?}] expected exact shortest depth 2 (3 states), got {trace:#?}"
                );
            }
            other => panic!("[{solver:?}] expected PropertyViolated at depth 2, got {other:#?}"),
        }
        let pr = prove(&p_buggy, &prove_opts(solver));
        assert!(
            matches!(pr.outcome, ProveOutcome::Failed { .. }),
            "[{solver:?}] expected Failed in prove, got {pr:#?}"
        );
    }
}

#[test]
fn forall_var_visible_stutter_hidden_change_caught_in_bmc_and_prove() {
    // Adversarial hidden change during visible stutter: `(s_0, false) -> (s_0, true)` violates
    // `always(fn(s, next) { next.n > s.n })` even though every `State::next` transition strictly
    // increments `n`! Matches `forallVar_iff_product` in TemporalOps.lean.
    let buggy = r#"
        struct State { n: Int }
        impl State {
            action init() -> State { State { n: 0 } }
            action next(self) -> State { State { n: self.n + 1 } }
        }
        fn prop() -> Temporal {
            forall_var x: Bool {
                always(fn(s: State, next: State) { next.n > s.n })
            }
        }
        model m {
            init = State::init;
            next = State::next;
            properties = [prop()];
            deadlock = false;
        }
    "#;
    let p_buggy = load(buggy);
    for solver in solvers() {
        let sym = check_symbolic(&p_buggy, &sym_opts(solver, 3));
        match &sym.outcome {
            SymbolicOutcome::PropertyViolated { trace, .. } => {
                assert_eq!(
                    trace.len(),
                    2,
                    "[{solver:?}] expected depth-1 visible-stutter counterexample, got {trace:#?}"
                );
                assert_eq!(
                    trace[0].fields, trace[1].fields,
                    "[{solver:?}] visible stutter trace must repeat s_0"
                );
            }
            other => panic!("[{solver:?}] expected PropertyViolated, got {other:#?}"),
        }
        let pr = prove(&p_buggy, &prove_opts(solver));
        assert!(
            matches!(pr.outcome, ProveOutcome::Failed { .. }),
            "[{solver:?}] visible-stutter violation must fail prove, got {pr:#?}"
        );
    }

    // Allowing `next.n >= s.n` makes visible stutters valid too.
    let valid = buggy.replace("next.n > s.n", "next.n >= s.n");
    let p_valid = load(&valid);
    for solver in solvers() {
        let sym = check_symbolic(&p_valid, &sym_opts(solver, 3));
        assert_eq!(sym.outcome, SymbolicOutcome::Ok, "[{solver:?}] expected Ok");
        let pr = prove(&p_valid, &prove_opts(solver));
        assert_eq!(pr.outcome, ProveOutcome::Proved, "[{solver:?}] expected Proved");
    }
}

#[test]
fn forall_var_unbounded_nat_int_and_adt_domains() {
    // 1. Symbolic unbounded `Set<Nat>` and `Set<Int>` via abstract constants, plus direct
    //    `Domain::Type(Nat)` / `Domain::Type(Int)` in `spock_ir`.
    let nat_set_spec = r#"
        const START: Nat;
        const XS: Set<Nat>;
        struct State { n: Nat }
        impl State {
            action init() -> State { State { n: START } }
            action next(self) -> State { State { n: self.n + 1 } }
        }
        fn prop() -> Temporal {
            forall_var x in XS {
                always(fn(s: State) { s.n + x >= s.n })
                    && always(fn(s: State, next: State) { (after(x) >= x) ==> (next.n + after(x) >= s.n + x) })
            }
        }
        model m {
            init = State::init;
            next = State::next;
            properties = [prop()];
            deadlock = false;
        }
    "#;
    let p_nat_set = load_abstract(nat_set_spec);
    for solver in solvers() {
        let sym = check_symbolic(&p_nat_set, &sym_opts(solver, 3));
        assert_eq!(sym.outcome, SymbolicOutcome::Ok, "[{solver:?}] Set<Nat> forall_var BMC failed");
        let pr = prove(&p_nat_set, &prove_opts(solver));
        assert_eq!(
            pr.outcome,
            ProveOutcome::Proved,
            "[{solver:?}] Set<Nat> forall_var prove failed"
        );
    }

    // Rewrite `Domain::Set(XS)` -> `Domain::Type(Nat)` directly in IR to test unbounded
    // `Domain::Type(Nat)` with `typeok(x)` (`x >= 0`), and then mutate `Nat` -> `Int`!
    let mut p_nat_ty = p_nat_set.clone();
    let nat_ty = p_nat_ty
        .tys
        .iter()
        .position(|t| matches!(t, Type::Nat))
        .map(|i| spock_ir::Ty(i as u32))
        .expect("Nat type present");
    if let Temporal::ForallVar { domain, .. } = &mut p_nat_ty.model.properties[0].formula {
        *domain = Domain::Type(nat_ty);
    } else {
        panic!("expected ForallVar");
    }
    for solver in solvers() {
        let sym = check_symbolic(&p_nat_ty, &sym_opts(solver, 3));
        assert_eq!(
            sym.outcome,
            SymbolicOutcome::Ok,
            "[{solver:?}] Type(Nat) forall_var BMC failed"
        );
        let pr = prove(&p_nat_ty, &prove_opts(solver));
        assert_eq!(
            pr.outcome,
            ProveOutcome::Proved,
            "[{solver:?}] Type(Nat) forall_var prove failed"
        );
    }

    // Mutation control: `const XS: Set<Int>` allows negative `x` (e.g., `x = -1`), failing at
    // depth 0 in BMC and failing in `prove`!
    let int_set_spec = nat_set_spec.replace("const XS: Set<Nat>;", "const XS: Set<Int>;");
    let p_int_set = load_abstract(&int_set_spec);
    for solver in solvers() {
        let sym = check_symbolic(&p_int_set, &sym_opts(solver, 3));
        match &sym.outcome {
            SymbolicOutcome::PropertyViolated { trace, .. } => {
                assert_eq!(
                    trace.len(),
                    1,
                    "[{solver:?}] Int mutation must violate at depth 0, got {trace:#?}"
                );
            }
            other => panic!("[{solver:?}] expected PropertyViolated at depth 0, got {other:#?}"),
        }
        let pr = prove(&p_int_set, &prove_opts(solver));
        assert!(
            matches!(pr.outcome, ProveOutcome::Failed { .. }),
            "[{solver:?}] Int mutation must fail prove, got {pr:#?}"
        );
    }

    // Unbounded ADT domain containing `Nat` (`typeok` must enforce `k >= 0` inside `Ping(k)`).
    let adt_spec = r#"
        type Msg = | Ping(Nat) | Pong(Bool)
        const MSGS: Set<Msg>;
        struct State { n: Int }
        impl State {
            action init() -> State { State { n: 0 } }
            action next(self) -> State { State { n: self.n + 1 } }
        }
        fn prop() -> Temporal {
            forall_var m in MSGS {
                always(fn(s: State) {
                    match m {
                        Msg::Ping(k) => s.n + k >= s.n,
                        Msg::Pong(_) => s.n >= 0,
                    }
                })
            }
        }
        model m {
            init = State::init;
            next = State::next;
            properties = [prop()];
            deadlock = false;
        }
    "#;
    let p_adt = load_abstract(adt_spec);
    for solver in solvers() {
        let sym = check_symbolic(&p_adt, &sym_opts(solver, 3));
        assert_eq!(sym.outcome, SymbolicOutcome::Ok, "[{solver:?}] ADT forall_var BMC failed");
        let pr = prove(&p_adt, &prove_opts(solver));
        assert_eq!(pr.outcome, ProveOutcome::Proved, "[{solver:?}] ADT forall_var prove failed");
    }
}

#[test]
fn forall_var_liveness_returns_clean_encode_error() {
    let src = r#"
        struct State { flag: Bool }
        impl State {
            action init() -> State { State { flag: false } }
            action next(self) -> State { State { flag: !self.flag } }
        }
        fn prop() -> Temporal {
            forall_var x: Bool { eventually(fn(s: State) { s.flag == x }) }
        }
        model m {
            init = State::init;
            next = State::next;
            properties = [prop()];
            deadlock = false;
        }
    "#;
    let p = load(src);
    for solver in solvers() {
        let sym = check_symbolic(&p, &sym_opts(solver, 2));
        assert!(
            matches!(sym.outcome, SymbolicOutcome::Error { .. }),
            "[{solver:?}] liveness forall_var must return Error in BMC, got {sym:#?}"
        );
        let pr = prove(&p, &prove_opts(solver));
        assert!(
            matches!(pr.outcome, ProveOutcome::Error { .. }),
            "[{solver:?}] liveness forall_var must return Error in prove, got {pr:#?}"
        );
    }
}

// ============================================================================
// 3. Temporal::ExistsVar & `refines ... hiding ...`
// ============================================================================

#[test]
fn exists_var_history_variable_passes_bmc_and_refuses_prove() {
    // Hidden history variable `even: Bool` records parity of `n`, tracking `n % 2 == 0`
    // without modifying `State`.
    let src = r#"
        struct State { n: Int }
        impl State {
            action init() -> State { State { n: 0 } }
            action next(self) -> State {
                any step in {1, 2} { State { n: self.n + step } }
            }
        }
        fn prop() -> Temporal {
            exists_var even: Bool {
                fn(s: State) { s.n == 0 && even }
                    && always(fn(s: State, next: State) {
                        (next.n == s.n + 1 && after(even) == !even)
                            || (next.n == s.n + 2 && after(even) == even)
                    })
                    && always(fn(s: State) { (s.n % 2 == 0) == even })
            }
        }
        model m {
            init = State::init;
            next = State::next;
            properties = [prop()];
            deadlock = false;
        }
    "#;
    let p = load(src);
    for solver in solvers() {
        let sym = check_symbolic(&p, &sym_opts(solver, 5));
        assert_eq!(sym.outcome, SymbolicOutcome::Ok, "[{solver:?}] history exists_var BMC failed");
        // Unbounded `prove` MUST cleanly refuse `exists_var` (never falsely return Proved!).
        let pr = prove(&p, &prove_opts(solver));
        assert!(
            matches!(pr.outcome, ProveOutcome::Error { .. }),
            "[{solver:?}] prove MUST refuse exists_var with Error, got {pr:#?}"
        );
    }
}

#[test]
fn exists_var_prophecy_variable_passes_and_bug_fails_at_exact_depth_2() {
    // Exact `prophecy_existsVar_witness` from TemporalOps.lean:
    // Concrete state transitions `None -> Some(b)` nondeterministically and stays fixed.
    // Hidden prophecy variable `guess: Bool` guesses `b` at step 0 and keeps `after(guess) == guess`.
    let valid = r#"
        struct State { out: Option<Bool> }
        impl State {
            action init() -> State { State { out: None } }
            action choose_val(self) -> State {
                require self.out == None;
                any b: Bool { State { out: Some(b) } }
            }
            action stay(self) -> State {
                require self.out != None;
                self
            }
            action next(self) -> State { any { self.choose_val(), self.stay() } }
        }
        fn prophecy_prop() -> Temporal {
            exists_var guess: Bool {
                fn(s: State) { s.out == None }
                    && always(fn(s: State, next: State) {
                        (s.out == None && next.out == Some(guess) && after(guess) == guess)
                            || (next.out == s.out && after(guess) == guess)
                    })
            }
        }
        model m {
            init = State::init;
            next = State::next;
            properties = [prophecy_prop()];
            deadlock = false;
        }
    "#;
    let p_valid = load(valid);
    for solver in solvers() {
        let sym = check_symbolic(&p_valid, &sym_opts(solver, 4));
        assert_eq!(sym.outcome, SymbolicOutcome::Ok, "[{solver:?}] prophecy BMC failed");
        let pr = prove(&p_valid, &prove_opts(solver));
        assert!(
            matches!(pr.outcome, ProveOutcome::Error { .. }),
            "[{solver:?}] prove MUST refuse prophecy exists_var, got {pr:#?}"
        );
    }

    // Buggy version: after choosing `Some(b)` at step 1, allows flipping `Some(b) -> Some(!b)` at
    // step 2. Belief set is `{false, true}` at depth 0, `{b}` at depth 1, and EMPTY at depth 2!
    let buggy = r#"
        struct State { out: Option<Bool> }
        impl State {
            action init() -> State { State { out: None } }
            action choose_val(self) -> State {
                require self.out == None;
                any b: Bool { State { out: Some(b) } }
            }
            action flip(self) -> State {
                match self.out {
                    Some(b) => State { out: Some(!b) },
                    None => self,
                }
            }
            action next(self) -> State { any { self.choose_val(), self.flip() } }
        }
        fn prophecy_prop() -> Temporal {
            exists_var guess: Bool {
                fn(s: State) { s.out == None }
                    && always(fn(s: State, next: State) {
                        (s.out == None && next.out == Some(guess) && after(guess) == guess)
                            || (next.out == s.out && after(guess) == guess)
                    })
            }
        }
        model m {
            init = State::init;
            next = State::next;
            properties = [prophecy_prop()];
            deadlock = false;
        }
    "#;
    let p_buggy = load(buggy);
    for solver in solvers() {
        let sym_d1 = check_symbolic(&p_buggy, &sym_opts(solver, 1));
        assert_eq!(
            sym_d1.outcome,
            SymbolicOutcome::Ok,
            "[{solver:?}] buggy prophecy should still hold at depth 1"
        );
        let sym = check_symbolic(&p_buggy, &sym_opts(solver, 4));
        match &sym.outcome {
            SymbolicOutcome::PropertyViolated { trace, .. } => {
                assert_eq!(
                    trace.len(),
                    3,
                    "[{solver:?}] expected exact shortest depth 2 (3 states), got {trace:#?}"
                );
            }
            other => panic!("[{solver:?}] expected PropertyViolated at depth 2, got {other:#?}"),
        }
    }
}

#[test]
fn exists_var_stuttering_variable_requires_stutter_reach_closure() {
    // Concrete spec jumps `v: 0 -> 2` in a SINGLE step, while hidden spec requires two steps:
    // `(v=0, h=0) -> (v=0, h=1) -> (v=2, h=1)`. Exact `StutterReach` closure on `B_0` closes
    // `{0}` to `{0, 1}`, allowing the visible step `0 -> 2` to succeed!
    let src = r#"
        struct State { v: 0..=2 }
        impl State {
            action init() -> State { State { v: 0 } }
            action next(self) -> State {
                if self.v == 0 { State { v: 2 } } else { self }
            }
        }
        fn stutter_prop() -> Temporal {
            exists_var h: 0..=1 {
                fn(s: State) { s.v == 0 && h == 0 }
                    && always(fn(s: State, next: State) {
                        (s.v == 0 && next.v == 0 && h == 0 && after(h) == 1)
                            || (s.v == 0 && next.v == 2 && h == 1 && after(h) == 1)
                            || (next.v == s.v && after(h) == h)
                    })
            }
        }
        model m {
            init = State::init;
            next = State::next;
            properties = [stutter_prop()];
            deadlock = false;
        }
    "#;
    let p = load(src);
    for solver in solvers() {
        let sym = check_symbolic(&p, &sym_opts(solver, 3));
        assert_eq!(
            sym.outcome,
            SymbolicOutcome::Ok,
            "[{solver:?}] stuttering-variable exists_var must pass via StutterReach closure, got {sym:#?}"
        );
    }
}

#[test]
fn exists_var_refines_hiding_passes_and_buggy_fails_at_exact_depth() {
    // End-to-end test of RFD0027 `refines = [abs_main via State::as_abs hiding guess: Val]`
    // with a prophecy variable!
    let valid = r#"
        type Val;
        struct AbsState { out: Option<Val>, prophecy: Val }
        impl AbsState {
            action init() -> AbsState {
                any g: Val { AbsState { out: None, prophecy: g } }
            }
            action commit(self) -> AbsState {
                require self.out == None;
                AbsState { out: Some(self.prophecy), prophecy: self.prophecy }
            }
            action next(self) -> AbsState { self.commit() }
        }
        spec abs_main {
            init = AbsState::init;
            next = AbsState::next;
        }

        struct State { out: Option<Val> }
        impl State {
            action init() -> State { State { out: None } }
            action commit(self) -> State {
                require self.out == None;
                any v: Val { State { out: Some(v) } }
            }
            action idle(self) -> State {
                require self.out != None;
                self
            }
            action next(self) -> State { any { self.commit(), self.idle() } }
            fn as_abs(self, guess: Val) -> AbsState {
                AbsState { out: self.out, prophecy: guess }
            }
        }

        model m {
            type Val = {v1, v2, v3};
            init = State::init;
            next = State::next;
            refines = [abs_main via State::as_abs hiding guess: Val];
            deadlock = false;
        }
    "#;
    let p_valid = load(valid);
    for solver in solvers() {
        let sym = check_symbolic(&p_valid, &sym_opts(solver, 4));
        assert_eq!(
            sym.outcome,
            SymbolicOutcome::Ok,
            "[{solver:?}] valid refines-hiding prophecy must pass BMC, got {sym:#?}"
        );
        let pr = prove(&p_valid, &prove_opts(solver));
        assert!(
            matches!(pr.outcome, ProveOutcome::Error { .. }),
            "[{solver:?}] prove must refuse refines-hiding (exists_var), got {pr:#?}"
        );
    }

    // Buggy concrete spec: allows overwriting `out` with a different value after committing!
    let buggy = valid.replace(
        "action idle(self) -> State {\n                require self.out != None;\n                self\n            }",
        "action idle(self) -> State {\n                require self.out != None;\n                any v: Val { State { out: Some(v) } }\n            }",
    );
    let p_buggy = load(&buggy);
    for solver in solvers() {
        let sym = check_symbolic(&p_buggy, &sym_opts(solver, 4));
        match &sym.outcome {
            SymbolicOutcome::PropertyViolated { trace, .. } => {
                assert_eq!(
                    trace.len(),
                    3,
                    "[{solver:?}] expected exact shortest depth 2 (3 states), got {trace:#?}"
                );
            }
            other => panic!("[{solver:?}] expected PropertyViolated at depth 2, got {other:#?}"),
        }
    }
}

#[test]
fn exists_var_multi_binder_and_refusals() {
    // Multi-binder `exists_var a: Bool, b: 0..=1 { ... }` (product size 4).
    let multi = r#"
        struct State { x: 0..=1, y: Bool }
        impl State {
            action init() -> State { State { x: 0, y: false } }
            action next(self) -> State {
                State { x: 1 - self.x, y: !self.y }
            }
        }
        fn prop() -> Temporal {
            exists_var a: Bool, b: 0..=1 {
                fn(s: State) { a == s.y && b == s.x }
                    && always(fn(s: State, next: State) { after(a) == next.y && after(b) == next.x })
            }
        }
        model m {
            init = State::init;
            next = State::next;
            properties = [prop()];
            deadlock = false;
        }
    "#;
    let p_multi = load(multi);
    for solver in solvers() {
        let sym = check_symbolic(&p_multi, &sym_opts(solver, 4));
        assert_eq!(sym.outcome, SymbolicOutcome::Ok, "[{solver:?}] multi-binder exists_var failed");
    }

    // Unbounded domain (`const HS: Set<Int>`), domain exceeding limit (`0..=50`), and liveness
    // inside `exists_var` MUST all return clean `Error` in both BMC and `prove`.
    let unbounded = r#"
        const HS: Set<Int>;
        struct State { x: Int }
        impl State {
            action init() -> State { State { x: 0 } }
            action next(self) -> State { State { x: self.x + 1 } }
        }
        fn prop() -> Temporal {
            exists_var h in HS { always(fn(s: State) { s.x == h }) }
        }
        model m {
            init = State::init;
            next = State::next;
            properties = [prop()];
            deadlock = false;
        }
    "#;
    let too_large = r#"
        struct State { x: Int }
        impl State {
            action init() -> State { State { x: 0 } }
            action next(self) -> State { State { x: self.x + 1 } }
        }
        fn prop() -> Temporal {
            exists_var h: 0..=50 { always(fn(s: State) { s.x == h }) }
        }
        model m {
            init = State::init;
            next = State::next;
            properties = [prop()];
            deadlock = false;
        }
    "#;
    let liveness = r#"
        struct State { x: Int }
        impl State {
            action init() -> State { State { x: 0 } }
            action next(self) -> State { State { x: self.x + 1 } }
        }
        fn prop() -> Temporal {
            exists_var h: 0..=2 { eventually(fn(s: State) { s.x == h }) }
        }
        model m {
            init = State::init;
            next = State::next;
            properties = [prop()];
            deadlock = false;
        }
    "#;

    for (label, p) in [
        ("unbounded", load_abstract(unbounded)),
        ("too_large", load(too_large)),
        ("liveness", load(liveness)),
    ] {
        for solver in solvers() {
            let sym = check_symbolic(&p, &sym_opts(solver, 2));
            assert!(
                matches!(sym.outcome, SymbolicOutcome::Error { .. }),
                "[{solver:?} / {label}] expected Error in BMC, got {sym:#?}"
            );
            let pr = prove(&p, &prove_opts(solver));
            assert!(
                matches!(pr.outcome, ProveOutcome::Error { .. }),
                "[{solver:?} / {label}] expected Error in prove, got {pr:#?}"
            );
        }
    }
}

#[test]
fn exists_var_set_literal_and_empty_domain_and_fair_refines_refusal() {
    // Set literal domain `exists_var x in {10, 20}` passes in BMC.
    let set_lit = r#"
        struct State { v: Int }
        impl State {
            action init() -> State { State { v: 10 } }
            action next(self) -> State { State { v: if self.v == 10 { 20 } else { 10 } } }
        }
        fn prop() -> Temporal {
            exists_var x in {10, 20} { always(fn(s: State) { s.v == x }) }
        }
        model m {
            init = State::init;
            next = State::next;
            properties = [prop()];
            deadlock = false;
        }
    "#;
    let p_lit = load(set_lit);
    for solver in solvers() {
        let sym = check_symbolic(&p_lit, &sym_opts(solver, 4));
        assert_eq!(sym.outcome, SymbolicOutcome::Ok, "[{solver:?}] set-literal exists_var failed");
    }

    // Empty domain `exists_var x in 1..0` fails at depth 0 (`trace.len() == 1`).
    let empty_ev = r#"
        struct State { v: Int }
        impl State {
            action init() -> State { State { v: 0 } }
            action next(self) -> State { self }
        }
        fn prop() -> Temporal {
            exists_var x in 1..=0 { always(fn(s: State) { s.v == x }) }
        }
        model m {
            init = State::init;
            next = State::next;
            properties = [prop()];
            deadlock = false;
        }
    "#;
    let p_empty_ev = load(empty_ev);
    for solver in solvers() {
        let sym = check_symbolic(&p_empty_ev, &sym_opts(solver, 2));
        match &sym.outcome {
            SymbolicOutcome::PropertyViolated { trace, .. } => {
                assert_eq!(trace.len(), 1, "[{solver:?}] empty exists_var must fail at depth 0");
            }
            other => panic!("[{solver:?}] expected PropertyViolated at depth 0, got {other:#?}"),
        }
    }

    // Empty domain `forall_var x in 1..=0` passes vacuously in both BMC and `prove`.
    let empty_fv = empty_ev.replace("exists_var", "forall_var").replace("s.v == x", "false");
    let p_empty_fv = load(&empty_fv);
    for solver in solvers() {
        let sym = check_symbolic(&p_empty_fv, &sym_opts(solver, 2));
        assert_eq!(sym.outcome, SymbolicOutcome::Ok, "[{solver:?}] empty forall_var must pass BMC");
        let pr = prove(&p_empty_fv, &prove_opts(solver));
        assert_eq!(
            pr.outcome,
            ProveOutcome::Proved,
            "[{solver:?}] empty forall_var must prove vacuously"
        );
    }

    // `refines ... hiding ...` when the abstract spec declares fairness lowers to `exists_var`
    // containing liveness, so SMT MUST refuse it cleanly (never falsely pass!).
    let fair_refines = r#"
        struct AbsState { x: 0..=1, h: Bool }
        impl AbsState {
            action init() -> AbsState { AbsState { x: 0, h: false } }
            action next(self) -> AbsState { AbsState { x: 1 - self.x, h: !self.h } }
        }
        spec abs_fair {
            init = AbsState::init;
            next = AbsState::next;
            fairness = [weakly_fair(AbsState::next)];
        }
        struct State { x: 0..=1 }
        impl State {
            action init() -> State { State { x: 0 } }
            action next(self) -> State { State { x: 1 - self.x } }
            fn as_abs(self, h: Bool) -> AbsState { AbsState { x: self.x, h: h } }
        }
        model m {
            init = State::init;
            next = State::next;
            refines = [abs_fair via State::as_abs hiding h: Bool];
            deadlock = false;
        }
    "#;
    let p_fair = load(fair_refines);
    for solver in solvers() {
        let sym = check_symbolic(&p_fair, &sym_opts(solver, 2));
        assert!(
            matches!(sym.outcome, SymbolicOutcome::Error { .. }),
            "[{solver:?}] fair refines-hiding must return Error in BMC, got {sym:#?}"
        );
        let pr = prove(&p_fair, &prove_opts(solver));
        assert!(
            matches!(pr.outcome, ProveOutcome::Error { .. }),
            "[{solver:?}] fair refines-hiding must return Error in prove, got {pr:#?}"
        );
    }
}

#[test]
fn bounded_temporal_failures_need_fair_continuations() {
    let src = r#"
        struct State { x: Int }
        impl State {
            action init() -> State { Self { x: 0 } }
            action parked() -> State { Self { x: 1 } }
            action next(self) -> State { Self { x: 1 } }
            action ack(self) -> State { require self.x == 1; Self { x: 2 } }
        }
        fn contract() -> Temporal {
            guarantees(fn(s: State) { true }, always(fn(s: State) { s.x != 1 }))
        }
        fn hide() -> Temporal {
            exists_var h: Bool { always(fn(s: State) { s.x != 1 && (h || !h) }) }
        }
        fn universal() -> Temporal {
            forall_var h: Bool { always(fn(s: State) { s.x != 1 || h }) }
        }
        model fair {
            init = State::init; next = State::next;
            fairness = [weakly_fair(State::ack)];
            properties = [contract];
        }
        model root { ..fair; init = State::parked; }
        model hidden { ..fair; properties = [hide]; }
        model all_hidden { ..fair; properties = [universal]; }
        model unrestricted { ..fair; fairness = []; }
    "#;
    for solver in solvers() {
        for (model, expected_depth) in [("fair", 1), ("root", 0), ("hidden", 1), ("all_hidden", 1)]
        {
            let p = load_model(src, Some(model), false);
            let report = check_symbolic(&p, &sym_opts(solver, 2));
            assert!(
                matches!(&report.outcome,
                    SymbolicOutcome::Unknown { depth, reason } if *depth == expected_depth && reason.contains("fair continuation")
                ),
                "{solver:?} {model} {report:?}"
            );
        }
        let p = load_model(src, Some("unrestricted"), false);
        assert!(matches!(
            check_symbolic(&p, &sym_opts(solver, 2)).outcome,
            SymbolicOutcome::PropertyViolated { .. }
        ));
        let p = load_model(src, Some("fair"), false);
        assert_eq!(check_symbolic(&p, &sym_opts(solver, 0)).outcome, SymbolicOutcome::Ok);
    }
}

#[test]
fn mixed_step_conjuncts_keep_the_same_stutter_bracket_in_smt() {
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
        fn dual() -> Temporal {
            forall_var h in 0..1 {
                !eventually(fn(s: State) { h == 0 } || fn(s: State, t: State) { s.x == t.x })
            }
        }
        model idle { init = State::init; next = State::idle; properties = [mixed]; }
        model guard { ..idle; properties = [guarded]; }
        model negative { ..idle; properties = [dual]; }
        model progress { ..guard; next = State::advance; }
        model invariant { ..idle; properties = [separate]; }
    "#;
    for solver in solvers() {
        for model in ["idle", "negative", "guard"] {
            let p = load_model(src, Some(model), false);
            let report = check_symbolic(&p, &sym_opts(solver, 1));
            assert_eq!(report.outcome, SymbolicOutcome::Ok, "{solver:?} {model}");
            if model != "guard" {
                assert_eq!(
                    prove(&p, &prove_opts(solver)).outcome,
                    ProveOutcome::Proved,
                    "{solver:?} {model}"
                );
            }
        }
        // A visible step fails the false guard without dividing by zero.
        // Separately bracketed invariants are still checked at depth zero.
        for (model, len) in [("progress", 2), ("invariant", 1)] {
            let p = load_model(src, Some(model), false);
            let report = check_symbolic(&p, &sym_opts(solver, 1));
            assert!(
                matches!(&report.outcome, SymbolicOutcome::PropertyViolated { trace, .. }
                if trace.len() == len),
                "{solver:?} {model} {report:?}"
            );
        }
    }
}
