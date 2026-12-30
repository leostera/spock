//! Regression tests for hoisting, lazy caching, invariant-guard loop break, VM-lifetime
//! 0-arg memoization, pure `let` sinking, slotted-map `successor_test`, and soundness fixes
//! (R1-R5, R8, R9, R11, R12) across workers and backends (MachineCode vs VM).

mod common;

use spock_engine::{Backend, Options, Outcome, Report, check_on};

use common::{check_both, load};

fn check_backend(source: &str, model: &str, backend: Backend, workers: usize) -> Report {
    let program = load(source, model);
    let options =
        Options { workers, progress: false, max_distinct: Some(100_000), ..Options::exact() };
    check_on(&program, &options, backend)
}

fn assert_backends_agree(source: &str, model: &str) -> Report {
    let native = check_backend(source, model, Backend::MachineCode, 1);
    let vm = check_backend(source, model, Backend::Vm, 1);
    let key = |r: &Report| (r.distinct, r.generated, r.depth, r.outcome.clone());
    assert_eq!(key(&native), key(&vm), "native and VM backends disagree");
    native
}

fn expect_error(report: &Report) -> &str {
    match &report.outcome {
        Outcome::Error { message, .. } => message,
        other => panic!("expected error, got {other:?}"),
    }
}

#[test]
fn r1_enabled_in_init_is_invariant_across_worker_counts_and_backends() {
    let source = r#"
        struct State { x: Int }
        impl State {
            action init() -> State {
                let a = one_of(0..=199);
                let s = State { x: a };
                require enabled(s.pick());
                s
            }
            action pick(self) -> State {
                let k = one_of(0..=3);
                require k == 3;
                Self { x: k }
            }
            action next(self) -> State { self }
        }
        model m { init = State::init; next = State::next; }
    "#;
    for backend in [Backend::MachineCode, Backend::Vm] {
        for workers in [1, 2, 4, 8] {
            let report = check_backend(source, "m", backend, workers);
            assert_eq!(report.outcome, Outcome::Ok, "backend={backend:?} workers={workers}");
            assert_eq!(
                (report.distinct, report.generated),
                (200, 400),
                "backend={backend:?} workers={workers}"
            );
        }
    }
}

#[test]
fn r2_bounded_subsets_preserves_bound_error_order_and_domain_limit() {
    // Unsatisfiable lower bound `{7} <= r` precedes fallible `r <= self.m[9]`: must NOT fail.
    let no_err = r#"
        struct State { d: Set<Int>, m: Map<Int, Set<Int>>, n: Int }
        impl State {
            action init() -> State { State { d: {1, 2, 3}, m: {1 -> {1}}, n: 0 } }
            action pick(self) -> State {
                let r = one_of(self.d.subsets());
                require r <= self.d;
                require {7} <= r;
                require r <= self.m[9];
                Self { ..self, n: 1 }
            }
            action stay(self) -> State { self }
            action next(self) -> State { any { self.pick(), self.stay() } }
        }
        model m { init = State::init; next = State::next; }
    "#;
    let r = assert_backends_agree(no_err, "m");
    assert_eq!(r.outcome, Outcome::Ok);
    assert_eq!((r.distinct, r.generated), (1, 2));

    // Fallible bound BEFORE unsatisfiable lower bound: must fail on `r = {}`.
    let err_first = no_err.replace(
        "require {7} <= r;\n                require r <= self.m[9];",
        "require r <= self.m[9];\n                require {7} <= r;",
    );
    let r = assert_backends_agree(&err_first, "m");
    assert!(expect_error(&r).contains("the key isn't in the map"), "{:?}", r.outcome);

    // Satisfiable lower bound `{1} <= r` before fallible `r <= self.m[9]`: must fail.
    let err_after_sat = no_err.replace("require {7} <= r;", "require {1} <= r;");
    let r = assert_backends_agree(&err_after_sat, "m");
    assert!(expect_error(&r).contains("the key isn't in the map"), "{:?}", r.outcome);

    // Domain > 54 elements must still report the subsets cardinality limit even with `r <= {1, 2}`.
    let over_limit = r#"
        struct State { d: Set<Int>, n: Int }
        impl State {
            action init() -> State { State { d: 0..55, n: 0 } }
            action next(self) -> State {
                let r = one_of(self.d.subsets());
                require r <= {1, 2};
                Self { ..self, n: r.len() }
            }
        }
        model m { init = State::init; next = State::next; deadlock = false; }
    "#;
    let r = assert_backends_agree(over_limit, "m");
    assert!(expect_error(&r).contains("more than spock builds"), "{:?}", r.outcome);
}

#[test]
fn r3_choose_extremum_reports_choose_error_on_empty_set() {
    let source = r#"
        struct State { s: Set<Int>, lo: Int, hi: Int }
        impl State {
            action init() -> State { State { s: {}, lo: 0, hi: 0 } }
            action next(self) -> State { self }
            fn least(self) -> Bool {
                (choose x in self.s { all y in self.s { x <= y } }) >= 0
            }
            fn most(self) -> Bool {
                (choose x in self.s { all y in self.s { y <= x } }) >= 0
            }
        }
        model m_min { init = State::init; next = State::next; invariants = [State::least]; }
        model m_max { init = State::init; next = State::next; invariants = [State::most]; }
    "#;
    for model in ["m_min", "m_max"] {
        let r = assert_backends_agree(source, model);
        assert!(
            expect_error(&r).contains("choose found no element for which its condition holds"),
            "{model}: {:?}",
            r.outcome
        );
    }

    // Non-empty sets still yield exact min and max.
    let nonempty = r#"
        struct State { s: Set<Int> }
        impl State {
            action init() -> State { State { s: {-3, 5, 2} } }
            action next(self) -> State { self }
            fn ok(self) -> Bool {
                (choose x in self.s { all y in self.s { x <= y } }) == -3
                    && (choose x in self.s { all y in self.s { y <= x } }) == 5
            }
        }
        model m { init = State::init; next = State::next; invariants = [State::ok]; }
    "#;
    assert_eq!(assert_backends_agree(nonempty, "m").outcome, Outcome::Ok);
}

#[test]
fn r4_set_fold_preserves_signed_overflow_and_still_folds_union_and_nat() {
    // Signed Int right-fold `-1 + (1 + (i64::MAX + 0))` overflows even though left-fold doesn't.
    let overflow = r#"
        struct State { s: Set<Int> }
        fn sum(s: Set<Int>) -> Int {
            if s.is_empty() { 0 } else {
                let x = choose x in s { true };
                x + sum(s - {x})
            }
        }
        impl State {
            action init() -> State { State { s: {0 - 1, 1, 9223372036854775807} } }
            action next(self) -> State { self }
            fn ok(self) -> Bool { sum(self.s) != 5 }
        }
        model m { init = State::init; next = State::next; invariants = [State::ok]; }
    "#;
    let r = assert_backends_agree(overflow, "m");
    assert!(expect_error(&r).contains("integer overflow"), "{:?}", r.outcome);

    // Union fold and non-negative Nat sum fold agree across backends.
    let ok_folds = r#"
        struct State { s: Set<Nat>, ss: Set<Set<Int>> }
        fn nat_sum(s: Set<Nat>) -> Nat {
            if s.is_empty() { 0 } else {
                let x = choose x in s { true };
                x + nat_sum(s - {x})
            }
        }
        fn flat(ss: Set<Set<Int>>) -> Set<Int> {
            if ss.is_empty() { {} } else {
                let x = choose x in ss { true };
                x | flat(ss - {x})
            }
        }
        impl State {
            action init() -> State { State { s: {1, 2, 3, 4}, ss: {{1, 2}, {2, 3}} } }
            action next(self) -> State { self }
            fn ok(self) -> Bool { nat_sum(self.s) == 10 && flat(self.ss) == {1, 2, 3} }
        }
        model m { init = State::init; next = State::next; invariants = [State::ok]; }
    "#;
    assert_eq!(assert_backends_agree(ok_folds, "m").outcome, Outcome::Ok);
}

#[test]
fn r8_invariant_guard_break_preserves_errors_branches_enabled_and_splits() {
    // 1. Fallible prefix before invariant guard: MUST NOT break and hide division by zero.
    let fallible_prefix = r#"
        struct State { flag: Bool, x: Int }
        impl State {
            action init() -> State { State { flag: false, x: 0 } }
            action work(self, m: Int) -> State {
                require 10 / m > 0;
                require self.flag;
                Self { ..self, x: m }
            }
            action next(self) -> State {
                any m in {0, 1, 2} { self.work(m) }
            }
        }
        model m { init = State::init; next = State::next; deadlock = false; }
    "#;
    // Note: sorted order iterates 0 first; test reverse with `1 - m` so m=0 passes and m=1 divides by zero!
    let fallible_second = fallible_prefix.replace("10 / m > 0", "10 / (1 - m) > 0");
    let r = assert_backends_agree(&fallible_second, "m");
    assert!(expect_error(&r).contains("division by zero"), "{:?}", r.outcome);

    // 2. Multi-arm `any` inside loop: breaking in arm 2 MUST NOT drop successors of arm 1.
    let any_arm = r#"
        struct State { flag: Bool, seen: Set<Int> }
        impl State {
            action init() -> State { State { flag: false, seen: {} } }
            action guarded(self, m: Int) -> State {
                require self.flag;
                Self { ..self, seen: {99 + m} }
            }
            action next(self) -> State {
                require self.seen.is_empty();
                any m in 0..=3 {
                    any {
                        Self { ..self, seen: {m} },
                        self.guarded(m),
                    }
                }
            }
        }
        model m { init = State::init; next = State::next; deadlock = false; }
    "#;
    let r = assert_backends_agree(any_arm, "m");
    assert_eq!(r.outcome, Outcome::Ok);
    assert_eq!((r.distinct, r.generated), (5, 5));

    // 3. 2-arm `if/else` inside loop: breaking in `then` MUST NOT drop `else` on later iterations.
    let two_arm_if = r#"
        struct State { flag: Bool, seen: Set<Int> }
        impl State {
            action init() -> State { State { flag: false, seen: {} } }
            action next(self) -> State {
                require self.seen.is_empty();
                any m in 0..=3 {
                    if m == 0 {
                        require self.flag;
                        Self { ..self, seen: {99} }
                    } else {
                        Self { ..self, seen: {m} }
                    }
                }
            }
        }
        model m { init = State::init; next = State::next; deadlock = false; }
    "#;
    let r = assert_backends_agree(two_arm_if, "m");
    assert_eq!(r.outcome, Outcome::Ok);
    assert_eq!((r.distinct, r.generated), (4, 4));

    // 4. `enabled(...)` inside an outer loop: invariant guard inside `enabled` must NOT break
    //    the outer loop!
    let enabled_in_loop = r#"
        struct State { x: Int }
        impl State {
            action init() -> State { State { x: 0 } }
            action probe(self, a: Int) -> State {
                any b in 0..=2 {
                    require a == 2;
                    Self { x: a + b }
                }
            }
            action next(self) -> State {
                require self.x == 0;
                any a in 0..=3 {
                    require enabled(self.probe(a));
                    Self { x: a }
                }
            }
        }
        model m { init = State::init; next = State::next; deadlock = false; }
    "#;
    let r = assert_backends_agree(enabled_in_loop, "m");
    assert_eq!(r.outcome, Outcome::Ok);
    assert_eq!((r.distinct, r.generated), (2, 2));

    // 5. Fallible invariant guard in callee (`self.pc[p] == 1`): fails when inner loop non-empty,
    //    stays silent when inner loop empty, and succeeds cleanly on valid keys.
    let callee_guard = r#"
        struct State { n: Int, pc: Map<Int, Int>, msgs: Set<Int> }
        impl State {
            action init_empty() -> State { State { n: 0, pc: {}, msgs: {} } }
            action init_nonempty() -> State { State { n: 0, pc: {}, msgs: {1, 2} } }
            action init_ok() -> State { State { n: 0, pc: {0 -> 0, 1 -> 1, 2 -> 0}, msgs: 0..=3 } }
            action recv(self, p: Int, m: Int) -> State {
                require self.pc[p] == 1;
                require m == 2;
                Self { ..self, n: p + m }
            }
            action next(self) -> State {
                require self.n == 0;
                any p in 0..=2, m in self.msgs { self.recv(p, m) }
            }
        }
        model m_empty { init = State::init_empty; next = State::next; deadlock = false; }
        model m_err { init = State::init_nonempty; next = State::next; deadlock = false; }
        model m_ok { init = State::init_ok; next = State::next; deadlock = false; }
    "#;
    let r_empty = assert_backends_agree(callee_guard, "m_empty");
    assert_eq!((r_empty.outcome, r_empty.distinct), (Outcome::Ok, 1));
    let r_err = assert_backends_agree(callee_guard, "m_err");
    assert!(expect_error(&r_err).contains("the key isn't in the map"), "{:?}", r_err.outcome);
    let r_ok = assert_backends_agree(callee_guard, "m_ok");
    assert_eq!((r_ok.outcome, r_ok.distinct), (Outcome::Ok, 2));

    // 6. Invariant guard inside `init` split loop: must NOT bypass `Unsplit` across workers.
    let init_split_guard = r#"
        struct State { x: Int, y: Int }
        impl State {
            action check_outer(self, a: Int, b: Int) -> State {
                require a < 100;
                Self { x: a, y: b }
            }
            action init() -> State {
                let a = one_of(0..=199);
                let b = one_of(0..=3);
                State { x: 0, y: 0 }.check_outer(a, b)
            }
            action next(self) -> State { self }
        }
        model m { init = State::init; next = State::next; }
    "#;
    for backend in [Backend::MachineCode, Backend::Vm] {
        for workers in [1, 2, 4, 8] {
            let r = check_backend(init_split_guard, "m", backend, workers);
            assert_eq!(r.outcome, Outcome::Ok, "backend={backend:?} workers={workers}");
            assert_eq!(
                (r.distinct, r.generated),
                (400, 800),
                "backend={backend:?} workers={workers}"
            );
        }
    }
}

#[test]
fn r9_and_slotted_map_fairness_probes_preserve_errors_and_liveness() {
    // 1. Slotted-map model with `weakly_fair` and `strongly_fair` (exercises `SuccessorTest::Changes`
    //    and `SuccessorTest::Taken` on slotted maps, including split `require a && b`).
    let fair_slotted = r#"
        type K = 0..=3;
        struct State { pc: Map<K, Int>, turn: K }
        impl State {
            action init() -> State {
                State { pc: { k -> 0 for k: K }, turn: 0 }
            }
            action step_k(self, k: K) -> State {
                require self.pc[k] < 2;
                Self { ..self, pc: self.pc.update(k, self.pc[k] + 1), turn: k }
            }
            action stutter(self) -> State { self }
            action next(self) -> State {
                any {
                    any k: K { self.step_k(k) },
                    self.stutter(),
                }
            }
            fn all_done(self) -> Bool { all k: K { self.pc[k] == 2 } }
            fn eventually_done() -> Temporal { eventually(State::all_done) }
        }
        model m_fair {
            init = State::init;
            next = State::next;
            fairness = [all k: K { weakly_fair(fn(s: State) { s.step_k(k) }) }];
            properties = [State::eventually_done];
        }
        model m_strong {
            init = State::init;
            next = State::next;
            fairness = [all k: K { strongly_fair(fn(s: State) { s.step_k(k) }) }];
            properties = [State::eventually_done];
        }
        model m_unfair {
            init = State::init;
            next = State::next;
            properties = [State::eventually_done];
        }
    "#;
    let ok = assert_backends_agree(fair_slotted, "m_fair");
    assert_eq!(ok.outcome, Outcome::Ok);
    let ok_strong = assert_backends_agree(fair_slotted, "m_strong");
    assert_eq!(ok_strong.outcome, Outcome::Ok);
    let fail = assert_backends_agree(fair_slotted, "m_unfair");
    assert!(
        matches!(fail.outcome, Outcome::TemporalViolated { .. }),
        "expected liveness violation without fairness, got {:?}",
        fail.outcome
    );

    // 2. `enabled(act)` whose yielded state update can fail STILL reports the error.
    let enabled_err = r#"
        type K = 0..=3;
        struct State { m: Map<K, Int>, z: Int }
        impl State {
            action init() -> State { State { m: { k -> 0 for k: K }, z: 0 } }
            action bad(self) -> State { Self { ..self, z: 10 / self.z } }
            action next(self) -> State { self }
            fn check(self) -> Bool { enabled(self.bad()) }
        }
        model m { init = State::init; next = State::next; invariants = [State::check]; }
    "#;
    let r = assert_backends_agree(enabled_err, "m");
    assert!(expect_error(&r).contains("division by zero"), "{:?}", r.outcome);
}

#[test]
fn r11_vm_memo_preserves_lazy_errors_and_values_across_entries() {
    // `0..5000` exceeds `FOLD_MAX` (4096), so compile-time folding declines it and
    // runtime VM-lifetime 0-arg memoization handles it.
    let source = r#"
        struct State { n: Int, ok: Bool }
        fn heavy() -> Set<Int> {
            { x for x in 0..5000 if x % 2 == 0 }
        }
        fn lazy_boom() -> Set<Int> {
            { 10 / x for x in 0..5000 }
        }
        impl State {
            action init() -> State { State { n: 0, ok: true } }
            action next(self) -> State {
                require self.n < 5;
                require heavy().len() == 2500;
                Self { n: self.n + 1, ok: self.n < 100 || lazy_boom().len() == 0 }
            }
            fn inv(self) -> Bool { heavy().len() == 2500 && (self.ok || lazy_boom().len() == 0) }
            fn inv_boom(self) -> Bool { self.n < 2 || lazy_boom().len() == 0 }
        }
        model m_ok {
            init = State::init;
            next = State::next;
            invariants = [State::inv];
            deadlock = false;
        }
        model m_boom {
            init = State::init;
            next = State::next;
            invariants = [State::inv_boom];
            deadlock = false;
        }
    "#;
    let r_ok = assert_backends_agree(source, "m_ok");
    assert_eq!((r_ok.outcome, r_ok.distinct), (Outcome::Ok, 6));

    let r_boom = assert_backends_agree(source, "m_boom");
    assert!(expect_error(&r_boom).contains("division by zero"), "{:?}", r_boom.outcome);
}

#[test]
fn pure_let_sinking_and_require_and_splitting_preserve_error_order() {
    // 1. Short-circuit `require false && (10 / 0 == 1)` stays clean after splitting.
    let split_sc = r#"
        struct State { n: Int }
        impl State {
            action init() -> State { State { n: 0 } }
            action next(self) -> State {
                any {
                    {
                        require self.n > 0 && 10 / self.n == 1;
                        Self { n: 1 }
                    },
                    Self { n: 0 },
                }
            }
        }
        model m { init = State::init; next = State::next; }
    "#;
    assert_eq!(assert_backends_agree(split_sc, "m").outcome, Outcome::Ok);

    // 2. Fallible `Step::Let` before `require false` MUST NOT sink past `require false`.
    let step_let_err = r#"
        struct State { n: Int }
        impl State {
            action init() -> State { State { n: 0 } }
            action next(self) -> State {
                let bad = 10 / self.n;
                require self.n > 0;
                Self { n: bad }
            }
        }
        model m { init = State::init; next = State::next; deadlock = false; }
    "#;
    let r = assert_backends_agree(step_let_err, "m");
    assert!(expect_error(&r).contains("division by zero"), "{:?}", r.outcome);

    // 3. Fallible costly `ExprKind::Let` before `if false` or `false && ...` MUST NOT sink.
    let expr_let_err = r#"
        struct State { n: Int, s: Set<Int> }
        impl State {
            action init() -> State { State { n: 0, s: {0, 1} } }
            action next(self) -> State { self }
            fn inv_if(self) -> Bool {
                let bad = { 10 / x for x in self.s };
                if self.n > 0 { bad.len() > 0 } else { true }
            }
            fn inv_and(self) -> Bool {
                let bad = { 10 / x for x in self.s };
                self.n > 0 && bad.len() > 0
            }
        }
        model m_if { init = State::init; next = State::next; invariants = [State::inv_if]; }
        model m_and { init = State::init; next = State::next; invariants = [State::inv_and]; }
    "#;
    for model in ["m_if", "m_and"] {
        let r = assert_backends_agree(expr_let_err, model);
        assert!(expect_error(&r).contains("division by zero"), "{model}: {:?}", r.outcome);
    }

    // 4. Pure costly `ExprKind::Let` before `if`/`&&`/`||`/`==>` evaluates accurately on all arms.
    let expr_let_ok = r#"
        struct State { n: Int, s: Set<Int> }
        impl State {
            action init() -> State { State { n: 0, s: {1, 2, 3} } }
            action next(self) -> State {
                require self.n < 3;
                Self { ..self, n: self.n + 1 }
            }
            fn inv(self) -> Bool {
                let a = { x for x in self.s if x >= 2 };
                let b = { x for x in a if x <= 3 };
                let c = if self.n == 0 { 0 } else if self.n == 1 { a.len() } else { b.len() };
                (self.n == 0 || c == 2) && (self.n == 2 ==> b == {2, 3})
            }
        }
        model m { init = State::init; next = State::next; invariants = [State::inv]; deadlock = false; }
    "#;
    let r = assert_backends_agree(expr_let_ok, "m");
    assert_eq!((r.outcome, r.distinct), (Outcome::Ok, 4));
}

#[test]
fn can_fail_keeps_every_newly_sharpened_fallible_edge_case_inside_empty_loop() {
    // Every expression below MUST remain fallible so it stays inside the 0-iteration loop!
    let cases = [
        "Self { ..self, rows: self.rows.update(1, Row { v: 1 }) }.rows[9].v",
        "Self { ..self, rows: self.rows.update(9, Row { ..self.rows[9], v: 1 }) }.z",
        "self.xs.update(9, 1).len()",
        "{ self.z -> 1, 0 -> 2 }.len()",
        "(0..21).subsets().len()",
        "maps(0..25, {0, 1}).len()",
        "if enabled(self.boom()) { 1 } else { 0 }",
    ];
    for expr in cases {
        let source = format!(
            r#"
            struct Row {{ v: Int }}
            struct State {{ z: Int, done: Bool, rows: Map<Int, Row>, xs: Seq<Int> }}
            impl State {{
                action init() -> State {{
                    State {{ z: 0, done: false, rows: {{ 1 -> Row {{ v: 0 }} }}, xs: [1] }}
                }}
                action boom(self) -> State {{ Self {{ ..self, z: 10 / self.z }} }}
                action next(self) -> State {{
                    require !self.done;
                    any {{
                        any c in 1..=0 {{
                            let q = {expr};
                            Self {{ ..self, z: q + c, done: true }}
                        }},
                        Self {{ ..self, done: true }},
                    }}
                }}
            }}
            model m {{ init = State::init; next = State::next; deadlock = false; }}
            "#
        );
        let r = check_both(&load(&source, "m"));
        assert_eq!((r.outcome, r.distinct), (Outcome::Ok, 2), "spurious hoist of: {expr}");
    }
}
