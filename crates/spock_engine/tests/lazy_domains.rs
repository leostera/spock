//! End-to-end parity, canonical ordering, split-init multi-worker agreement, and
//! error-order preservation tests for:
//! - Streamed `Domain::Type` ranges, `Set<T>`, and large `Tuple`/`Struct` products
//!   (and canonical order preservation on partial `Domain::Type(Map<K, V>)`).
//! - Unified subset bound narrowing (`r <= hi`, `lo <= r`, `x in r`, `!(x in r)`)
//!   and Pascal rank-interval cardinality slicing (`r.len() ==/<=/>=/</> k`, `r != {}`, `r == {}`).
//! - Narrowed guarded `maps(K, V)` (uniform, pinned-key, mixed-radix per-key, and
//!   `Step::Bind` post-filter fusion).
//! - Lifted `can_slot_update` depth limit (`> 8` chained `EXCEPT` updates) and
//!   `Src::Next` linearity preservation.

mod common;

use spock_engine::{Backend, Options, Outcome, Report, Value, check_on};

use common::load;

fn run_parity(source: &str, model: &str) -> Report {
    let program = load(source, model);
    let mut baseline: Option<Report> = None;
    for backend in [Backend::MachineCode, Backend::Vm] {
        for workers in [1, 2, 4, 8] {
            let options = Options { workers, progress: false, ..Options::default() };
            let report = check_on(&program, &options, backend);
            if let Some(base) = &baseline {
                assert_eq!(
                    report.outcome, base.outcome,
                    "outcome mismatch on {backend:?} workers={workers}"
                );
                assert_eq!(
                    report.distinct, base.distinct,
                    "distinct mismatch on {backend:?} workers={workers}"
                );
                assert_eq!(
                    report.generated, base.generated,
                    "generated mismatch on {backend:?} workers={workers}"
                );
                assert_eq!(
                    report.depth, base.depth,
                    "depth mismatch on {backend:?} workers={workers}"
                );
            } else {
                baseline = Some(report);
            }
        }
    }
    baseline.expect("at least one backend/worker run")
}

#[test]
fn domain_type_streaming_preserves_canonical_order_and_split_parity() {
    let source = r#"
        type Small = 0..=2;
        type Elem = 0..=3;
        type Pair = (0..=8, Set<Small>);
        struct State {
            done: Bool,
            pair: Pair,
            first_set: Set<Elem>,
            first_map: Map<0..=1, 0..=0>,
        }
        impl State {
            action init() -> State {
                any p: Pair {
                    State {
                        done: false,
                        pair: p,
                        first_set: {},
                        first_map: {},
                    }
                }
            }
            action next(self) -> State {
                require !self.done;
                // First subset of size 2 containing 2 in canonical order is {0, 2}.
                let fs = choose s: Set<Elem> { s.len() == 2 && 2 in s };
                // Partial `Map<0..=1, 0..=0>` canonical order is `{} < {0->0} < {1->0} < {0->0, 1->0}`.
                let fm = choose m: Map<0..=1, 0..=0> { m.len() == 1 };
                Self { ..self, done: true, first_set: fs, first_map: fm }
            }
            fn ok(self) -> Bool {
                self.pair.0 >= 0
                    && self.pair.1.len() <= 3
                    && (!self.done
                        || (self.first_set == {0, 2}
                            && self.first_map == {0 -> 0}
                            && (all x: 0..=8 { x >= 0 && x <= 8 })
                            && (exists s: Set<Small> { s == {0, 2} })))
            }
        }
        model m {
            init = State::init;
            next = State::next;
            invariants = [State::ok];
            deadlock = false;
        }
    "#;
    let report = run_parity(source, "m");
    assert_eq!(report.outcome, Outcome::Ok);
    // 9 * 2^3 = 72 initial states (> 64 threshold, exercising streamed product), each steps once -> 144.
    assert_eq!(report.distinct, 144);
    assert_eq!(report.generated, 144);
}

#[test]
fn domain_type_large_set_streams_without_compile_blowup() {
    // 2^19 = 524,288 subsets in `Set<0..19>`, narrowed by Pascal `s.len() == 2` to C(19,2) = 171.
    let source = r#"
        type R = 0..19;
        struct State {
            picked: Set<R>,
        }
        impl State {
            action init() -> State {
                any s: Set<R> {
                    require s.len() == 2;
                    State { picked: s }
                }
            }
            action next(self) -> State { self }
            fn ok(self) -> Bool { self.picked.len() == 2 }
        }
        model m {
            init = State::init;
            next = State::next;
            invariants = [State::ok];
            deadlock = false;
        }
    "#;
    let report = run_parity(source, "m");
    assert_eq!(report.outcome, Outcome::Ok);
    assert_eq!(report.distinct, 171);
}

#[test]
fn pascal_subset_bounds_and_membership_exact_canonical_order_and_extremes() {
    let source = r#"
        const LOW: Int = -9223372036854775807 - 1;
        const HIGH: Int = 9223372036854775807;
        struct State {
            step: Int,
            cur: Set<Int>,
            lo: Set<Int>,
            hi: Set<Int>,
            k: Int,
        }
        impl State {
            action init() -> State {
                // Split init with dynamic-style bounds + Pascal slicing:
                // subsets of {0,1,2,3,4} containing 1, excluding 3, with len in [2, 3]:
                // free elements = {0, 2, 4}, delta size in [1, 2]:
                // size 1: {0,1}, {1,2}, {1,4} (3)
                // size 2: {0,1,2}, {0,1,4}, {1,2,4} (3) -> 6 initial states.
                any r in {0, 1, 2, 3, 4}.subsets() {
                    require 1 in r && !(3 in r) && r.len() >= 2 && r.len() <= 3;
                    State { step: 0, cur: r, lo: {1}, hi: {0, 1, 2, 4}, k: 2 }
                }
            }
            action next(self) -> State {
                require self.step == 0;
                any {
                    // Dynamic k, membership, bounds, and extreme i64 bounds (no overflow).
                    any r in {0, 1, 2, 3, 4}.subsets() {
                        require self.lo <= r && r <= self.hi;
                        require r.len() >= LOW && r.len() <= HIGH;
                        require r.len() > LOW && r.len() < HIGH;
                        require r.len() == self.k;
                        Self { ..self, step: 1, cur: r }
                    },
                    // Unsatisfiable boundary cases: a > b, a > n, b < 0, > HIGH, < LOW.
                    any r in {0, 1, 2}.subsets() {
                        require r.len() >= 3 && r.len() <= 2;
                        Self { ..self, step: 2, cur: r }
                    },
                    any r in {0, 1, 2}.subsets() {
                        require r.len() > HIGH;
                        Self { ..self, step: 2, cur: r }
                    },
                    any r in {0, 1, 2}.subsets() {
                        require r.len() < LOW;
                        Self { ..self, step: 2, cur: r }
                    },
                    any r in {0, 1, 2}.subsets() {
                        require r.len() == 5;
                        Self { ..self, step: 2, cur: r }
                    },
                }
            }
            fn ok(self) -> Bool {
                let first_disjoint = choose r in {0, 1, 2, 3, 4}.subsets() {
                    1 in r && 3 in r && r.len() == 3
                };
                let pairs_20 = { r for r in (0..20).subsets() if r.len() == 2 };
                let has_nonempty = exists r in {0, 1}.subsets() { r != {} && !(0 in r) };
                let all_small = all r in {0, 1, 2}.subsets() {
                    (r.len() <= 1 && r != {}) ==> r.len() == 1
                };
                self.step != 2
                    && self.cur.len() >= 2
                    && first_disjoint == {0, 1, 3}
                    && pairs_20.len() == 190
                    && has_nonempty
                    && all_small
            }
        }
        model m {
            init = State::init;
            next = State::next;
            invariants = [State::ok];
            deadlock = false;
        }
    "#;
    let report = run_parity(source, "m");
    assert_eq!(report.outcome, Outcome::Ok);
    // 6 initial states + 3 distinct step-1 states ({0,1}, {1,2}, {1,4}) = 9 distinct states.
    assert_eq!(report.distinct, 9);
}

#[test]
fn pascal_and_disjoint_union_preserve_first_violation_canonical_order() {
    // Disjoint union with lo = {1, 3} over {0, 1, 2, 3, 4} for len == 3 yields in canonical order:
    // {0, 1, 3} < {1, 2, 3} < {1, 3, 4}. Violating on `2 in r || 4 in r` must hit `{1, 2, 3}` first.
    let source = r#"
        struct State {
            done: Bool,
            picked: Set<Int>,
        }
        impl State {
            action init() -> State { State { done: false, picked: {} } }
            action next(self) -> State {
                require !self.done;
                any r in {0, 1, 2, 3, 4}.subsets() {
                    require 1 in r && 3 in r && r.len() == 3;
                    Self { done: true, picked: r }
                }
            }
            fn ok(self) -> Bool { !(2 in self.picked) && !(4 in self.picked) }
        }
        model m {
            init = State::init;
            next = State::next;
            invariants = [State::ok];
            deadlock = false;
        }
    "#;
    let program = load(source, "m");
    for backend in [Backend::MachineCode, Backend::Vm] {
        let report = check_on(
            &program,
            &Options { workers: 1, progress: false, ..Options::default() },
            backend,
        );
        let Outcome::InvariantViolated { trace, .. } = report.outcome else {
            panic!("expected invariant violation on {backend:?}, got {:?}", report.outcome);
        };
        assert_eq!(trace.len(), 2);
        assert_eq!(
            trace[1].fields[1],
            Value::Set(vec![Value::Int(1), Value::Int(2), Value::Int(3)])
        );
    }
}

#[test]
fn guarded_maps_uniform_pinned_and_per_key_preserve_order_and_split_parity() {
    let source = r#"
        type K = 0..4;
        type V = 0..3;
        struct State {
            phase: Int,
            u: Map<K, V>,
            p: Map<K, V>,
            pk: Map<K, V>,
        }
        impl State {
            action base_init() -> State {
                any u in maps(0..4, 0..3), p in maps(0..4, 0..3) {
                    State {
                        phase: 0,
                        u,
                        p,
                        pk: { k -> 0 for k: K },
                    }
                }
            }
            // Exercises Step::Bind post-filter fusion + uniform maps narrowing (StoreMapAt)
            // + pinned-key maps narrowing in split init!
            action init() -> State {
                let s = State::base_init();
                require all k: K { s.u[k] == 1 };
                require s.p[0] == 2 && s.p[2] == 0;
                s
            }
            action next(self) -> State {
                require self.phase == 0;
                // Exercises mixed-radix per-key narrowing (`f[k] in S`, `f[k] != v`,
                // and key-dependent `all k in K { ... }`) + duplicate dynamic pinned key.
                any m in maps(0..4, 0..3) {
                    require m[1] in {0, 2};
                    require m[3] != 1;
                    require all k in 0..4 { m[k] <= k || m[k] == 0 };
                    Self { ..self, phase: 1, pk: m }
                }
            }
            fn ok(self) -> Bool {
                let first_pk = choose f in maps(0..3, 0..3) {
                    f[1] in {1, 2} && f[2] != 0
                };
                let first_pin = choose f in maps(0..3, 0..3) {
                    f[1] == 2 && f[1] == 2
                };
                let count_u = { f for f in maps(0..3, 0..3) if all k in 0..3 { f[k] != 1 } }.len();
                (all k: K { self.u[k] == 1 })
                    && self.p[0] == 2 && self.p[2] == 0
                    && first_pk == {0 -> 0, 1 -> 1, 2 -> 1}
                    && first_pin == {0 -> 0, 1 -> 2, 2 -> 0}
                    && count_u == 8
                    && (all f in maps(0..2, 0..3) { (f[0] == 2) ==> f[0] == 2 })
                    && (exists f in maps(0..2, 0..3) { f[0] == 1 && f[1] == 2 })
                    && !(exists f in maps(0..2, 0..3) { f[0] == 1 && f[0] == 2 })
            }
        }
        model m {
            init = State::init;
            next = State::next;
            invariants = [State::ok];
            deadlock = false;
        }
    "#;
    let report = run_parity(source, "m");
    assert_eq!(report.outcome, Outcome::Ok);
    // init: u has 1 map, p has 3^2 = 9 maps -> 9 initial states.
    // next: m[0] in {0} (1), m[1] in {0} (1: {0,2} & <=1|==0 -> {0}),
    //       m[2] in {0,1,2} (3), m[3] in {0,2} (2) -> 6 distinct pk maps.
    // 9 initial + 9 * 6 = 63 distinct states.
    assert_eq!(report.distinct, 63);
}

#[test]
fn guarded_maps_per_key_preserves_canonical_first_violation_order() {
    // Key 1 constrained to {1, 2} on K = {0, 1}, V = {0, 1, 2}:
    // canonical order is {0->0,1->1}, {0->0,1->2}, {0->1,1->1}, {0->1,1->2}, ...
    // If key 1 were wrongly placed outside key 0, {0->1,1->1} would precede {0->0,1->2}!
    let source = r#"
        struct State {
            done: Bool,
            m: Map<Int, Int>,
        }
        impl State {
            action init() -> State { State { done: false, m: {0 -> 0, 1 -> 0} } }
            action next(self) -> State {
                require !self.done;
                any f in maps(0..2, 0..3) {
                    require f[1] in {1, 2};
                    Self { done: true, m: f }
                }
            }
            fn ok(self) -> Bool { !self.done || (self.m[0] == 0 && self.m[1] == 1) }
        }
        model m {
            init = State::init;
            next = State::next;
            invariants = [State::ok];
            deadlock = false;
        }
    "#;
    let program = load(source, "m");
    for backend in [Backend::MachineCode, Backend::Vm] {
        let report = check_on(
            &program,
            &Options { workers: 1, progress: false, ..Options::default() },
            backend,
        );
        let Outcome::InvariantViolated { trace, .. } = report.outcome else {
            panic!("expected violation on {backend:?}, got {:?}", report.outcome);
        };
        assert_eq!(
            trace[1].fields[1],
            Value::Map(vec![(Value::Int(0), Value::Int(0)), (Value::Int(1), Value::Int(2))])
        );
    }
}

#[test]
fn multi_except_deep_chain_and_stale_next_alias_soundness() {
    let source = r#"
        type K = 0..12;
        struct State {
            step: Int,
            m: Map<K, Int>,
            stale_check: Map<K, Int>,
        }
        impl State {
            action init() -> State {
                State {
                    step: 0,
                    m: { k -> k for k: K },
                    stale_check: { k -> 0 for k: K },
                }
            }
            action next(self) -> State {
                require self.step == 0;
                // 12-level let-chained EXCEPT with `@`-style reads (linear in Src::Next)
                // AND a non-linear stale-alias update (`m1.update(1, 20).update(2, m1[1])`).
                let m0 = self.m.update(0, self.m[0] + 10);
                let m1 = m0.update(1, m0[1] + 10);
                let m2 = m1.update(2, m1[2] + 10);
                let m3 = m2.update(3, m2[3] + 10);
                let m4 = m3.update(4, m3[4] + 10);
                let m5 = m4.update(5, m4[5] + 10);
                let m6 = m5.update(6, m5[6] + 10);
                let m7 = m6.update(7, m6[7] + 10);
                let m8 = m7.update(8, m7[8] + 10);
                let m9 = m8.update(9, m8[9] + 10);
                let m10 = m9.update(10, m9[10] + 10);
                let m11 = m10.update(11, m10[11] + 10);
                let sc1 = self.stale_check.update(1, 10);
                Self {
                    step: 1,
                    m: m11,
                    stale_check: sc1.update(1, 20).update(2, sc1[1]),
                }
            }
            fn ok(self) -> Bool {
                self.step == 0
                    || ((all k: K { self.m[k] == k + 10 })
                        && self.stale_check[1] == 20
                        && self.stale_check[2] == 10)
            }
        }
        model m {
            init = State::init;
            next = State::next;
            invariants = [State::ok];
            deadlock = false;
        }
    "#;
    let report = run_parity(source, "m");
    assert_eq!(report.outcome, Outcome::Ok);
    assert_eq!(report.distinct, 2);
}

#[test]
fn error_order_and_limits_preserved_for_narrowed_subsets_and_maps() {
    let check_case = |body: &str, expected_err: Option<&str>| {
        let source = format!(
            r#"
            struct State {{
                done: Bool,
                z: Int,
                s: Set<Int>,
                m: Map<Int, Int>,
            }}
            impl State {{
                action init() -> State {{
                    State {{ done: false, z: 0, s: {{}}, m: {{}} }}
                }}
                action next(self) -> State {{
                    require !self.done;
                    {body}
                }}
            }}
            model m {{ init = State::init; next = State::next; deadlock = false; }}
            "#
        );
        let program = load(&source, "m");
        for backend in [Backend::MachineCode, Backend::Vm] {
            let report = check_on(
                &program,
                &Options { workers: 1, progress: false, ..Options::default() },
                backend,
            );
            match expected_err {
                Some(substr) => match &report.outcome {
                    Outcome::Error { message, .. } => {
                        assert!(
                            message.contains(substr),
                            "expected error containing {substr:?}, got {message:?} on {backend:?}"
                        );
                    }
                    other => panic!("expected error {substr:?}, got {other:?} on {backend:?}"),
                },
                None => assert_eq!(
                    report.outcome,
                    Outcome::Ok,
                    "expected Ok, got {:?} on {backend:?}",
                    report.outcome
                ),
            }
        }
    };

    // 1. Fallible guard BEFORE subset cardinality guard MUST still fail even if cardinality is unsatisfiable.
    check_case(
        "any r in {1}.subsets() { require (1 / self.z) == 1 && r.len() == 2; Self { ..self, done: true, s: r } }",
        Some("division by zero"),
    );
    // 2. Fallible second bound AFTER unsatisfiable first subset guard MUST NOT fail!
    check_case(
        "any r in {1}.subsets() { require r.len() == 2 && r <= {1 / self.z}; Self { ..self, done: true, s: r } }",
        None,
    );
    // 3. Fallible second bound AFTER satisfiable first subset guard MUST fail!
    check_case(
        "any r in {1, 2}.subsets() { require r.len() == 2 && r <= {1 / self.z}; Self { ..self, done: true, s: r } }",
        Some("division by zero"),
    );
    // 4. `|D| > 54` (`MAX_STREAMED_SUBSET_BITS`) still reports subset build limit error.
    check_case(
        "any r in (0..60).subsets() { require r.len() == 2; Self { ..self, done: true, s: r } }",
        Some("more than spock builds"),
    );
    // 5. Missing key `f[99] == 1` on non-empty `maps({0, 1}, {1, 2})` MUST fail with missing key.
    check_case(
        "any f in maps({0, 1}, {1, 2}) { require f[99] == 1; Self { ..self, done: true, m: f } }",
        Some("key isn't in the map"),
    );
    // 6. Missing key `f[99] == 1` on EMPTY `maps({0, 1}, 1..0)` MUST NOT fail!
    check_case(
        "any f in maps({0, 1}, 1..0) { require f[99] == 1; Self { ..self, done: true, m: f } }",
        None,
    );
    // 7. Missing key `f[99] == 1` on `maps(1..0, {1, 2})` (1 empty map `{}`) MUST fail!
    check_case(
        "any f in maps(1..0, {1, 2}) { require f[99] == 1; Self { ..self, done: true, m: f } }",
        Some("key isn't in the map"),
    );
    // 8. Missing key AFTER unsatisfiable earlier point guard MUST NOT fail!
    check_case(
        "any f in maps({0, 1}, {1, 2}) { require f[0] == 999 && f[99] == 1; Self { ..self, done: true, m: f } }",
        None,
    );
    // 9. `maps_count` overflow (`2^60 > SMALL_MAX`) preserved even under uniform guard.
    check_case(
        "any f in maps(0..60, {0, 1}) { require all k in 0..60 { f[k] == 0 }; Self { ..self, done: true, m: f } }",
        Some("more such maps than spock builds"),
    );
    // 10. Empty key domain with empty narrowed codomain (`0^0 = 1`) still yields the empty map.
    check_case(
        "any f in maps(1..0, {1, 2}) { require all k in 1..0 { f[k] == 99 }; Self { ..self, done: true, m: f } }",
        None,
    );
}
