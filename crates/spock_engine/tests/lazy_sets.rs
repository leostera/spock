//! Parity, error-order, canonical BFS order, bitset non-regression, and `build_limit`
//! regressions for T3 lazy set consumer, emptiness, count, membership, and `each_bind`
//! lowerings across both `Backend::MachineCode` and `Backend::Vm`.

mod common;

use spock_engine::{Backend, MAX_ELEMENTS, Options, Outcome, Report, Value, check_on};

use common::load;

const BOTH: [Backend; 2] = [Backend::MachineCode, Backend::Vm];

fn run(source: &str, backend: Backend) -> Report {
    let options = Options { workers: 1, progress: false, ..Options::default() };
    check_on(&load(source, "m"), &options, backend)
}

fn check_inv(holds: &str) {
    let source = format!(
        "type Color = | Red | Green | Blue
        type Key = 1..=4;
        struct Row {{ k: Int, v: Int }}
        type Opt = | NoneV | SomeV(Int)
        struct State {{
            done: Bool,
            n: Int,
            z: Int,
            s: Set<Int>,
            t: Set<Int>,
            rows_a: Set<Row>,
            rows_b: Set<Row>,
            cs: Set<Color>,
            ct: Set<Color>,
            qs: Seq<Int>,
            empty_q: Seq<Int>,
            ss: Set<Set<Int>>,
            empty_ss: Set<Set<Int>>,
            m: Map<Int, Int>,
            km: Map<Key, Int>,
        }}
        impl State {{
            action init() -> State {{
                State {{
                    done: false,
                    n: 4,
                    z: 0,
                    s: {{1, 3, 5, 7}},
                    t: {{2, 3, 6}},
                    rows_a: {{Row {{ k: 1, v: 10 }}, Row {{ k: 2, v: 20 }}, Row {{ k: 3, v: 30 }}}},
                    rows_b: {{Row {{ k: 2, v: 20 }}, Row {{ k: 4, v: 40 }}}},
                    cs: {{Red, Green}},
                    ct: {{Green, Blue}},
                    qs: [5, 1, 5, 3, 1],
                    empty_q: [],
                    ss: {{{{}}, {{5, 2}}, {{1, 9}}}},
                    empty_ss: {{{{}}, {{}}}},
                    m: {{1 -> 10, 3 -> 30, 5 -> 50}},
                    km: {{1 -> 10, 2 -> 20, 3 -> 30, 4 -> 40}},
                }}
            }}
            action next(self) -> State {{ require !self.done; Self {{ ..self, done: true }} }}
            fn sched(self) -> Set<Int> {{ self.qs.elements() }}
            fn gt_set(self, cut: Int) -> Set<Int> {{ {{ x for x in self.s if x > cut }} }}
            fn holds(self) -> Bool {{ !self.done || ({holds}) }}
        }}
        model m {{
            init = State::init;
            next = State::next;
            invariants = [State::holds];
            deadlock = false;
        }}"
    );
    for backend in BOTH {
        let report = run(&source, backend);
        assert_eq!(report.outcome, Outcome::Ok, "`{holds}` failed on {backend:?}");
        assert_eq!(report.distinct, 2);
    }
}

fn expect_inv_error(holds: &str, expected_substr: &str) {
    let source = format!(
        "struct State {{
            done: Bool,
            n: Int,
            z: Int,
            s: Set<Int>,
            t: Set<Int>,
            qs: Seq<Int>,
            ss: Set<Set<Int>>,
            m: Map<Int, Int>,
        }}
        impl State {{
            action init() -> State {{
                State {{
                    done: false,
                    n: 4,
                    z: 0,
                    s: {{0, 1, 2}},
                    t: {{1, 2}},
                    qs: [],
                    ss: {{{{}}, {{}}}},
                    m: {{1 -> 10}},
                }}
            }}
            action next(self) -> State {{ require !self.done; Self {{ ..self, done: true }} }}
            fn holds(self) -> Bool {{ !self.done || ({holds}) }}
        }}
        model m {{
            init = State::init;
            next = State::next;
            invariants = [State::holds];
            deadlock = false;
        }}"
    );
    for backend in BOTH {
        let report = run(&source, backend);
        match report.outcome {
            Outcome::Error { message, .. } => {
                assert!(
                    message.contains(expected_substr),
                    "`{holds}` on {backend:?}: expected `{expected_substr}` in `{message}`"
                );
            }
            other => panic!("`{holds}` on {backend:?}: expected error, got {other:?}"),
        }
    }
}

#[test]
fn lazy_min_and_max_parity_across_producers() {
    check_inv("{ k for k in self.s if k > 2 }.min() == 3");
    check_inv("{ k for k in self.s if k < 6 }.max() == 5");
    check_inv("{ r.v for r in self.rows_a }.min() == 10");
    check_inv("{ r.v for r in self.rows_a }.max() == 30");
    check_inv("{ a + b for a in {1, 2}, b in {10, 20} }.min() == 11");
    check_inv("{ a + b for a in {1, 2}, b in {10, 20} }.max() == 22");
    check_inv("(2..=self.n + 3).min() == 2 && (2..=self.n + 3).max() == 7");
    check_inv("(2..self.n + 3).min() == 2 && (2..self.n + 3).max() == 6");
    check_inv("(-5..=-2).min() == -5 && (-5..=-2).max() == -2");
    check_inv("{ self.n }.min() == 4 && { self.n }.max() == 4");
    check_inv("{ self.n + 3, self.n - 2, self.n }.min() == 2");
    check_inv("{ self.n + 3, self.n - 2, self.n }.max() == 7");
    check_inv("self.qs.elements().min() == 1 && self.qs.elements().max() == 5");
    check_inv("self.ss.flatten().min() == 1 && self.ss.flatten().max() == 9");
    check_inv("(choose x in self.s { all y in self.s { x <= y } }) == 1");
    check_inv("(choose x in self.s { all y in self.s { y <= x } }) == 7");
}

#[test]
fn lazy_min_and_max_preserve_exact_empty_and_filter_errors() {
    expect_inv_error("{ k for k in self.s if k > 99 }.min() == 0", "min of an empty set");
    expect_inv_error("{ k for k in self.s if k > 99 }.max() == 0", "max of an empty set");
    expect_inv_error("(5..=3).min() == 0", "min of an empty set");
    expect_inv_error("(5..5).max() == 0", "max of an empty set");
    // Exclusive range with `hi == i64::MIN` must fail as empty, never underflow `hi - 1`.
    expect_inv_error("(0..(-9223372036854775807 - 1)).max() == 0", "max of an empty set");
    expect_inv_error("self.qs.elements().min() == 0", "min of an empty set");
    expect_inv_error("self.ss.flatten().max() == 0", "max of an empty set");
    // Fallible filter MUST NOT early-exit at `x = 0` or `x = 1` and hide `10 / 0`.
    expect_inv_error(
        "{ x for x in {1, 0} if x == 1 || 10 / x > 0 }.min() == 1",
        "division by zero",
    );
    expect_inv_error("{ x for x in {0, 1} if 10 / x > 0 }.min() == 1", "division by zero");
    // Set literal evaluates every element left-to-right.
    expect_inv_error("{ 1, 10 / self.z }.min() == 1", "division by zero");
}

#[test]
fn unified_emptiness_and_disjointness_parity_and_errors() {
    // Disjointness & difference-emptiness on compound, integer, and always-bitset domains.
    check_inv("!(self.rows_a & self.rows_b).is_empty()");
    check_inv("(self.rows_a & {Row { k: 9, v: 9 }}).is_empty()");
    check_inv("(self.rows_a - self.rows_a).is_empty()");
    check_inv("!(self.rows_a - self.rows_b).is_empty()");
    check_inv("!(self.s & self.t).is_empty() && (self.s & {8, 9}).is_empty()");
    check_inv("!(self.cs & self.ct).is_empty() && (self.cs & {Blue}).is_empty()");
    check_inv("(self.cs - {Red, Green, Blue}).is_empty()");
    // Left operand of `&&` / `||` / `==>` (regression for binary left-chain loop).
    check_inv("(self.rows_a & {Row { k: 9, v: 9 }}).is_empty() && !self.rows_a.is_empty()");
    check_inv("!self.cs.is_empty() && !(self.cs & self.ct).is_empty()");
    // All syntactic forms of emptiness.
    check_inv("self.qs.elements() != {} && self.empty_q.elements() == {}");
    check_inv("self.qs.elements().len() > 0 && self.empty_q.elements().len() == 0");
    check_inv("self.ss.flatten() != {} && self.empty_ss.flatten().is_empty()");
    check_inv("self.m.keys() != {} && self.m.keys().len() == 3 && !self.m.keys().is_empty()");
    check_inv("(1..=self.n) != {} && (self.n..=1) == {} && (self.n..self.n).is_empty()");
    check_inv("{ let e: Set<Int> = {}; maps(self.s, self.t) != {} && maps(self.s, e) == {} }");
    check_inv("{ let e: Set<Int> = {}; maps(e, e) != {} && self.s.subsets() != {} }");
    check_inv("((1..=3) & (3..=5)) != {} && ((1..=3) & (4..=5)) == {}");
    check_inv("((1..3) & (3..5)).is_empty() && !((1..4) & (3..5)).is_empty()");
    check_inv("{ x for x in self.s if x > 10 }.is_empty()");
    check_inv("!{ x for x in self.s if x > 5 }.is_empty()");
    check_inv("({ x for x in self.s if x > 10 } | { x for x in self.t if x > 10 }).is_empty()");
    check_inv("!({ x for x in self.s if x > 5 } | self.t).is_empty()");
    // Sharpness: fallible filter in `SetOf.is_empty()` MUST NOT short-circuit past `10 / 0`.
    expect_inv_error(
        "{ x for x in {1, 0} if x == 1 || 10 / x == 1 }.is_empty()",
        "division by zero",
    );
    expect_inv_error("{ 10 / x for x in {1, 0} }.is_empty()", "division by zero");
    expect_inv_error("({1} & { 10 / self.z }).is_empty()", "division by zero");
    expect_inv_error("({1} | { 10 / self.z }).is_empty()", "division by zero");
}

/// #122: `(A & B).is_empty()` on two built sets (one `Op2::Disjoint`) reaches the same states,
/// verdicts and traces as asking whether each element of `A` is `in` `B`, on both backends.
/// The universes cover heap sets of compound values, unboxed small int sets next to heap int
/// sets, mixed variants (`NoneV` packs into a small set, `SomeV(_)` does not), a bitset type,
/// and sizes that both probe and merge.
#[test]
fn built_set_disjointness_matches_a_membership_oracle() {
    let universes = [
        (
            "Row",
            "{ Row { k: 0, v: 0 }, Row { k: 1, v: 0 }, Row { k: 2, v: 1 }, Row { k: 9, v: 9 } }",
        ),
        ("Int", "{ 0, 3, 55, 56, 1000 }"),
        ("Opt", "{ NoneV, SomeV(0), SomeV(1), SomeV(1099511627776) }"),
        ("Color", "{ Red, Green, Blue }"),
    ];
    let model = |elem: &str, universe: &str, apart: &str, meet: &str, holds: &str| {
        format!(
            "type Color = | Red | Green | Blue
            struct Row {{ k: Int, v: Int }}
            type Opt = | NoneV | SomeV(Int)
            struct State {{ a: Set<{elem}>, b: Set<{elem}>, n: Int }}
            impl State {{
                action init() -> State {{ State {{ a: {{}}, b: {{}}, n: 0 }} }}
                fn apart(self) -> Bool {{ {apart} }}
                fn meet(self) -> Bool {{ {meet} }}
                action next(self) -> State {{
                    any x in {universe} {{
                        any {{
                            {{ require self.apart(); Self {{ ..self, a: self.a | {{x}} }} }},
                            Self {{ ..self, b: self.b | {{x}} }},
                            {{
                                require self.meet() && self.n < 2;
                                Self {{ ..self, a: self.a - {{x}}, n: self.n + 1 }}
                            }},
                            Self {{ ..self, b: self.b - {{x}} }},
                        }}
                    }}
                }}
                fn holds(self) -> Bool {{ {holds} }}
            }}
            model m {{
                init = State::init;
                next = State::next;
                invariants = [State::holds];
                deadlock = false;
            }}"
        )
    };
    let lowered = ("(self.a & self.b).is_empty()", "!(self.a & self.b).is_empty()");
    let oracle = ("all x in self.a { !(x in self.b) }", "exists x in self.a { x in self.b }");
    for (elem, universe) in universes {
        // Complementary everywhere, so this holds; the second fails once `n` reaches 2.
        for holds in ["self.apart() != self.meet()", "self.apart() || self.n < 2"] {
            let mut reports = Vec::new();
            for (apart, meet) in [lowered, oracle] {
                let source = model(elem, universe, apart, meet, holds);
                for backend in BOTH {
                    let report = run(&source, backend);
                    reports.push((apart, backend, report.outcome, report.distinct));
                }
            }
            let (_, _, outcome, distinct) = &reports[0];
            match holds {
                "self.apart() != self.meet()" => assert_eq!(*outcome, Outcome::Ok, "{elem}"),
                _ => assert!(
                    matches!(outcome, Outcome::InvariantViolated { .. }),
                    "{elem}: {outcome:?}"
                ),
            }
            assert!(*distinct > 50, "{elem} `{holds}`: {distinct}");
            for (apart, backend, o, d) in &reports[1..] {
                assert_eq!(o, outcome, "{elem} `{holds}` `{apart}` on {backend:?}");
                assert_eq!(d, distinct, "{elem} `{holds}` `{apart}` on {backend:?}");
            }
        }
    }
    // Operands are still evaluated left to right, so the left one's error comes first.
    expect_inv_error(
        "({ x for x in self.s if 10 / self.z > 0 } & self.t).is_empty()",
        "division by zero",
    );
    expect_inv_error(
        "({ x for x in self.s if 10 / self.z > 0 } & { x for x in self.t if self.m[x] > 0 }).is_empty()",
        "division by zero",
    );
    expect_inv_error(
        "!(self.t & { x for x in self.s if 10 / self.z > 0 }).is_empty()",
        "division by zero",
    );
}

#[test]
fn identity_filtered_setof_len_and_count_parity() {
    check_inv("{ x for x in self.s if x > 2 }.len() == 3");
    check_inv("{ x for x in self.s if x > 99 }.len() == 0");
    check_inv("{ x for x in self.s }.len() == 4");
    check_inv("{ k for k: Key }.len() == 4");
    check_inv("{ k for k: Key if k % 2 == 0 }.len() == 2");
    check_inv("self.s.count(fn(x) { x > 2 }) == 3");
    check_inv("self.s.count(fn(x) { x % 2 == 0 }) == 0");
    check_inv("{ x for x in self.qs.elements() if x >= 3 }.len() == 2");
    check_inv("{ x for x in self.ss.flatten() if x >= 2 }.len() == 3");
    expect_inv_error("{ x for x in {1, 0} if 10 / x > 0 }.len() == 1", "division by zero");
}

#[test]
fn membership_streaming_parity_and_errors() {
    check_inv("3 in self.qs.elements() && !(9 in self.qs.elements())");
    check_inv("3 in self.sched() && !(9 in self.sched())");
    check_inv("9 in self.ss.flatten() && !(4 in self.ss.flatten())");
    check_inv("3 in self.m.keys() && !(2 in self.m.keys())");
    check_inv("2 in self.km.keys() && !(9 in self.km.keys())");
    check_inv("5 in { x for x in self.s if x > 3 } && !(1 in { x for x in self.s if x > 3 })");
    check_inv("5 in self.gt_set(3) && !(1 in self.gt_set(3))");
    // Struct, Ctor, Tuple, and Domain::Type Cartesian products (including out-of-range Key).
    check_inv("Row { k: 2, v: 3 } in { Row { k, v } for k: Key, v in self.t }");
    check_inv("!(Row { k: 99, v: 3 } in { Row { k, v } for k: Key, v in self.t })");
    check_inv("Row { k: 3, v: 6 } in { Row { k, v } for k in self.s, v in self.t if k < v }");
    check_inv("!(Row { k: 7, v: 2 } in { Row { k, v } for k in self.s, v in self.t if k < v })");
    check_inv("SomeV(3) in { SomeV(x) for x in self.s if x > 1 }");
    check_inv("!(NoneV in { SomeV(x) for x in self.s if x > 1 })");
    check_inv("(3, 3) in { (x, x) for x in self.s } && !((3, 5) in { (x, x) for x in self.s })");
    // Set algebra on compound, int, and bitset domains.
    check_inv("Row { k: 4, v: 40 } in (self.rows_a | self.rows_b)");
    check_inv("Row { k: 2, v: 20 } in (self.rows_a & self.rows_b)");
    check_inv("!(Row { k: 1, v: 10 } in (self.rows_a & self.rows_b))");
    check_inv("Row { k: 1, v: 10 } in (self.rows_a - self.rows_b)");
    check_inv("!(Row { k: 2, v: 20 } in (self.rows_a - self.rows_b))");
    check_inv(
        "Red in (self.cs | self.ct) && Green in (self.cs & self.ct) && Red in (self.cs - self.ct)",
    );
    // Error preservation: fallible filter in SetOf & fallible RHS in set algebra must still fail.
    expect_inv_error("1 in { x for x in {0, 1} if 10 / x == 10 }", "division by zero");
    expect_inv_error("1 in ({1} | { 10 / self.z })", "division by zero");
    expect_inv_error("9 in ({1} & { 10 / self.z })", "division by zero");
    expect_inv_error("9 in ({1} - { 10 / self.z })", "division by zero");
}

#[test]
fn unordered_consumers_and_lazy_subset_parity() {
    check_inv(
        "all x in self.qs.elements() { x >= 1 } && exists x in self.qs.elements() { x == 5 }",
    );
    check_inv("all x in self.ss.flatten() { x >= 1 } && exists x in self.ss.flatten() { x == 9 }");
    check_inv("all x in { a for a in self.s if a > 2 }, y in self.t { x + y >= 5 }");
    check_inv("all p in { (a, b) for a: Key, b: Key if a < b } { p.0 < p.1 }");
    check_inv("all x in self.sched() { x in self.s }");
    check_inv("self.qs.elements() <= self.s && !(self.ss.flatten() <= self.s)");
    check_inv("{ x for x in self.s if x < 5 } <= (1..=4)");
    check_inv("self.s <= (1..=7) && !(self.s <= (1..7)) && {} <= (5..=1)");
    check_inv("(2..=3) <= (1..=4) && !((2..=5) <= (1..=4)) && (5..=1) <= (2..=1)");
    check_inv("{1, 3} <= self.m.keys() && !({1, 2} <= self.m.keys())");
    check_inv("self.rows_a <= (self.rows_a | self.rows_b)");
    check_inv("({Row { k: 2, v: 20 }} | {Row { k: 1, v: 10 }}) <= self.rows_a");
    check_inv("{Row { k: 2, v: 20 }} <= (self.rows_a & self.rows_b)");
    check_inv("{Red, Green} <= self.cs && !({Red, Blue} <= self.cs)");
    check_inv("{ x for x in self.qs.elements() if x > 1 } == {3, 5}");
    check_inv("{ x for x in self.ss.flatten() if x % 2 == 1 } == {1, 5, 9}");
}

#[test]
fn each_bind_preserves_exact_canonical_bfs_order_and_errors() {
    // First violating successor must follow strict canonical order across filtered SetOf,
    // general `A - B`, `(lo..=hi) - S - {x}`, and swapped-size `A & B`.
    let make = |domain: &str| {
        format!(
            "struct State {{ done: Bool, picked: Int }}
            impl State {{
                action init() -> State {{ State {{ done: false, picked: 0 }} }}
                action next(self) -> State {{
                    require !self.done;
                    any x in {domain} {{
                        Self {{ done: true, picked: x }}
                    }}
                }}
                fn small(self) -> Bool {{ self.picked < 4 }}
            }}
            model m {{
                init = State::init;
                next = State::next;
                invariants = [State::small];
                deadlock = false;
            }}"
        )
    };
    for (domain, expected_first) in [
        ("{ k for k in {1, 3, 4, 6, 8} if k % 2 == 0 }", 4),
        ("(1..=7) - {2, 4} - {1}", 5),
        ("{1, 2, 3, 4, 5, 6, 7} & {4, 6}", 4),
        ("{4, 6} & {1, 2, 3, 4, 5, 6, 7}", 4),
    ] {
        for backend in BOTH {
            let report = run(&make(domain), backend);
            let Outcome::InvariantViolated { trace, .. } = report.outcome else {
                panic!("{domain} on {backend:?}: expected violation, got {:?}", report.outcome);
            };
            assert_eq!(trace.len(), 2);
            assert_eq!(trace[1].fields[1], Value::Int(expected_first), "{domain} on {backend:?}");
        }
    }
    // Fallible filter in `each_bind` must still raise error even if `choose` matches early.
    expect_inv_error(
        "(choose x in { y for y in {1, 0} if y == 1 || 10 / y > 0 } { x == 1 }) == 1",
        "division by zero",
    );
}

#[test]
fn build_limit_contracts_are_preserved_by_lazy_lowerings() {
    let over = MAX_ELEMENTS as i64 + 1;
    let check_limit = |n: i64, holds: &str| -> (Outcome, Outcome) {
        let source = format!(
            "struct State {{ done: Bool, n: Int, s: Set<Int> }}
            impl State {{
                action init() -> State {{ State {{ done: false, n: {n}, s: {{1, 2}} }} }}
                action next(self) -> State {{ require !self.done; Self {{ ..self, done: true }} }}
                fn holds(self) -> Bool {{ !self.done || ({holds}) }}
            }}
            model m {{
                init = State::init;
                next = State::next;
                invariants = [State::holds];
                deadlock = false;
            }}"
        );
        (run(&source, Backend::MachineCode).outcome, run(&source, Backend::Vm).outcome)
    };
    let assert_err = |n: i64, holds: &str, expected: &str| {
        let (mc, vm) = check_limit(n, holds);
        for (name, outcome) in [("MachineCode", mc), ("Vm", vm)] {
            match outcome {
                Outcome::Error { message, .. } => {
                    assert!(
                        message.contains(expected),
                        "`{holds}` on {name}: expected `{expected}` in `{message}`"
                    );
                }
                other => panic!("`{holds}` on {name}: expected error `{expected}`, got {other:?}"),
            }
        }
    };

    // O(1) range, maps, subsets build-limit contracts under lazy consumers.
    assert_err(over, "(1..=self.n) == {}", "has more elements than spock builds");
    assert_err(over, "(1..=self.n).min() == 1", "has more elements than spock builds");
    assert_err(over, "(1..=self.n).max() == self.n", "has more elements than spock builds");
    assert_err(over, "((1..=self.n) & self.s).is_empty()", "has more elements than spock builds");
    assert_err(over, "self.s <= (1..=self.n)", "has more elements than spock builds");
    assert_err(over, "(1..=self.n) <= self.s", "has more elements than spock builds");
    assert_err(
        over,
        "(choose x in (1..=self.n) - self.s { true }) == 3",
        "has more elements than spock builds",
    );
    assert_err(21, "(1..=self.n).subsets() == {}", "more than spock builds (2^20)");
    assert_err(25, "maps(1..=self.n, {0, 1}) == {}", "more such maps than spock builds");

    // Machine-code fast check of `SetOf.len()` / `.min()` limit over an unbounded range.
    let (mc, _) = check_limit(over, "{ y for y in 1..=self.n }.len() == self.n");
    assert!(
        matches!(mc, Outcome::Error { ref message, .. } if message.contains("this set has more elements than spock builds")),
        "expected SetOf build limit, got {mc:?}"
    );
    let (mc_min, _) = check_limit(over, "{ y for y in 1..=self.n }.min() == 1");
    assert!(
        matches!(mc_min, Outcome::Error { ref message, .. } if message.contains("this set has more elements than spock builds")),
        "expected SetOf.min build limit, got {mc_min:?}"
    );
    // Filtered unbounded range with only 2 matching elements MUST pass!
    let (mc_ok, _) = check_limit(over, "{ y for y in 1..=self.n if y % 16777216 == 1 }.len() == 2");
    assert_eq!(mc_ok, Outcome::Ok);
}

#[test]
fn dependent_domain_errors_are_preserved_in_quantifiers_and_emptiness() {
    let make = |holds: &str| {
        format!(
            "struct State {{ done: Bool, qs: Seq<Int> }}
            impl State {{
                action init() -> State {{ State {{ done: false, qs: [1, 0] }} }}
                action next(self) -> State {{ require !self.done; Self {{ ..self, done: true }} }}
                fn holds(self) -> Bool {{ !self.done || ({holds}) }}
            }}
            model m {{
                init = State::init;
                next = State::next;
                invariants = [State::holds];
                deadlock = false;
            }}"
        )
    };
    for holds in [
        // Canonical set of [1, 0] is {0, 1}; x = 0 hits 10 / 0 before x = 1 can short-circuit.
        "exists x in self.qs.elements(), y in {10 / x} { y == 10 }",
        "all x in self.qs.elements(), y in {10 / x} { y == 99 }",
        "exists x in [{1}, {0}].elements().flatten(), y in {10 / x} { y == 10 }",
        "all x in [{1}, {0}].elements().flatten(), y in {10 / x} { y == 99 }",
        // Multi-binder SetOf.is_empty() must not short-circuit on x = 1 or x = -1 past 10 / 0.
        "{ (x, y) for x in [1, 0].elements(), y in {10 / x} }.is_empty()",
        "!{ (x, y) for x in [1, 0].elements(), y in {10 / x} }.is_empty()",
        "{ (x, y) for x in {-1, 0}, y in {10 / x} }.is_empty()",
        "!{ (x, y) for x in {-1, 0}, y in {10 / x} }.is_empty()",
    ] {
        let source = make(holds);
        for backend in BOTH {
            let report = run(&source, backend);
            match report.outcome {
                Outcome::Error { message, .. } => {
                    assert!(
                        message.contains("division by zero"),
                        "`{holds}` on {backend:?}: expected division by zero, got `{message}`"
                    );
                }
                other => panic!("`{holds}` on {backend:?}: expected error, got {other:?}"),
            }
        }
    }
}

#[test]
fn cartesian_membership_enforces_exact_build_limit_and_empty_factors() {
    let make = |a_hi: i64, b_hi: i64, c_hi: i64, holds: &str| {
        format!(
            "struct Pair {{ a: Int, b: Int }}
            type Tagged = | Empty | Two(Int, Int) | Three(Int, Int, Int)
            struct State {{ done: Bool, a: Set<Int>, b: Set<Int>, c: Set<Int> }}
            impl State {{
                action init() -> State {{
                    State {{
                        done: false,
                        a: 1..={a_hi},
                        b: 1..={b_hi},
                        c: 1..={c_hi},
                    }}
                }}
                action next(self) -> State {{ require !self.done; Self {{ ..self, done: true }} }}
                fn holds(self) -> Bool {{ !self.done || ({holds}) }}
            }}
            model m {{
                init = State::init;
                next = State::next;
                invariants = [State::holds];
                deadlock = false;
            }}"
        )
    };
    let assert_ok = |a_hi: i64, b_hi: i64, c_hi: i64, holds: &str| {
        let source = make(a_hi, b_hi, c_hi, holds);
        for backend in BOTH {
            let report = run(&source, backend);
            assert_eq!(report.outcome, Outcome::Ok, "`{holds}` failed on {backend:?}");
            assert_eq!(report.distinct, 2);
        }
    };
    let assert_limit = |a_hi: i64, b_hi: i64, c_hi: i64, holds: &str| {
        let source = make(a_hi, b_hi, c_hi, holds);
        for backend in BOTH {
            let report = run(&source, backend);
            match report.outcome {
                Outcome::Error { message, .. } => {
                    assert!(
                        message.contains("this set has more elements than spock builds"),
                        "`{holds}` on {backend:?}: expected build limit, got `{message}`"
                    );
                }
                other => panic!("`{holds}` on {backend:?}: expected build limit, got {other:?}"),
            }
        }
    };

    // Exact boundary: 4096^2 == 2^24 == MAX_ELEMENTS passes for Struct, Ctor, and reversed Tuple.
    assert_ok(
        4096,
        4096,
        1,
        "Pair { a: 4096, b: 1 } in { Pair { a, b } for a in self.a, b in self.b }",
    );
    assert_ok(
        4096,
        4096,
        1,
        "!(Pair { a: 0, b: 1 } in { Pair { a, b } for a in self.a, b in self.b })",
    );
    assert_ok(4096, 4096, 1, "Two(1, 4096) in { Two(a, b) for a in self.a, b in self.b }");
    assert_ok(4096, 4096, 1, "!(Empty in { Two(a, b) for a in self.a, b in self.b })");
    assert_ok(4096, 4096, 1, "(4096, 1) in { (b, a) for a in self.a, b in self.b }");

    // One past boundary: 4097^2 > 2^24 triggers the exact MAX_ELEMENTS build-limit error,
    // even when the probed element mismatches a field or constructor tag (matching main).
    assert_limit(
        4097,
        4097,
        1,
        "Pair { a: 1, b: 1 } in { Pair { a, b } for a in self.a, b in self.b }",
    );
    assert_limit(
        4097,
        4097,
        1,
        "Pair { a: -1, b: -1 } in { Pair { a, b } for a in self.a, b in self.b }",
    );
    assert_limit(4097, 4097, 1, "Two(1, 1) in { Two(a, b) for a in self.a, b in self.b }");
    assert_limit(4097, 4097, 1, "Empty in { Two(a, b) for a in self.a, b in self.b }");
    assert_limit(4097, 4097, 1, "(1, 1) in { (b, a) for a in self.a, b in self.b }");
    assert_limit(1, 1, 1, "(1, 1) in { (b, a) for a in 0..=4096, b in 0..=4096 }");

    // Empty factor: 0 * 50000, 50000 * 0, and 4097 * 4097 * 0 all have cardinality 0 (no error).
    assert_ok(
        0,
        50000,
        1,
        "!(Pair { a: 1, b: 1 } in { Pair { a, b } for a in self.a, b in self.b })",
    );
    assert_ok(
        50000,
        0,
        1,
        "!(Pair { a: 1, b: 1 } in { Pair { a, b } for a in self.a, b in self.b })",
    );
    assert_ok(
        4097,
        4097,
        0,
        "!(Three(1, 1, 1) in { Three(a, b, c) for a in self.a, b in self.b, c in self.c })",
    );
}

#[test]
fn map_probe_preserves_fallible_map_errors_when_left_set_is_empty() {
    let make = |holds: &str| {
        format!(
            "type Key = 1..=3;
            struct State {{ done: Bool, z: Int, empty_s: Set<Int>, km: Map<Key, Int> }}
            impl State {{
                action init() -> State {{
                    State {{ done: false, z: 0, empty_s: {{}}, km: {{1 -> 10, 2 -> 20, 3 -> 30}} }}
                }}
                action next(self) -> State {{ require !self.done; Self {{ ..self, done: true }} }}
                fn holds(self) -> Bool {{ !self.done || ({holds}) }}
            }}
            model m {{
                init = State::init;
                next = State::next;
                invariants = [State::holds];
                deadlock = false;
            }}"
        )
    };
    // Slotted-map positive/negative checks including empty dynamic LHS.
    for holds in [
        "self.empty_s <= self.km.keys()",
        "{1, 2} <= self.km.keys() && !({1, 9} <= self.km.keys())",
        "2 in self.km.keys() && !(9 in self.km.keys())",
    ] {
        let source = make(holds);
        for backend in BOTH {
            let report = run(&source, backend);
            assert_eq!(report.outcome, Outcome::Ok, "`{holds}` failed on {backend:?}");
        }
    }
    // Fallible map RHS must still evaluate and fail even when the left set is empty.
    for holds in [
        "{} <= ({ 1 -> 10 / self.z }).keys()",
        "self.empty_s <= ({ 1 -> 10 / self.z }).keys()",
        "{1, 2} <= ({ 1 -> 10 / self.z }).keys()",
        "1 in ({ 1 -> 10 / self.z }).keys()",
    ] {
        let source = make(holds);
        for backend in BOTH {
            let report = run(&source, backend);
            match report.outcome {
                Outcome::Error { message, .. } => {
                    assert!(
                        message.contains("division by zero"),
                        "`{holds}` on {backend:?}: expected division by zero, got `{message}`"
                    );
                }
                other => panic!("`{holds}` on {backend:?}: expected error, got {other:?}"),
            }
        }
    }
}
