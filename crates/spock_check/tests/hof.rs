//! End-to-end tests for defunctionalized higher-order functions (`fn(A..) -> R`, closures,
//! first-class named functions, captures, recursion, closures in `State`, BFS, JIT, fmt).

use spock_engine::{Options, Outcome, check};
use spock_ir::Program;

fn load(source: &str, model: &str) -> Program {
    spock_types::load("hof.spock", source, Some(model))
        .unwrap_or_else(|d| panic!("{}", d.render("hof.spock", source)))
}

fn check_ok(source: &str, model: &str) -> spock_engine::Report {
    let program = load(source, model);
    let report = check(&program, &Options { workers: 1, progress: false, ..Options::default() });
    assert_eq!(report.outcome, Outcome::Ok, "unexpected outcome: {report:?}");
    report
}

#[test]
fn closures_captures_currying_recursion_and_state_equality() {
    let src = r#"
fn double(x: Int) -> Int {
    x * 2
}

fn apply(f: fn(Int) -> Int, x: Int) -> Int {
    f(x)
}

fn apply_n(f: fn(Int) -> Int, n: Int, x: Int) -> Int {
    if n <= 0 { x } else { apply_n(f, n - 1, f(x)) }
}

fn fold_ints(xs: Seq<Int>, acc: Int, f: fn(Int, Int) -> Int) -> Int {
    if xs.len() == 0 { acc } else { fold_ints(xs.tail(), f(acc, xs.head()), f) }
}

fn make_adder(k: Int) -> fn(Int) -> Int {
    fn(x) { x + k }
}

fn curry_add() -> fn(Int) -> fn(Int) -> Int {
    fn(x) { fn(y) { x + y } }
}

fn thunk(v: Int) -> fn() -> Int {
    fn() { v }
}

struct State {
    op: fn(Int) -> Int,
    x: Int,
    ops_seen: Set<fn(Int) -> Int>,
}

impl State {
    action init() -> State {
        let f = make_adder(1);
        State { op: f, x: 0, ops_seen: {f} }
    }

    action step_apply(self) -> State {
        require self.x < 6;
        let next_x = self.op(self.x);
        State { op: self.op, x: next_x, ops_seen: self.ops_seen }
    }

    action switch_to_double(self) -> State {
        require self.x < 3;
        State { op: double, x: self.x, ops_seen: self.ops_seen | {double} }
    }

    action switch_to_add2(self) -> State {
        require self.x < 4;
        let g = make_adder(2);
        State { op: g, x: self.x, ops_seen: self.ops_seen | {g} }
    }

    action next(self) -> State {
        any { self.step_apply(), self.switch_to_double(), self.switch_to_add2(), }
    }

    fn decidable_equality(self) -> Bool {
        make_adder(1) == make_adder(1)
        && make_adder(1) != make_adder(2)
        && double == double
        && double != make_adder(1)
    }

    fn higher_order_ops(self) -> Bool {
        apply_n(fn(n) { n + 1 }, 4, self.x) == self.x + 4
        && fold_ints([1, 2, 3, 4], 0, fn(a, b) { a + b }) == 10
        && curry_add()(3)(4) == 7
        && thunk(42)() == 42
        && apply(fn(n) { n + self.x }, 10) == self.x + 10
        && (self.op)(self.x) == self.op(self.x)
    }

    fn bounded(self) -> Bool {
        self.x >= 0 && self.x <= 10 && self.ops_seen.len() <= 3
    }
}

model m {
    init = State::init;
    next = State::next;
    invariants = [
        State::decidable_equality,
        State::higher_order_ops,
        State::bounded,
    ];
    deadlock = false;
}
"#;
    let report = check_ok(src, "m");
    assert_eq!(report.distinct, 33);
}

#[test]
fn mutual_recursion_through_closure_and_hof() {
    let src = r#"
fn double(x: Int) -> Int {
    x * 2
}

fn apply_n(f: fn(Int) -> Int, n: Int, x: Int) -> Int {
    if n <= 0 { x } else { apply_n(f, n - 1, f(x)) }
}

struct State {
    x: Int,
}

impl State {
    action init() -> State {
        State { x: 1 }
    }

    action next(self) -> State {
        require self.x == 1;
        // Closure body calls `apply_n`, creating a cycle `__apply_0 <-> apply_n`.
        let quad: fn(Int) -> Int = fn(v) { apply_n(double, 2, v) };
        State { x: apply_n(quad, 2, self.x) }
    }

    fn ok(self) -> Bool {
        self.x == 1 || self.x == 16
    }
}

model m {
    init = State::init;
    next = State::next;
    invariants = [State::ok];
    deadlock = false;
}
"#;
    let report = check_ok(src, "m");
    assert_eq!(report.distinct, 2);
}

#[test]
fn closure_type_errors_are_reported() {
    // Missing parameter type annotation with no expected fn type.
    let unannotated = r#"
struct State {
    x: Int,
}

impl State {
    action init() -> State {
        let f = fn(x) { x + 1 };
        State { x: f(1) }
    }

    action next(self) -> State {
        self
    }
}

model m {
    init = State::init;
    next = State::next;
}
"#;
    let err = spock_types::load("hof.spock", unannotated, Some("m")).unwrap_err();
    assert!(err.render("hof.spock", unannotated).contains("needs a type annotation"));

    // Wrong arity against expected fn type.
    let wrong_arity = r#"
fn apply(f: fn(Int) -> Int, x: Int) -> Int {
    f(x)
}

struct State {
    x: Int,
}

impl State {
    action init() -> State {
        State { x: apply(fn(a, b) { a + b }, 1) }
    }

    action next(self) -> State {
        self
    }
}

model m {
    init = State::init;
    next = State::next;
}
"#;
    let err = spock_types::load("hof.spock", wrong_arity, Some("m")).unwrap_err();
    assert!(err.render("hof.spock", wrong_arity).contains("expected a function of 1 parameter"));
}

#[test]
fn unguarded_enumeration_of_fn_types_is_rejected() {
    let quant_fn = r#"
fn inc(x: Int) -> Int { x + 1 }
struct State { f: fn(Int) -> Int }
impl State {
    action init() -> State { State { f: inc } }
    action next(self) -> State { self }
    fn ok(self) -> Bool { all f: fn(Int) -> Int { f(0) == 1 } }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; }
"#;
    let err = spock_types::load("hof.spock", quant_fn, Some("m")).unwrap_err();
    assert!(err.render("hof.spock", quant_fn).contains("cannot be enumerated"));

    let any_fn = r#"
fn inc(x: Int) -> Int { x + 1 }
struct State { f: fn(Int) -> Int }
impl State {
    action init() -> State { any f: fn(Int) -> Int { State { f } } }
    action next(self) -> State { self }
}
model m { init = State::init; next = State::next; }
"#;
    let err = spock_types::load("hof.spock", any_fn, Some("m")).unwrap_err();
    assert!(err.render("hof.spock", any_fn).contains("cannot be enumerated"));

    let option_fn = r#"
fn inc(x: Int) -> Int { x + 1 }
struct State { f: Option<fn(Int) -> Int> }
impl State {
    action init() -> State { State { f: Some(inc) } }
    action next(self) -> State { self }
    fn ok(self) -> Bool { all o: Option<fn(Int) -> Int> { true } }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; }
"#;
    let err = spock_types::load("hof.spock", option_fn, Some("m")).unwrap_err();
    assert!(err.render("hof.spock", option_fn).contains("cannot be enumerated"));
}

#[test]
fn shadowed_outer_locals_are_not_overcaptured_by_closures() {
    let src = r#"
fn make(x: Int) -> fn(Int) -> Int {
    fn(y) {
        let x = y + 1;
        x * 2
    }
}

struct State {
    f0: fn(Int) -> Int,
    f1: fn(Int) -> Int,
}

impl State {
    action init() -> State {
        State { f0: make(0), f1: make(1) }
    }

    action next(self) -> State {
        self
    }

    fn ok(self) -> Bool {
        self.f0 == self.f1 && self.f0(4) == 10
    }
}

model m {
    init = State::init;
    next = State::next;
    invariants = [State::ok];
}
"#;
    let report = check_ok(src, "m");
    assert_eq!(report.distinct, 1);
}

#[test]
fn spec_fn_isolation_blocks_closures_and_fn_refs_without_false_positives() {
    let closure_bypass = r#"
spec fn secret(x: Int) -> Int { x + 1 }
struct S { x: Int }
impl S {
    action init() -> S { S { x: 0 } }
    action step(self) -> S {
        let f: fn(Int) -> Int = fn(n) { secret(n) };
        S { x: f(self.x) }
    }
}
model m { init = S::init; next = S::step; }
"#;
    let err = spock_types::load("hof.spock", closure_bypass, Some("m")).unwrap_err();
    assert!(err.render("hof.spock", closure_bypass).contains("spec fn"));

    let fn_ref_bypass = r#"
spec fn secret(x: Int) -> Int { x + 1 }
struct S { x: Int }
impl S {
    action init() -> S { S { x: 0 } }
    action step(self) -> S {
        let f: fn(Int) -> Int = secret;
        S { x: f(self.x) }
    }
}
model m { init = S::init; next = S::step; }
"#;
    let err = spock_types::load("hof.spock", fn_ref_bypass, Some("m")).unwrap_err();
    assert!(err.render("hof.spock", fn_ref_bypass).contains("spec fn"));

    let clean_plus_inv_spec = r#"
spec fn secret(x: Int) -> Int { x + 10 }
struct S { x: Int }
impl S {
    action init() -> S { S { x: 0 } }
    action step(self) -> S {
        require self.x < 2;
        let f: fn(Int) -> Int = fn(n) { n + 1 };
        S { x: f(self.x) }
    }
    fn ok(self) -> Bool {
        let g: fn(Int) -> Int = fn(n) { secret(n) };
        g(self.x) >= 10 && self.x <= 2
    }
}
model m { init = S::init; next = S::step; invariants = [S::ok]; deadlock = false; }
"#;
    let report = check_ok(clean_plus_inv_spec, "m");
    assert_eq!(report.distinct, 3);
}
