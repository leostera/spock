use spock_engine::{Options, Outcome, check};
use spock_ir::Program;

fn load(source: &str, model: &str) -> Program {
    spock_types::load("ergonomics.spock", source, Some(model))
        .unwrap_or_else(|d| panic!("{}", d.render("ergonomics.spock", source)))
}

fn check_ok(source: &str, model: &str) -> spock_engine::Report {
    let program = load(source, model);
    let report = check(&program, &Options { workers: 1, progress: false, ..Options::default() });
    assert_eq!(report.outcome, Outcome::Ok, "unexpected outcome: {report:?}");
    report
}

fn type_error(source: &str) -> String {
    let full = format!(
        "{source}\nstruct __Dummy {{ v: Int }}\nimpl __Dummy {{ action init() -> __Dummy {{ __Dummy {{ v: 0 }} }} action step(self) -> __Dummy {{ self }} }}\nmodel __M {{ init = __Dummy::init(); next = __Dummy::step; }}\n"
    );
    match spock_types::load("ergonomics.spock", &full, Some("__M")) {
        Ok(_) => panic!("expected type error, but spec succeeded"),
        Err(d) => d.message,
    }
}

#[test]
fn fn_closure_syntax_captures_and_patterns() {
    let src = r#"
struct Pair { a: Int, b: Int }
struct S { v: Int }

fn apply(f: fn(Int) -> Int, x: Int) -> Int {
    f(x)
}

fn apply_pair(f: fn((Int, Int)) -> Int, p: (Int, Int)) -> Int {
    f(p)
}

fn apply_struct(f: fn(Pair) -> Int, p: Pair) -> Int {
    f(p)
}

fn make_adder(k: Int) -> fn(Int) -> Int {
    fn(x: Int) -> Int { x + k }
}

fn thunk(f: fn() -> Int) -> Int {
    f()
}

impl S {
    action init() -> S {
        let add3 = make_adder(3);
        let a = apply(fn(x) { x * 2 }, 5);
        let b = apply(add3, 4);
        let c = apply_pair(fn((x, y)) { x + y }, (10, 20));
        let d = apply_struct(fn(Pair { a, b }) { a - b }, Pair { a: 9, b: 2 });
        let e = thunk(fn() { 1 });
        S { v: a + b + c + d + e }
    }
    action step(self) -> S {
        self
    }
    fn ok(self) -> Bool { self.v == 55 }
}

model M {
    init = S::init;
    next = S::step;
    invariants = [S::ok];
}
"#;
    let report = check_ok(src, "M");
    assert_eq!(report.distinct, 1);
}

#[test]
fn struct_destructuring_in_let_match_and_require_let() {
    let src = r#"
struct Point { x: Int, y: Int }
struct State { p: Point, opt: Option<Point>, sum: Int }

fn score(p: Point) -> Int {
    let Point { x, y } = p;
    let Point { x: x2, .. } = p;
    match p {
        Point { x: 0, y } => y,
        Point { x, y: 0 } => x,
        Point { x, y } => x + y + x2 + x - x,
    }
}

impl State {
    action init() -> State {
        let p = Point { x: 2, y: 3 };
        State { p, opt: Some(Point { x: 4, y: 5 }), sum: score(p) }
    }

    action consume(self) -> State {
        require let Some(Point { x, .. }) = self.opt;
        let State { p: Point { y, .. }, .. } = self;
        State { ..self, opt: None, sum: self.sum + x + y }
    }
    fn valid(self) -> Bool { self.sum == 7 || self.sum == 14 }
}

model M {
    init = State::init;
    next = State::consume;
    deadlock = false;
    invariants = [State::valid];
}
"#;
    let report = check_ok(src, "M");
    assert_eq!(report.distinct, 2);
}

#[test]
fn struct_pattern_missing_field_is_rejected() {
    let src = r#"
struct Point { x: Int, y: Int }
fn f(p: Point) -> Int {
    let Point { x } = p;
    x
}
"#;
    let err = type_error(src);
    assert!(err.contains("doesn't say field y"), "expected missing field error, got {err}");
}

#[test]
fn match_guards_fallthrough_and_exhaustiveness() {
    let src = r#"
type Kind = Small(Int) | Big(Int);

fn classify(k: Kind) -> Int {
    match k {
        Small(n) if n < 0 => -1,
        Small(n) if n == 0 => 0,
        Small(n) => n,
        Big(n) if n > 100 => 100,
        Big(n) => n,
    }
}

struct S { out: Seq<Int> }
impl S {
    action init() -> S {
        S {
            out: [
                classify(Small(-5)),
                classify(Small(0)),
                classify(Small(7)),
                classify(Big(250)),
                classify(Big(42)),
            ]
        }
    }
    action step(self) -> S { self }
    fn ok(self) -> Bool { self.out == [-1, 0, 7, 100, 42] }
}

model M {
    init = S::init;
    next = S::step;
    invariants = [S::ok];
}
"#;
    let report = check_ok(src, "M");
    assert_eq!(report.distinct, 1);

    // Guarded-only match must fail exhaustiveness.
    let bad = r#"
fn bad(x: Int) -> Int {
    match x {
        n if n >= 0 => n,
        n if n < 0 => -n,
    }
}
"#;
    let err = type_error(bad);
    assert!(err.contains("doesn't cover"), "expected exhaustiveness error, got {err}");
}

#[test]
fn result_and_try_operator_for_result_and_option() {
    let src = r#"
fn safe_div(a: Int, b: Int) -> Result<Int, String> {
    if b == 0 {
        Err("div0")
    } else {
        Ok(a / b)
    }
}

fn pipeline(a: Int, b: Int, c: Int) -> Result<Int, String> {
    let x = safe_div(a, b)?;
    let y = safe_div(x + 10, c)?;
    Ok(y * 2)
}

fn inline_expr(a: Int, b: Int, c: Int) -> Result<Int, String> {
    let bonus = if b > 1 { safe_div(a, b)? } else { 0 };
    Ok(safe_div(a, c)? + bonus)
}

fn opt_chain(a: Option<Int>, b: Option<Int>) -> Option<Int> {
    let x = a?;
    Some(x + b?)
}

struct S {
    r1: Result<Int, String>,
    r2: Result<Int, String>,
    r3: Result<Int, String>,
    r4: Result<Int, String>,
    o1: Option<Int>,
    o2: Option<Int>,
}

impl S {
    action init() -> S {
        S {
            r1: pipeline(20, 2, 5),
            r2: pipeline(20, 0, 5),
            r3: inline_expr(12, 3, 4),
            r4: inline_expr(12, 3, 0),
            o1: opt_chain(Some(3), Some(4)),
            o2: opt_chain(Some(3), None),
        }
    }
    action step(self) -> S { self }
    fn ok(self) -> Bool {
        self.r1 == Ok(8)
            && self.r2 == Err("div0")
            && self.r3 == Ok(7)
            && self.r4 == Err("div0")
            && self.o1 == Some(7)
            && self.o2 == None
    }
}

model M {
    init = S::init;
    next = S::step;
    invariants = [S::ok];
}
"#;
    let report = check_ok(src, "M");
    assert_eq!(report.distinct, 1);
}

#[test]
fn try_operator_rejects_mismatched_error_and_non_result_fn() {
    let bad_ret = r#"
fn bad(x: Result<Int, String>) -> Int {
    let v = x?;
    v
}
"#;
    let err = type_error(bad_ret);
    assert!(err.contains("return `Result` or `Option`"), "got {err}");

    let bad_err = r#"
fn bad(x: Result<Int, Int>) -> Result<Int, String> {
    let v = x?;
    Ok(v)
}
"#;
    let err = type_error(bad_err);
    assert!(err.contains("cannot convert error type"), "got {err}");
}

#[test]
fn user_defined_result_type_shadows_builtin() {
    let src = r#"
type Result = Pass | Fail;
struct S { r: Result }
impl S {
    action init() -> S { S { r: Pass } }
    action step(self) -> S { S { r: Fail } }
    fn ok(self) -> Bool { self.r == Pass || self.r == Fail }
}
model M {
    init = S::init;
    next = S::step;
    invariants = [S::ok];
}
"#;
    let report = check_ok(src, "M");
    assert_eq!(report.distinct, 2);
}

#[test]
fn guards_destructuring_and_result_in_state_machine() {
    let src = r#"
struct Counter { n: Int }

fn inc_checked(c: Counter) -> Result<Counter, Int> {
    let Counter { n } = c;
    match n {
        x if x >= 5 => Err(x),
        x => Ok(Counter { n: x + 1 }),
    }
}

impl Counter {
    action init() -> Counter { Counter { n: 0 } }
    action step(self) -> Counter {
        match inc_checked(self) {
            Ok(next) => next,
            Err(_) => self,
        }
    }
    fn bounded(self) -> Bool { self.n >= 0 && self.n <= 5 }
}

model M {
    init = Counter::init;
    next = Counter::step;
    invariants = [Counter::bounded];
}
"#;
    let program = load(src, "M");
    let report = check(&program, &Options { workers: 1, progress: false, ..Options::default() });
    assert_eq!(report.outcome, Outcome::Ok);
    assert_eq!(report.distinct, 6);
}

#[test]
fn match_guards_enforced_in_action_bodies() {
    let src = r#"
type E = Small(Int) | Big(Int)
struct S { v: E }
impl S {
    action init() -> S { S { v: Small(0) } }
    action step(self) -> S {
        match self.v {
            Small(n) if n < 2 => any {
                S { v: Small(n + 1) },
                { require n == 1; S { v: Big(10) } },
            },
            Small(n) | Big(n) if n == 2 => S { v: Big(10) },
            _ => self,
        }
    }
    fn ok(self) -> Bool {
        match self.v {
            Small(n) => n >= 0 && n <= 2,
            Big(k) => k == 10,
        }
    }
}
model M { init = S::init; next = S::step; invariants = [S::ok]; }
"#;
    let report = check_ok(src, "M");
    assert_eq!(report.distinct, 4);
}

#[test]
fn action_match_with_only_guarded_arms_is_non_exhaustive() {
    let src = r#"
struct S { x: Int }
impl S {
    action init() -> S { S { x: 0 } }
    action step(self) -> S {
        match self.x {
            n if n < 5 => S { x: n + 1 },
            n if n >= 5 => self,
        }
    }
}
model M { init = S::init; next = S::step; }
"#;
    let err = type_error(src);
    assert!(err.contains("doesn't cover"), "got {err}");
}

#[test]
fn try_operator_hoisting_is_hygienic_and_preserves_left_to_right_order() {
    let hygiene = r#"
fn ok1(x: Int) -> Result<Int, Int> { Ok(x) }
fn collide() -> Result<Int, Int> {
    let __try_tmp_0 = 100;
    let __try_tmp_1 = 50;
    Ok(ok1(1)? + (__try_tmp_0 + ok1(2)?) + __try_tmp_1)
}
struct S { x: Int }
impl S {
    action init() -> S { S { x: 0 } }
    action step(self) -> S { self }
    fn ok(self) -> Bool { collide() == Ok(153) }
}
model M { init = S::init; next = S::step; invariants = [S::ok]; }
"#;
    let report = check_ok(hygiene, "M");
    assert_eq!(report.distinct, 1);

    let eval_cases = [
        ("binary", "Ok((1 / x) + err_fn()?)"),
        ("tuple", "Ok((1 / x, err_fn()?).0)"),
        ("method_recv", "Ok(bad_seq(x).push(err_fn()?).len())"),
        ("struct_spread", "Ok(Pair { ..bad_pair(x), a: err_fn()? }.a)"),
    ];
    for (label, body) in eval_cases {
        let src = format!(
            r#"
struct Pair {{ a: Int, b: Int }}
fn bad_seq(x: Int) -> Seq<Int> {{ if 1 / x == 0 {{ [1] }} else {{ [] }} }}
fn bad_pair(x: Int) -> Pair {{ Pair {{ a: 1 / x, b: 0 }} }}
fn err_fn() -> Result<Int, Int> {{ Err(9) }}
fn f(x: Int) -> Result<Int, Int> {{ {body} }}
struct S {{ x: Int }}
impl S {{
    action init() -> S {{ S {{ x: 0 }} }}
    action step(self) -> S {{ self }}
    fn ok(self) -> Bool {{ f(self.x) == Err(9) }}
}}
model M {{ init = S::init; next = S::step; invariants = [S::ok]; }}
"#
        );
        let program = load(&src, "M");
        let report =
            check(&program, &Options { workers: 1, progress: false, ..Options::default() });
        match &report.outcome {
            Outcome::Error { message, .. } => assert!(
                message.contains("zero"),
                "{label}: expected div-by-zero before `?`, got: {message}"
            ),
            other => panic!("{label}: expected Error, got {other:?}"),
        }
    }
}
