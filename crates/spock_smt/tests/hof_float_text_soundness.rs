//! Red-team soundness regressions for HOFs, sized floats, and `Char`/`String` in `spock_smt`.

use spock_engine::{Options, Outcome, check};
use spock_ir::Program;
use spock_smt::{
    ProveOptions, ProveOutcome, Solver, SymbolicOptions, SymbolicOutcome, check_symbolic, prove,
};

fn load(source: &str) -> Program {
    spock_types::load("redteam.spock", source, Some("m"))
        .unwrap_or_else(|e| panic!("{}", e.render("redteam.spock", source)))
}

fn solvers() -> Vec<Solver> {
    let mut out = vec![Solver::Z3];
    if std::process::Command::new("cvc5").arg("--version").output().is_ok() {
        out.push(Solver::Cvc5);
    }
    out
}

fn prove_with(p: &Program, solver: Solver) -> ProveOutcome {
    prove(p, &ProveOptions { solver, ..ProveOptions::default() }).outcome
}

fn symbolic_with(p: &Program, solver: Solver) -> SymbolicOutcome {
    check_symbolic(p, &SymbolicOptions { depth: 1, solver, ..SymbolicOptions::default() }).outcome
}

#[test]
fn float_rem_is_refused_in_smt_and_never_proves_false_invariant() {
    let src = r#"
struct State { x: f64 }
impl State {
    action init() -> State { State { x: 3.0 % 2.0 } }
    action next(self) -> State { self }
    fn wrong(self) -> Bool { self.x == -1.0 }
}
model m { init = State::init; next = State::next; invariants = [State::wrong]; }
"#;
    let p = load(src);
    assert!(matches!(check(&p, &Options::default()).outcome, Outcome::InvariantViolated { .. }));
    for s in solvers() {
        assert!(matches!(prove_with(&p, s), ProveOutcome::Error { .. }), "solver={s:?}");
        assert!(matches!(symbolic_with(&p, s), SymbolicOutcome::Error { .. }), "solver={s:?}");
    }
}

#[test]
fn string_backslash_escape_matches_engine_in_smt() {
    let false_inv = r#"
struct State { s: String }
impl State {
    action init() -> State { State { s: "\\u{41}" } }
    action next(self) -> State { self }
    fn wrong(self) -> Bool { self.s == "A" }
}
model m { init = State::init; next = State::next; invariants = [State::wrong]; }
"#;
    let p = load(false_inv);
    assert!(matches!(check(&p, &Options::default()).outcome, Outcome::InvariantViolated { .. }));
    for s in solvers() {
        assert!(matches!(prove_with(&p, s), ProveOutcome::Failed { .. }), "solver={s:?}");
        assert!(
            matches!(symbolic_with(&p, s), SymbolicOutcome::InvariantViolated { .. }),
            "solver={s:?}"
        );
    }

    let true_inv = r#"
struct State { s: String }
impl State {
    action init() -> State { State { s: "\\u{41}" } }
    action next(self) -> State { self }
    fn ok(self) -> Bool { self.s != "A" && self.s.len() == 6 }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; }
"#;
    let p = load(true_inv);
    assert!(matches!(check(&p, &Options::default()).outcome, Outcome::Ok));
    for s in solvers() {
        assert_eq!(prove_with(&p, s), ProveOutcome::Proved, "solver={s:?}");
        assert_eq!(symbolic_with(&p, s), SymbolicOutcome::Ok, "solver={s:?}");
    }
}

#[test]
fn astral_unicode_above_2ffff_never_proves_false_invariants_in_smt() {
    let astral_char = r#"
struct State { c: Char }
impl State {
    action init() -> State { State { c: '\u{10FFFF}' } }
    action next(self) -> State { self }
    fn wrong(self) -> Bool { self.c.to_string() == "" }
}
model m { init = State::init; next = State::next; invariants = [State::wrong]; }
"#;
    let p = load(astral_char);
    assert!(matches!(check(&p, &Options::default()).outcome, Outcome::InvariantViolated { .. }));
    for s in solvers() {
        assert_ne!(prove_with(&p, s), ProveOutcome::Proved, "solver={s:?}");
        assert_ne!(symbolic_with(&p, s), SymbolicOutcome::Ok, "solver={s:?}");
    }

    let astral_str = r#"
struct State { s: String }
impl State {
    action init() -> State { State { s: "\u{10FFFF}" } }
    action next(self) -> State { self }
    fn ok(self) -> Bool { self.s.len() == 1 }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; }
"#;
    let p = load(astral_str);
    assert!(matches!(check(&p, &Options::default()).outcome, Outcome::Ok));
    for s in solvers() {
        assert!(matches!(prove_with(&p, s), ProveOutcome::Error { .. }), "solver={s:?}");
    }
}

#[test]
fn string_typeok_excludes_utf16_surrogates_in_smt() {
    let src = r#"
struct State { s: String, c: Char }
impl State {
    action init() -> State { State { s: "a", c: 'a' } }
    action next(self) -> State {
        if self.s.len() > 0 { State { s: self.s, c: self.s[0] } } else { self }
    }
    fn ok(self) -> Bool { self.c.code() < 55296 || self.c.code() > 57343 }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; }
"#;
    let p = load(src);
    assert!(matches!(check(&p, &Options::default()).outcome, Outcome::Ok));
    for s in solvers() {
        assert!(!matches!(prove_with(&p, s), ProveOutcome::Failed { .. }), "solver={s:?}");
    }
}

#[test]
fn float_min_max_signed_zero_matches_engine_in_smt() {
    let src = r#"
struct State { a: f64, b: f64, c: f64, d: f64 }
impl State {
    action init() -> State {
        State {
            a: (-0.0).min(0.0),
            b: (0.0).min(-0.0),
            c: (-0.0).max(0.0),
            d: (0.0).max(-0.0),
        }
    }
    action next(self) -> State { self }
    fn ok(self) -> Bool {
        self.a.total_eq(-0.0)
            && self.b.total_eq(-0.0)
            && self.c.total_eq(0.0)
            && self.d.total_eq(0.0)
    }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; }
"#;
    let p = load(src);
    assert!(matches!(check(&p, &Options::default()).outcome, Outcome::Ok));
    for s in solvers() {
        assert_eq!(prove_with(&p, s), ProveOutcome::Proved, "solver={s:?}");
        assert_eq!(symbolic_with(&p, s), SymbolicOutcome::Ok, "solver={s:?}");
    }
}

#[test]
fn float_choose_uses_exact_total_order_on_signed_zero_and_nan() {
    let rev_zero = r#"
struct State { x: f64 }
impl State {
    action init() -> State { State { x: choose v in {0.0, -0.0} { true } } }
    action next(self) -> State { self }
    fn ok(self) -> Bool { self.x.total_eq(-0.0) }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; }
"#;
    let p = load(rev_zero);
    assert!(matches!(check(&p, &Options::default()).outcome, Outcome::Ok));
    for s in solvers() {
        assert_eq!(prove_with(&p, s), ProveOutcome::Proved, "solver={s:?}");
    }

    let rev_nan_false = r#"
struct State { x: f64 }
impl State {
    action init() -> State { State { x: choose v in {f64::nan(), 1.0} { true } } }
    action next(self) -> State { self }
    fn wrong(self) -> Bool { self.x.is_nan() }
}
model m { init = State::init; next = State::next; invariants = [State::wrong]; }
"#;
    let p = load(rev_nan_false);
    assert!(matches!(check(&p, &Options::default()).outcome, Outcome::InvariantViolated { .. }));
    for s in solvers() {
        assert!(matches!(prove_with(&p, s), ProveOutcome::Failed { .. }), "solver={s:?}");
        assert!(
            matches!(symbolic_with(&p, s), SymbolicOutcome::InvariantViolated { .. }),
            "solver={s:?}"
        );
    }
}

#[test]
fn float16_and_uninhabited_fn_types_prove_on_z3_and_cvc5() {
    let f16_src = r#"
struct State { a: f16, b: f32, c: f64 }
impl State {
    action init() -> State {
        let x: f16 = 1.5;
        let y: f32 = x.to_f32() + 0.25;
        let z: f64 = y.to_f64() * 2.0;
        State { a: x, b: y, c: z }
    }
    action next(self) -> State { self }
    fn ok(self) -> Bool {
        self.a == 1.5f16 && self.b == 1.75f32 && self.c == 3.5f64 && f16::from_int(3) == 3.0f16
    }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; }
"#;
    let p = load(f16_src);
    assert!(matches!(check(&p, &Options::default()).outcome, Outcome::Ok));
    for s in solvers() {
        assert_eq!(prove_with(&p, s), ProveOutcome::Proved, "solver={s:?}");
    }

    let uninhabited_fn = r#"
struct State { f: Option<fn(Int) -> Int>, x: Int }
impl State {
    action init() -> State { State { f: None, x: 0 } }
    action next(self) -> State { self }
    fn ok(self) -> Bool {
        self.f == None && match self.f { Some(g) => g(1) == 2, None => self.x == 0 }
    }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; }
"#;
    let p = load(uninhabited_fn);
    assert!(matches!(check(&p, &Options::default()).outcome, Outcome::Ok));
    for s in solvers() {
        assert_eq!(prove_with(&p, s), ProveOutcome::Proved, "solver={s:?}");
    }
}

#[test]
fn f32_from_int_avoids_double_rounding_and_matches_smt() {
    let src = r#"
struct State { x: f32 }
impl State {
    action init() -> State {
        // (1 << 54) + (1 << 31) + (1 << 30) - 1 = 18014401730707455:
        // exact i64 -> f32 rounds down to 18014400656965632.0f32;
        // double rounding i64 -> f64 -> f32 would round up.
        State { x: f32::from_int(18014401730707455) }
    }
    action next(self) -> State { self }
    fn ok(self) -> Bool { self.x == 18014400656965632.0f32 }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; }
"#;
    let p = load(src);
    assert!(matches!(check(&p, &Options::default()).outcome, Outcome::Ok));
    for s in solvers() {
        assert_eq!(prove_with(&p, s), ProveOutcome::Proved, "solver={s:?}");
        assert_eq!(symbolic_with(&p, s), SymbolicOutcome::Ok, "solver={s:?}");
    }
}

#[test]
fn rational_constant_folding_neg_denom_and_int_patterns_prove_in_smt() {
    let src = r#"
const DEN: Int = -3;
struct State { x: Int, q: Rational }
impl State {
    action init() -> State { State { x: 1, q: -2.0 } }
    action next(self) -> State {
        match self.q {
            -2 => State { x: 2, q: 0.0 },
            0 => State { x: 3, q: 1.5 },
            _ => self,
        }
    }
    fn ok(self) -> Bool {
        let r = Rational::new(self.x, DEN);
        let m = r * Rational::new(2, 3);
        let d = r / Rational::new(-1, 3);
        self.x >= 1 && r < 0.0 && m < 0.0 && d == Rational::from_int(self.x)
            && self.q >= -2.0 && self.q <= 1.5
    }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; }
"#;
    let p = load(src);
    assert!(matches!(check(&p, &Options::default()).outcome, Outcome::Ok));
    for s in solvers() {
        assert_eq!(prove_with(&p, s), ProveOutcome::Proved, "solver={s:?}");
        assert_eq!(symbolic_with(&p, s), SymbolicOutcome::Ok, "solver={s:?}");
    }
}

#[test]
fn smt_enabled_never_drops_eval_errors_or_choose_checks() {
    let bad_cases = [
        (
            "div_by_zero",
            r#"
struct S { x: Int }
impl S {
    action init() -> S { S { x: 0 } }
    action fail_act(self) -> S { let q = 1 / self.x; S { x: q } }
    action step(self) -> S { self }
    fn bad(self) -> Bool { enabled(self.fail_act()) }
}
model m { init = S::init; next = S::step; invariants = [S::bad]; }
"#,
        ),
        (
            "negative_nat",
            r#"
struct S { x: Int }
impl S {
    action init() -> S { S { x: -1 } }
    action fail_act(self) -> S { let n: Nat = self.x; S { x: 0 } }
    action step(self) -> S { self }
    fn bad(self) -> Bool { enabled(self.fail_act()) }
}
model m { init = S::init; next = S::step; invariants = [S::bad]; }
"#,
        ),
        (
            "rational_div_zero",
            r#"
struct S { q: Rational }
impl S {
    action init() -> S { S { q: 0.0 } }
    action fail_act(self) -> S { let r = Rational::new(1, 1) / self.q; self }
    action step(self) -> S { self }
    fn bad(self) -> Bool { enabled(self.fail_act()) }
}
model m { init = S::init; next = S::step; invariants = [S::bad]; }
"#,
        ),
        (
            "nested_seq_update_oob",
            r#"
struct S { xs: Seq<Int> }
impl S {
    action init() -> S { S { xs: [1, 2] } }
    action fail_act(self) -> S { S { ..self, xs: self.xs.update(99, 0) } }
    action step(self) -> S { self }
    fn bad(self) -> Bool { enabled(self.fail_act()) }
}
model m { init = S::init; next = S::step; invariants = [S::bad]; }
"#,
        ),
        (
            "nested_map_update_missing_key",
            r#"
struct Inner { a: Int, b: Int }
struct S { m: Map<Int, Inner> }
impl S {
    action init() -> S { S { m: { 0 -> Inner { a: 0, b: 0 } } } }
    action fail_act(self) -> S { S { ..self, m: self.m.update(99, Inner { ..self.m[99], a: 1 }) } }
    action step(self) -> S { self }
    fn bad(self) -> Bool { enabled(self.fail_act()) }
}
model m { init = S::init; next = S::step; invariants = [S::bad]; }
"#,
        ),
        (
            "empty_choose",
            r#"
struct S { x: Int }
impl S {
    action init() -> S { S { x: 0 } }
    action fail_act(self) -> S { let v = choose y in {1, 2} { y > 5 }; S { x: v } }
    action step(self) -> S { self }
    fn bad(self) -> Bool { enabled(self.fail_act()) }
}
model m { init = S::init; next = S::step; invariants = [S::bad]; }
"#,
        ),
    ];
    for (name, src) in bad_cases {
        let p = load(src);
        assert!(
            matches!(check(&p, &Options::default()).outcome, Outcome::Error { .. }),
            "{name}: explicit checker should error"
        );
        for s in solvers() {
            let po = prove_with(&p, s);
            assert_ne!(
                po,
                ProveOutcome::Proved,
                "{name} ({s:?}): SMT must not falsely prove enabled() with eval error"
            );
            let so = symbolic_with(&p, s);
            assert_ne!(
                so,
                SymbolicOutcome::Ok,
                "{name} ({s:?}): symbolic check must not return Ok on eval error"
            );
        }
    }

    // Positive: when an earlier branch in `enabled()` unconditionally succeeds,
    // later branches are short-circuited and their partial ops must not cause false failures.
    let good = r#"
struct S { x: Int }
impl S {
    action init() -> S { S { x: 0 } }
    action br1(self) -> S { S { x: 1 } }
    action br2(self) -> S { let q = 1 / self.x; S { x: q } }
    action safe_act(self) -> S { any { self.br1(), self.br2() } }
    action step(self) -> S { self }
    fn ok(self) -> Bool { enabled(self.safe_act()) }
}
model m { init = S::init; next = S::step; invariants = [S::ok]; }
"#;
    let p = load(good);
    assert!(matches!(check(&p, &Options::default()).outcome, Outcome::Ok));
    for s in solvers() {
        assert_eq!(prove_with(&p, s), ProveOutcome::Proved, "solver={s:?}");
        assert_eq!(symbolic_with(&p, s), SymbolicOutcome::Ok, "solver={s:?}");
    }
}
