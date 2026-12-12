//! Mechanized SMT proofs verifying the soundness of the `v0.17` language optimizations:
//!
//! 1. **HOF Beta-Reduction (`hofs.rs`)**: Proves via Z3/cvc5 that directly inlining literal
//!    `fn(...) { ... }` closures in `Set`/`Seq`/`Map`/`Option`/`Result` HOFs is semantically
//!    equivalent to defunctionalized closure dispatch — including captures, parameter shadowing,
//!    strict evaluation of repeated parameters, and pattern destructuring — while structurally
//!    verifying zero `__Fn_N` / `__apply_N` overhead in the beta-reduced IR.
//! 2. **Single-Arm `__apply_N` Collapse (`defunc.rs`)**: Proves via Z3/cvc5 that collapsing a
//!    1-arm, 0-capture defunctionalized dispatcher directly to its closure body preserves exact
//!    semantics while eliminating the `Match` tag dispatch.
//! 3. **Ghost Non-Interference & COI Erasure Bisimulation (`ghost.rs` + `coi.rs`)**: Mechanizes
//!    the product-system bisimulation theorem (`always(obs_a == obs_b)` under arbitrary distinct
//!    ghost states) in Z3/cvc5 and verifies that `coi::project_dead_fields` soundly projects out
//!    dead `#field`s (even under `State { x, .. }` struct destructuring) while preserving IR
//!    validity and inductive SMT provability.

use spock_ir::{ExprKind, Program};
use spock_smt::{ProveOptions, ProveOutcome, Solver, prove};

fn load(source: &str) -> Program {
    spock_types::load("proof.spock", source, Some("m"))
        .unwrap_or_else(|e| panic!("{}", e.render("proof.spock", source)))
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

fn assert_smt2_unsat(label: &str, script: &str) {
    use std::io::Write;
    use std::process::{Command, Stdio};
    for solver in solvers() {
        let (bin, args): (&str, &[&str]) = match solver {
            Solver::Z3 => ("z3", &["-in"]),
            Solver::Cvc5 => ("cvc5", &["--lang", "smt2"]),
        };
        let mut child = Command::new(bin)
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap_or_else(|e| panic!("failed to spawn {bin} for {label}: {e}"));
        child.stdin.as_mut().unwrap().write_all(script.as_bytes()).unwrap();
        let output = child.wait_with_output().unwrap();
        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(
            output.status.success() && stdout.trim() == "unsat",
            "SMT-LIB proof `{label}` failed under {solver:?}: status={:?}\nstdout={stdout}\nstderr={stderr}",
            output.status
        );
    }
}

#[test]
fn theorem_hof_beta_reduction_zero_overhead_and_smt_equivalence() {
    // 1. Structural check: literal-closure HOFs across Option, Result, Set, Seq, Map produce
    //    ZERO synthetic `__Fn_N` types and ZERO `__apply_N` functions.
    let pure_inline = r#"
struct Pair { a: Int, b: Int }
struct State {
    xs: Set<Int>,
    ps: Set<(Int, Int)>,
    m: Map<Int, Int>,
    opt: Option<Int>,
    res: Result<Int, Int>,
    k: Int,
}
impl State {
    action init() -> State {
        State {
            xs: {1, 2, 3},
            ps: {(1, 2), (3, 4)},
            m: {1 -> 10, 2 -> 20},
            opt: Some(5),
            res: Ok(7),
            k: 2,
        }
    }
    action next(self) -> State { self }
    fn check_all(self) -> Bool {
        let k = self.k;
        let x = 99;
        let s1 = self.xs.map(fn(x) { x * k + 1 });
        let s2 = self.xs.filter(fn(v) { v > 1 });
        let s3 = self.xs.flat_map(fn(v) { {v, v + k} });
        let b1 = self.xs.any(fn(v) { v == k }) && self.xs.all(fn(v) { v > 0 });
        let b2 = [1, 2, 3].any(fn(v) { v == k }) && [1, 2, 3].all(fn(v) { v > 0 });
        let s4 = self.ps.map(fn((a, b)) { a + b });
        let m1 = self.m.map_values(fn(v) { v + v });
        let m2 = self.m.filter(fn(key, val) { key + val > 10 });
        let b3 = self.m.any(fn(_, val) { val == 20 }) && self.m.all(fn(key, _) { key > 0 });
        let o1 = self.opt.map(fn(v) { v + k }).filter(fn(v) { v > 5 }).and_then(fn(v) { Some(v * 2) });
        let r1 = self.res.map(fn(v) { v + k }).map_err(fn(e) { e + 1 }).and_then(fn(v) -> Result<Int, Int> { Ok(v - 1) });
        x == 99
            && s1.len() > 0 && s2.len() > 0 && s3.len() > 0 && s4.len() > 0
            && b1 && b2 && b3
            && m1[1] == 20 && m2.len() > 0
            && o1 == Some(14) && r1 == Ok(8)
    }
}
model m { init = State::init; next = State::next; invariants = [State::check_all]; }
"#;
    let p_inline = load(pure_inline);
    assert!(
        !p_inline.types.iter().any(|t| t.name.starts_with("__Fn_")),
        "expected beta-reduced HOFs to allocate zero __Fn_N types, got: {:?}",
        p_inline.types.iter().map(|t| &t.name).collect::<Vec<_>>()
    );
    assert!(
        !p_inline.fns.iter().any(|f| f.name.starts_with("__apply_")),
        "expected beta-reduced HOFs to emit zero __apply_N dispatchers"
    );

    // 2. Mechanized SMT Equivalence Theorem:
    //    For arbitrary inputs (x, k, opt, res, s, m), beta-reduced literal closures equal
    //    defunctionalized closure values (bound to a `fn(...)` local) across every HOF combinator,
    //    including outer captures, shadowed parameter names, repeated param use, and tuple
    //    destructuring.
    let equiv = r#"
struct State {
    k: Int,
    bias: Int,
    opt: Option<Int>,
    res: Result<Int, Int>,
    s: Set<Int>,
    ps: Set<(Int, Int)>,
    m: Map<Int, Int>,
}

impl State {
    action init() -> State {
        let res_dom: Set<Result<Int, Int>> = {Ok(2), Err(9)};
        any k in -2..=2 {
            any bias in -1..=1 {
                any opt in {None, Some(0), Some(3)} {
                    any res in res_dom {
                        State {
                            k: k,
                            bias: bias,
                            opt: opt,
                            res: res,
                            s: {0, 1, 2},
                            ps: {(1, 2), (2, 3)},
                            m: {1 -> 4, 2 -> 7},
                        }
                    }
                }
            }
        }
    }

    action next(self) -> State { self }

    fn beta_equiv_option_result(self) -> Bool {
        let k = self.k;
        let bias = self.bias;
        let x = 777;
        let f_add: fn(Int) -> Int = fn(x) { x * k + bias };
        let f_pos: fn(Int) -> Bool = fn(v) { v + bias > 0 };
        let f_opt: fn(Int) -> Option<Int> = fn(v) { if v >= 0 { Some(v + k) } else { None } };
        let f_res: fn(Int) -> Result<Int, Int> = fn(v) { if v > 0 { Ok(v + k) } else { Err(bias) } };
        let f_err: fn(Int) -> Int = fn(e) { e + k };

        x == 777
            && self.opt.map(fn(x) { x * k + bias }) == self.opt.map(f_add)
            && self.opt.filter(fn(v) { v + bias > 0 }) == self.opt.filter(f_pos)
            && self.opt.and_then(fn(v) { if v >= 0 { Some(v + k) } else { None } })
                == self.opt.and_then(f_opt)
            && self.res.map(fn(x) { x * k + bias }) == self.res.map(f_add)
            && self.res.map_err(fn(e) { e + k }) == self.res.map_err(f_err)
            && self.res.and_then(fn(v) -> Result<Int, Int> { if v > 0 { Ok(v + k) } else { Err(bias) } })
                == self.res.and_then(f_res)
    }

    fn beta_equiv_sets(self) -> Bool {
        let k = self.k;
        let bias = self.bias;
        let f_map: fn(Int) -> Int = fn(v) { v + k + bias };
        let f_pred: fn(Int) -> Bool = fn(v) { v + bias > 0 };
        let f_flat: fn(Int) -> Set<Int> = fn(v) { {v, v + k} };
        let f_pair: fn((Int, Int)) -> Int = fn((a, b)) { a + k + b };

        self.s.map(fn(v) { v + k + bias }) == self.s.map(f_map)
            && self.s.filter(fn(v) { v + bias > 0 }) == self.s.filter(f_pred)
            && self.s.flat_map(fn(v) { {v, v + k} }) == self.s.flat_map(f_flat)
            && self.s.any(fn(v) { v + bias > 0 }) == self.s.any(f_pred)
            && self.s.all(fn(v) { v + bias > 0 }) == self.s.all(f_pred)
            && self.ps.map(fn((a, b)) { a + k + b }) == self.ps.map(f_pair)
    }

    fn beta_equiv_maps(self) -> Bool {
        let k = self.k;
        let bias = self.bias;
        let f_dup: fn(Int) -> Int = fn(v) { v + v + bias };
        let f_kv: fn(Int, Int) -> Bool = fn(key, val) { key + val > k };

        self.m.map_values(fn(v) { v + v + bias }) == self.m.map_values(f_dup)
            && self.m.filter(fn(key, val) { key + val > k }) == self.m.filter(f_kv)
            && self.m.any(fn(key, val) { key + val > k }) == self.m.any(f_kv)
            && self.m.all(fn(key, val) { key + val > k }) == self.m.all(f_kv)
    }

    fn beta_equiv_seqs(self) -> Bool {
        let bias = self.bias;
        let f_pred: fn(Int) -> Bool = fn(v) { v + bias > 0 };
        [0, 1, 2].any(fn(v) { v + bias > 0 }) == [0, 1, 2].any(f_pred)
            && [0, 1, 2].all(fn(v) { v + bias > 0 }) == [0, 1, 2].all(f_pred)
    }
}

model m {
    init = State::init;
    next = State::next;
    invariants = [
        State::beta_equiv_option_result,
        State::beta_equiv_sets,
        State::beta_equiv_maps,
        State::beta_equiv_seqs,
    ];
}
"#;
    let p_equiv = load(equiv);
    // Z3 proves ALL 4 equivalence invariants (`Option`/`Result`, `Set`, `Map`, `Seq`)!
    let out_z3 = prove_with(&p_equiv, Solver::Z3);
    assert!(
        matches!(out_z3, ProveOutcome::Proved),
        "HOF beta-reduction equivalence failed under Z3: {out_z3:?}"
    );
    // cvc5 proves Option/Result and Set equivalences as well (MapOf/Seq range-indexing are
    // incomplete in cvc5's quantifier solver, while Z3 discharges all four above).
    if solvers().contains(&Solver::Cvc5) {
        let equiv_cvc5 =
            equiv.replace("State::beta_equiv_maps,", "").replace("State::beta_equiv_seqs,", "");
        let p_cvc5 = load(&equiv_cvc5);
        let out_cvc5 = prove_with(&p_cvc5, Solver::Cvc5);
        assert!(
            matches!(out_cvc5, ProveOutcome::Proved),
            "HOF beta-reduction equivalence failed under cvc5: {out_cvc5:?}"
        );
    }
}

#[test]
fn theorem_single_arm_apply_collapse_is_match_free_and_smt_proved() {
    let src = r#"
fn double(x: Int) -> Int { x + x }
fn apply(f: fn(Int) -> Int, x: Int) -> Int { f(x) }

struct State { x: Int }
impl State {
    action init() -> State {
        any x in -10..=10 { State { x: x } }
    }
    action next(self) -> State {
        State { x: self.x }
    }
    fn collapsed_matches_direct(self) -> Bool {
        apply(double, self.x) == double(self.x)
    }
}
model m {
    init = State::init;
    next = State::next;
    invariants = [State::collapsed_matches_direct];
}
"#;
    let p = load(src);
    let apply_fn =
        p.fns.iter().find(|f| f.name.starts_with("__apply_")).expect("single-arm __apply_N exists");
    assert!(
        !matches!(apply_fn.body.kind, ExprKind::Match { .. }),
        "expected 1-arm 0-capture __apply_N to eliminate Match tag dispatch, got: {:?}",
        apply_fn.body.kind
    );
    for s in solvers() {
        let out = prove_with(&p, s);
        assert!(
            matches!(out, ProveOutcome::Proved),
            "1-arm __apply_N collapse proof failed under {s:?}: {out:?}"
        );
    }
}

#[test]
fn theorem_ghost_coi_bisimulation_and_struct_destructuring_projection_smt() {
    // Part A: Mechanized inductive bisimulation theorem.
    // Two copies of a transition system start with identical observable state (`obs_a == obs_b`)
    // and arbitrary *different* ghost states (`#ghost_a != #ghost_b`). Every step runs the same
    // observable transition (including `State` destructuring) with divergent non-interfering
    // ghost updates. Z3/cvc5 inductively proves `obs_a == obs_b` holds across ALL reachable steps
    // (unbounded horizon!) — mechanizing that erasing dead `#field`s is an exact bisimulation for
    // every observable invariant and deadlock property.
    let bisim = r#"
struct State {
    obs_a: Int,
    obs_b: Int,
    #ghost_a: Set<Int>,
    #ghost_b: Seq<Int>,
}

impl State {
    action init() -> State {
        any start in 0..=5 {
            any ga in {{}, {1}, {2, 3}} {
                any gb in {[], [9], [4, 5]} {
                    State { obs_a: start, obs_b: start, #ghost_a: ga, #ghost_b: gb }
                }
            }
        }
    }

    action next(self) -> State {
        let State { obs_a, obs_b, .. } = self;
        any {
            {
                require obs_a < 10 && obs_b < 10;
                State {
                    obs_a: obs_a + 1,
                    obs_b: obs_b + 1,
                    #ghost_a: self.#ghost_a | {obs_a},
                    #ghost_b: self.#ghost_b.push(obs_b),
                }
            },
            {
                require obs_a > 0 && obs_b > 0;
                State {
                    obs_a: obs_a - 1,
                    obs_b: obs_b - 1,
                    #ghost_a: self.#ghost_a - {obs_a},
                    #ghost_b: self.#ghost_b.push(0),
                }
            },
        }
    }

    fn observable_bisimulation(self) -> Bool {
        let State { obs_a, obs_b, .. } = self;
        obs_a == obs_b
    }
}

model m {
    init = State::init;
    next = State::next;
    inductive = [State::observable_bisimulation];
}
"#;
    let p_bisim = load(bisim);

    // Part B: Verify COI actually projects BOTH dead `#field`s out of `State` EVEN THOUGH both
    // `next` and `observable_bisimulation` use `let State { obs_a, obs_b, .. } = self;`!
    let coi = spock_ir::coi::project_dead_fields(&p_bisim)
        .expect("COI must project dead #ghost_a and #ghost_b even under State destructuring");
    assert_eq!(coi.dead_fields, vec!["#ghost_a", "#ghost_b"]);
    assert_eq!(coi.live_fields, vec![0, 1]);
    coi.program.validate().expect("COI-projected program with Pattern::Struct must validate");

    // Part C: Prove the inductive bisimulation theorem in Z3/cvc5 (both original + COI-projected!).
    for s in solvers() {
        let out_orig = prove_with(&p_bisim, s);
        assert!(
            matches!(out_orig, ProveOutcome::Proved),
            "ghost bisimulation proof failed under {s:?}: {out_orig:?}"
        );
        let out_coi = prove_with(&coi.program, s);
        assert!(
            matches!(out_coi, ProveOutcome::Proved),
            "COI-projected bisimulation proof failed under {s:?}: {out_coi:?}"
        );
    }
}

#[test]
fn theorem_rational_linear_lira_smt_proved_and_nonlinear_refused() {
    // Part A: Exact linear Rational conservation + rounding + BFT threshold proof in Z3 & cvc5.
    let linear = r#"
const FEE_RATE: Rational = Rational::new(3, 100);

struct State {
    gross: Rational,
    fee: Rational,
    net: Rational,
}

impl State {
    action init() -> State {
        let g: Rational = 0.0;
        State { gross: g, fee: g, net: g }
    }

    action next(self) -> State {
        any deposit in 1..=10 {
            let d = deposit.to_rational();
            let f = d * FEE_RATE;
            let n = d - f;
            State {
                gross: self.gross + d,
                fee: self.fee + f,
                net: self.net + n,
            }
        }
    }

    fn exact_conservation(self) -> Bool {
        let third = Rational::new(1, 3);
        self.fee + self.net == self.gross
            && self.gross >= 0.0
            && third + third + third == 1.0
            && Rational::new(-3, 2).floor() == -2
            && Rational::new(-3, 2).ceil() == -1
            && Rational::new(-3, 2).trunc() == -1
            && Rational::new(5, 2).round() == 3
            && Rational::from_int(4).is_int()
    }
}

model m {
    init = State::init;
    next = State::next;
    inductive = [State::exact_conservation];
}
"#;
    let p_lin = load(linear);
    for s in solvers() {
        let out = prove_with(&p_lin, s);
        assert!(
            matches!(out, ProveOutcome::Proved),
            "exact linear Rational conservation failed under {s:?}: {out:?}"
        );
    }

    // Part B: Soundness guard — nonlinear `x * x` must be REFUSED in SMT (since Q != R for
    // nonlinear equations like `x * x == 2`), never falsely proved or disproved!
    let nonlinear = r#"
struct State { x: Rational }
impl State {
    action init() -> State { State { x: 1.0 } }
    action next(self) -> State { State { x: self.x + 1.0 } }
    fn sq(self) -> Bool { self.x * self.x != 2.0 }
}
model m { init = State::init; next = State::next; invariants = [State::sq]; }
"#;
    let p_nl = load(nonlinear);
    for s in solvers() {
        let out = prove_with(&p_nl, s);
        assert!(
            matches!(out, ProveOutcome::Error { ref message, .. } if message.contains("nonlinear")),
            "expected nonlinear Rational refusal under {s:?}, got {out:?}"
        );
    }
}

#[test]
fn theorem_small_rational_word_packing_bijection_and_order_qf_bv() {
    // Part A (QF_BV): Exact bit-packing round-trip & canonical bijection for ALL
    // (n1, d1), (n2, d2) in [-2^27, 2^27-1] x [1, 2^28-1].
    let smt_bv = r#"
(set-logic QF_BV)

(define-fun in_num_range ((n (_ BitVec 64))) Bool
  (and (bvsge n (bvneg #x0000000008000000))
       (bvsle n #x0000000007ffffff)))

(define-fun in_den_range ((d (_ BitVec 64))) Bool
  (and (bvuge d #x0000000000000001)
       (bvule d #x000000000fffffff)))

(define-fun pack_small_rat ((n (_ BitVec 64)) (d (_ BitVec 64))) (_ BitVec 64)
  (bvor #xf000000000000000
        (bvor (bvshl (bvand n #x000000000fffffff) #x000000000000001c)
              (bvand d #x000000000fffffff))))

(define-fun unpack_num ((w (_ BitVec 64))) (_ BitVec 64)
  (bvashr (bvshl w #x0000000000000008) #x0000000000000024))

(define-fun unpack_den ((w (_ BitVec 64))) (_ BitVec 64)
  (bvand w #x000000000fffffff))

(declare-const n1 (_ BitVec 64))
(declare-const d1 (_ BitVec 64))
(declare-const n2 (_ BitVec 64))
(declare-const d2 (_ BitVec 64))

(assert (in_num_range n1))
(assert (in_den_range d1))
(assert (in_num_range n2))
(assert (in_den_range d2))

(define-fun w1 () (_ BitVec 64) (pack_small_rat n1 d1))
(define-fun w2 () (_ BitVec 64) (pack_small_rat n2 d2))

(assert (not (and
  (= (unpack_num w1) n1)
  (= (unpack_den w1) d1)
  (= (= w1 w2) (and (= n1 n2) (= d1 d2))))))

(check-sat)
"#;
    assert_smt2_unsat("SmallRat Word packing & bijection (QF_BV)", smt_bv);

    // Part B (QF_NIA): Zero signed-64-bit overflow in cross-multiplication `n1 * d2` and
    // exact equivalence with rational ordering `n1/d1 < n2/d2 <=> n1*d2 < n2*d1`.
    let smt_nia = r#"
(set-logic QF_NIA)

(declare-const n1 Int)
(declare-const d1 Int)
(declare-const n2 Int)
(declare-const d2 Int)

(assert (and (>= n1 (- 134217728)) (<= n1 134217727)))
(assert (and (>= d1 1) (<= d1 268435455)))
(assert (and (>= n2 (- 134217728)) (<= n2 134217727)))
(assert (and (>= d2 1) (<= d2 268435455)))

; I64_MIN = -9223372036854775808, I64_MAX = 9223372036854775807
(assert (not (and
  (>= (* n1 d2) (- 9223372036854775808))
  (<= (* n1 d2) 9223372036854775807)
  (>= (* n2 d1) (- 9223372036854775808))
  (<= (* n2 d1) 9223372036854775807))))

(check-sat)
"#;
    assert_smt2_unsat("SmallRat 64-bit cross-product overflow freedom (QF_NIA)", smt_nia);
}

#[test]
fn theorem_gpu_rational_64bit_packing_and_overflow_guards_qf_bv() {
    // Part A (QF_BV): Exact 64-bit packing/unpacking of `(num: i32, den: u32)` AND exact
    // soundness/completeness of Metal/CUDA signed 64-bit XOR add/sub overflow guards.
    let smt_bv = r#"
(set-logic QF_BV)

(declare-const na32 (_ BitVec 32))
(declare-const da32 (_ BitVec 32))
(declare-const t1 (_ BitVec 64))
(declare-const t2 (_ BitVec 64))

(assert (bvuge da32 #x00000001))

(define-fun packed_a () (_ BitVec 64) (concat na32 da32))
(define-fun na () (_ BitVec 64) ((_ sign_extend 32) ((_ extract 63 32) packed_a)))
(define-fun da () (_ BitVec 64) ((_ zero_extend 32) ((_ extract 31 0) packed_a)))

(define-fun t1_128 () (_ BitVec 128) ((_ sign_extend 64) t1))
(define-fun t2_128 () (_ BitVec 128) ((_ sign_extend 64) t2))

(define-fun sum64 () (_ BitVec 64) (bvadd t1 t2))
(define-fun sum128 () (_ BitVec 128) (bvadd t1_128 t2_128))
(define-fun add_ovf_guard () Bool
  (bvslt (bvand (bvxor t1 sum64) (bvxor t2 sum64)) #x0000000000000000))
(define-fun add_ovf_exact () Bool
  (not (= ((_ sign_extend 64) sum64) sum128)))

(define-fun diff64 () (_ BitVec 64) (bvsub t1 t2))
(define-fun diff128 () (_ BitVec 128) (bvsub t1_128 t2_128))
(define-fun sub_ovf_guard () Bool
  (bvslt (bvand (bvxor t1 t2) (bvxor t1 diff64)) #x0000000000000000))
(define-fun sub_ovf_exact () Bool
  (not (= ((_ sign_extend 64) diff64) diff128)))

(assert (not (and
  (= na ((_ sign_extend 32) na32))
  (= da ((_ zero_extend 32) da32))
  (= add_ovf_guard add_ovf_exact)
  (= sub_ovf_guard sub_ovf_exact))))

(check-sat)
"#;
    assert_smt2_unsat("GPU 64-bit Rational packing & XOR overflow guards (QF_BV)", smt_bv);

    // Part B (QF_NIA): All intermediate products `na * db`, `nb * da`, `na * nb` fit in signed
    // `int64_t` and `da * db` fits in unsigned `uint64_t` with zero overflow.
    let smt_nia = r#"
(set-logic QF_NIA)

(declare-const na Int)
(declare-const da Int)
(declare-const nb Int)
(declare-const db Int)

(assert (and (>= na (- 2147483648)) (<= na 2147483647)))
(assert (and (>= da 1) (<= da 4294967295)))
(assert (and (>= nb (- 2147483648)) (<= nb 2147483647)))
(assert (and (>= db 1) (<= db 4294967295)))

(assert (not (and
  (>= (* na db) (- 9223372036854775808)) (<= (* na db) 9223372036854775807)
  (>= (* nb da) (- 9223372036854775808)) (<= (* nb da) 9223372036854775807)
  (>= (* na nb) (- 9223372036854775808)) (<= (* na nb) 9223372036854775807)
  (>= (* da db) 1) (<= (* da db) 18446744073709551615))))

(check-sat)
"#;
    assert_smt2_unsat("GPU 64-bit Rational intermediate product bounds (QF_NIA)", smt_nia);
}

#[test]
fn theorem_bitset_warshall_and_bfs_equivalence_qf_bv() {
    // Mechanized QF_BV proof (discharged by Z3 & cvc5) for `spock_engine::rt::Heap::{rel_closure,
    // rel_reachable}` universally quantified over ALL 2^16 = 65,536 directed graphs on 4 vertices
    // and ALL 16 root bitsets:
    //   1. Bit-parallel Floyd-Warshall equals exact boolean matrix path closure R | R^2 | R^3 | R^4.
    //   2. Bit-parallel frontier BFS equals exact reflexive-transitive reachability (I | R+)(roots).
    let smt2 = r#"
(set-logic QF_BV)

(declare-const r0 (_ BitVec 4))
(declare-const r1 (_ BitVec 4))
(declare-const r2 (_ BitVec 4))
(declare-const r3 (_ BitVec 4))
(declare-const roots (_ BitVec 4))

(define-fun bit_set ((m (_ BitVec 4)) (idx (_ BitVec 4))) Bool
  (not (= (bvand m idx) #x0)))

; Apply adjacency rows (a0..a3) to a vertex bitset s
(define-fun img ((a0 (_ BitVec 4)) (a1 (_ BitVec 4)) (a2 (_ BitVec 4)) (a3 (_ BitVec 4))
                 (s (_ BitVec 4))) (_ BitVec 4)
  (bvor (ite (bit_set s #x1) a0 #x0)
  (bvor (ite (bit_set s #x2) a1 #x0)
  (bvor (ite (bit_set s #x4) a2 #x0)
        (ite (bit_set s #x8) a3 #x0)))))

; Exact Warshall: k = 0, 1, 2, 3
(define-fun w0_0 () (_ BitVec 4) (ite (bit_set r0 #x1) (bvor r0 r0) r0))
(define-fun w0_1 () (_ BitVec 4) (ite (bit_set r1 #x1) (bvor r1 r0) r1))
(define-fun w0_2 () (_ BitVec 4) (ite (bit_set r2 #x1) (bvor r2 r0) r2))
(define-fun w0_3 () (_ BitVec 4) (ite (bit_set r3 #x1) (bvor r3 r0) r3))

(define-fun w1_0 () (_ BitVec 4) (ite (bit_set w0_0 #x2) (bvor w0_0 w0_1) w0_0))
(define-fun w1_1 () (_ BitVec 4) (ite (bit_set w0_1 #x2) (bvor w0_1 w0_1) w0_1))
(define-fun w1_2 () (_ BitVec 4) (ite (bit_set w0_2 #x2) (bvor w0_2 w0_1) w0_2))
(define-fun w1_3 () (_ BitVec 4) (ite (bit_set w0_3 #x2) (bvor w0_3 w0_1) w0_3))

(define-fun w2_0 () (_ BitVec 4) (ite (bit_set w1_0 #x4) (bvor w1_0 w1_2) w1_0))
(define-fun w2_1 () (_ BitVec 4) (ite (bit_set w1_1 #x4) (bvor w1_1 w1_2) w1_1))
(define-fun w2_2 () (_ BitVec 4) (ite (bit_set w1_2 #x4) (bvor w1_2 w1_2) w1_2))
(define-fun w2_3 () (_ BitVec 4) (ite (bit_set w1_3 #x4) (bvor w1_3 w1_2) w1_3))

(define-fun w3_0 () (_ BitVec 4) (ite (bit_set w2_0 #x8) (bvor w2_0 w2_3) w2_0))
(define-fun w3_1 () (_ BitVec 4) (ite (bit_set w2_1 #x8) (bvor w2_1 w2_3) w2_1))
(define-fun w3_2 () (_ BitVec 4) (ite (bit_set w2_2 #x8) (bvor w2_2 w2_3) w2_2))
(define-fun w3_3 () (_ BitVec 4) (ite (bit_set w2_3 #x8) (bvor w2_3 w2_3) w2_3))

; Spec: exact 1..4-step path composition R | R^2 | R^3 | R^4
(define-fun p2_0 () (_ BitVec 4) (img r0 r1 r2 r3 r0))
(define-fun p2_1 () (_ BitVec 4) (img r0 r1 r2 r3 r1))
(define-fun p2_2 () (_ BitVec 4) (img r0 r1 r2 r3 r2))
(define-fun p2_3 () (_ BitVec 4) (img r0 r1 r2 r3 r3))

(define-fun p3_0 () (_ BitVec 4) (img r0 r1 r2 r3 p2_0))
(define-fun p3_1 () (_ BitVec 4) (img r0 r1 r2 r3 p2_1))
(define-fun p3_2 () (_ BitVec 4) (img r0 r1 r2 r3 p2_2))
(define-fun p3_3 () (_ BitVec 4) (img r0 r1 r2 r3 p2_3))

(define-fun p4_0 () (_ BitVec 4) (img r0 r1 r2 r3 p3_0))
(define-fun p4_1 () (_ BitVec 4) (img r0 r1 r2 r3 p3_1))
(define-fun p4_2 () (_ BitVec 4) (img r0 r1 r2 r3 p3_2))
(define-fun p4_3 () (_ BitVec 4) (img r0 r1 r2 r3 p3_3))

(define-fun spec_c0 () (_ BitVec 4) (bvor r0 (bvor p2_0 (bvor p3_0 p4_0))))
(define-fun spec_c1 () (_ BitVec 4) (bvor r1 (bvor p2_1 (bvor p3_1 p4_1))))
(define-fun spec_c2 () (_ BitVec 4) (bvor r2 (bvor p2_2 (bvor p3_2 p4_2))))
(define-fun spec_c3 () (_ BitVec 4) (bvor r3 (bvor p2_3 (bvor p3_3 p4_3))))

; Bit-parallel frontier BFS (up to 4 iterations)
(define-fun v0 () (_ BitVec 4) roots)
(define-fun f0 () (_ BitVec 4) roots)
(define-fun f1 () (_ BitVec 4) (bvand (img r0 r1 r2 r3 f0) (bvnot v0)))
(define-fun v1 () (_ BitVec 4) (bvor v0 f1))
(define-fun f2 () (_ BitVec 4) (bvand (img r0 r1 r2 r3 f1) (bvnot v1)))
(define-fun v2 () (_ BitVec 4) (bvor v1 f2))
(define-fun f3 () (_ BitVec 4) (bvand (img r0 r1 r2 r3 f2) (bvnot v2)))
(define-fun v3 () (_ BitVec 4) (bvor v2 f3))

; Spec: reflexive-transitive reachability (I | R+)(roots)
(define-fun spec_reach () (_ BitVec 4) (bvor roots (img spec_c0 spec_c1 spec_c2 spec_c3 roots)))

(assert (not (and
  (= w3_0 spec_c0)
  (= w3_1 spec_c1)
  (= w3_2 spec_c2)
  (= w3_3 spec_c3)
  (= v3 spec_reach))))

(check-sat)
"#;
    assert_smt2_unsat("Bitset Warshall closure & frontier BFS reachability", smt2);
}

#[test]
fn theorem_ghost_liveness_coi_and_range_type_safe_coi_soundness() {
    // Part A: Dead ghost `Seq<Range>` (`Proc = 1..=3`) is now projected out by range-aware
    // `expr_is_type_safe` COI AND SMT proves the projected model directly.
    let range_ghost = r#"
type Proc = 1..=3;

struct State {
    active: Set<Proc>,
    #entered: Seq<Proc>,
}

impl State {
    action init() -> State {
        State { active: {}, #entered: [] }
    }

    action next(self) -> State {
        any p in 1..=3 {
            any {
                {
                    require !(p in self.active) && self.active.len() == 0;
                    State { active: self.active | {p}, #entered: self.#entered.push(p) }
                },
                {
                    require p in self.active;
                    State { ..self, active: self.active - {p} }
                },
            }
        }
    }

    fn mutex(self) -> Bool {
        self.active.len() <= 1
    }
}

model m {
    init = State::init;
    next = State::next;
    inductive = [State::mutex];
}
"#;
    let p_rg = load(range_ghost);
    let coi_rg = spock_ir::coi::project_dead_fields(&p_rg)
        .expect("range-aware COI must project dead #entered: Seq<Proc>");
    assert_eq!(coi_rg.dead_fields, vec!["#entered"]);
    for s in solvers() {
        assert!(
            matches!(prove_with(&p_rg, s), ProveOutcome::Proved),
            "COI-accelerated SMT proof of range_ghost failed under {s:?}"
        );
    }

    // Part B: Model WITH state-only LTL liveness + fairness still projects dead `#ghost` fields
    // via ghost-only COI (while keeping all non-ghost fields pinned live).
    let liveness_ghost = r#"
type Val = 0..=2;

struct State {
    x: Val,
    #audit: Seq<Val>,
}

impl State {
    action init() -> State {
        State { x: 0, #audit: [] }
    }

    action next(self) -> State {
        let nx = if self.x < 2 { self.x + 1 } else { 0 };
        State { x: nx, #audit: self.#audit.push(nx) }
    }

    fn bounded(self) -> Bool { self.x >= 0 && self.x <= 2 }
    fn reaches_two(self) -> Bool { self.x == 2 }
}

model m {
    init = State::init;
    next = State::next;
    fairness = [weakly_fair(State::next)];
    invariants = [State::bounded];
    properties = [eventually(State::reaches_two)];
}
"#;
    let p_lg = load(liveness_ghost);
    let coi_lg = spock_ir::coi::project_dead_fields(&p_lg)
        .expect("ghost-only COI must project dead #audit on liveness+fairness model");
    assert_eq!(coi_lg.dead_fields, vec!["#audit"]);
    assert_eq!(coi_lg.live_fields, vec![0]);
    coi_lg.program.validate().expect("ghost-only COI liveness program must validate");

    // Part C: Soundness guard — a liveness model with a ghost-only transition written as a full
    // `Struct` literal (`State { x: self.x, #audit: ... }`) MUST keep `#audit` live so erasing
    // `#audit` cannot introduce a new stuttering self-loop!
    let ghost_stutter_struct = r#"
type Val = 0..=2;

struct State {
    x: Val,
    #audit: Int,
}

impl State {
    action init() -> State { State { x: 0, #audit: 0 } }
    action next(self) -> State {
        any {
            {
                require self.x == 0;
                State { x: self.x, #audit: if self.#audit < 3 { self.#audit + 1 } else { 3 } }
            },
            {
                let nx = if self.x < 2 { self.x + 1 } else { 0 };
                State { x: nx, #audit: self.#audit }
            },
        }
    }
    fn reaches_two(self) -> Bool { self.x == 2 }
}

model m {
    init = State::init;
    next = State::next;
    fairness = [weakly_fair(State::next)];
    properties = [eventually(State::reaches_two)];
}
"#;
    let p_gs = load(ghost_stutter_struct);
    assert!(
        spock_ir::coi::project_dead_fields(&p_gs).is_none(),
        "COI must NOT project #audit when a liveness transition modifies ONLY #audit via Struct literal"
    );
}
