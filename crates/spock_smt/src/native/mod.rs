//! Pure-Rust proof-producing CDCL(T) SMT solver (`spock_smt::native`).
//!
//! Designed to replace external `z3` / `cvc5` subprocesses with an in-process, self-certifying,
//! wasm32-compatible SMT engine tailored to Spock's verification conditions (EUF, LIA/LRA,
//! Arrays, ADTs, quantifiers, and specialized theories).

#![allow(dead_code)]

pub mod adt;
pub mod arrays;
pub mod ast;
pub mod bv;
pub mod cert;
pub mod combine;
pub mod euf;
pub mod fp;
pub mod lia;
pub mod model;
pub mod parser;
pub mod proof;
pub mod quant;
pub mod rational;
pub mod sat;
pub mod seq;

use std::time::Duration;
#[cfg(not(target_arch = "wasm32"))]
use std::time::Instant;

use rustc_hash::FxHashMap;

use crate::native::ast::TermId;
use crate::native::combine::{IncrementalEngine, NativeSolveResult};
use crate::native::model::Model;
use crate::native::parser::{Command, parse_command, parse_one_raw, parse_sexps, parse_term};
use crate::native::sat::ResourceBudget;
use crate::sexp::Sexp;
use crate::solver::CheckSat;

/// In-process pure-Rust SMT-LIB2 session implementing the same protocol as external Z3/cvc5,
/// with persistent incremental `push`/`pop` solving via assumption activation literals.
pub struct NativeSession {
    engine: IncrementalEngine,
    assertions: Vec<TermId>,
    assertion_scopes: Vec<usize>,
    scope_marks: Vec<usize>,
    last_model: Option<Model>,
    timeout: Duration,
    max_steps: Option<u64>,
    /// Whole-proof deadline (issue #123); the per-query budget ends at whichever comes first.
    #[cfg(not(target_arch = "wasm32"))]
    deadline: Option<Instant>,
    /// Whole-proof cancellation handle (issue #123).
    cancel: Option<crate::abort::CancelToken>,
    transcript: Option<String>,
}

impl NativeSession {
    pub fn start(timeout: Duration, record: bool) -> Self {
        Self {
            engine: IncrementalEngine::new(),
            assertions: Vec::new(),
            assertion_scopes: Vec::new(),
            scope_marks: Vec::new(),
            last_model: None,
            timeout,
            max_steps: None,
            #[cfg(not(target_arch = "wasm32"))]
            deadline: None,
            cancel: None,
            transcript: record.then(String::new),
        }
    }

    /// Sets the whole-proof deadline polled by every `check_sat`.
    #[cfg(not(target_arch = "wasm32"))]
    pub fn set_deadline(&mut self, deadline: Option<Instant>) {
        self.deadline = deadline;
    }

    /// Sets the whole-proof cancellation token polled by every `check_sat`.
    pub fn set_cancel(&mut self, cancel: Option<crate::abort::CancelToken>) {
        self.cancel = cancel;
    }

    pub fn set_max_steps(&mut self, max_steps: Option<u64>) {
        self.max_steps = max_steps;
    }

    pub fn reset(&mut self) {
        self.engine = IncrementalEngine::new();
        self.assertions.clear();
        self.assertion_scopes.clear();
        self.scope_marks.clear();
        self.last_model = None;
    }

    pub fn send(&mut self, commands: &str) -> Result<(), String> {
        if let Some(log) = &mut self.transcript {
            log.push_str(commands);
        }
        let sexps = parse_sexps(commands)?;
        for sexp in &sexps {
            let cmd = parse_command(self.engine.arena_mut(), sexp)?;
            match cmd {
                Command::SetLogic(_)
                | Command::SetOption(_, _)
                | Command::SetInfo(_, _)
                | Command::DeclareSort { .. }
                | Command::DeclareDatatypes(_)
                | Command::DeclareFun { .. }
                | Command::DefineFun { .. }
                | Command::Exit => {}
                Command::Assert(term) => {
                    self.last_model = None;
                    self.assertions.push(term);
                    self.assertion_scopes.push(self.scope_marks.len());
                }
                Command::Push(n) => {
                    for _ in 0..n {
                        self.scope_marks.push(self.assertions.len());
                        self.engine.push();
                    }
                }
                Command::Pop(n) => {
                    self.last_model = None;
                    for _ in 0..n {
                        if let Some(mark) = self.scope_marks.pop() {
                            self.assertions.truncate(mark);
                            self.assertion_scopes.truncate(mark);
                            self.engine.pop(mark);
                        }
                    }
                }
                Command::Reset => {
                    self.reset();
                }
                Command::ResetAssertions => {
                    self.last_model = None;
                    let saved_arena = std::mem::take(self.engine.arena_mut());
                    self.engine = IncrementalEngine::with_arena(saved_arena);
                    self.assertions.clear();
                    self.assertion_scopes.clear();
                    self.scope_marks.clear();
                }
                Command::CheckSat
                | Command::CheckSatAssuming(_)
                | Command::GetValue(_)
                | Command::GetInfo(_) => {}
            }
        }
        Ok(())
    }

    pub fn check_sat(&mut self) -> Result<CheckSat, String> {
        if let Some(log) = &mut self.transcript {
            log.push_str("(check-sat)\n");
        }
        let budget = ResourceBudget {
            #[cfg(not(target_arch = "wasm32"))]
            deadline: {
                let per_query = (!self.timeout.is_zero())
                    .then(|| Instant::now().checked_add(self.timeout))
                    .flatten();
                match (per_query, self.deadline) {
                    (Some(a), Some(b)) => Some(a.min(b)),
                    (a, b) => a.or(b),
                }
            },
            max_steps: self.max_steps,
            cancel: self.cancel.clone(),
        };
        match self.engine.check_sat(&self.assertions, &self.assertion_scopes, budget) {
            NativeSolveResult::Sat(model) => {
                self.last_model = Some(model);
                Ok(CheckSat::Sat)
            }
            NativeSolveResult::Unsat(_proof) => {
                self.last_model = None;
                Ok(CheckSat::Unsat)
            }
            NativeSolveResult::Unknown(reason) => {
                self.last_model = None;
                Ok(CheckSat::Unknown(reason))
            }
        }
    }

    pub fn get_values(&mut self, exprs: &[String]) -> Result<Vec<Sexp>, String> {
        if exprs.is_empty() {
            return Ok(Vec::new());
        }
        if let Some(log) = &mut self.transcript {
            log.push_str("(get-value (");
            for (i, e) in exprs.iter().enumerate() {
                if i > 0 {
                    log.push(' ');
                }
                log.push_str(e);
            }
            log.push_str("))\n");
        }
        let model = self
            .last_model
            .as_ref()
            .ok_or_else(|| "get-value called without a Sat model".to_owned())?;
        let env = FxHashMap::default();
        let mut out = Vec::with_capacity(exprs.len());
        for expr in exprs {
            let sexp = parse_one_raw(expr)?;
            let term = parse_term(self.engine.arena_mut(), &sexp, &env)?;
            let val = model.eval(self.engine.arena(), term);
            out.push(val.to_sexp(self.engine.arena()));
        }
        Ok(out)
    }

    pub fn transcript(&self) -> Option<&str> {
        self.transcript.as_deref()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::solver::{Session, Solver};

    fn check_native_vs_z3(script: &str, expected: CheckSat) {
        let mut native = NativeSession::start(Duration::from_secs(5), false);
        native.send(script).expect("native parse failed");
        let n_res = native.check_sat().expect("native check_sat failed");
        assert_eq!(n_res, expected, "native verdict mismatch on:\n{script}");

        let mut z3 = Session::start(Solver::Z3, Duration::from_secs(5), false)
            .expect("z3 must be installed");
        z3.send(script).expect("z3 send failed");
        let z_res = z3.check_sat().expect("z3 check_sat failed");
        assert_eq!(n_res, z_res, "native vs z3 mismatch on:\n{script}");
    }

    #[test]
    fn phase1_euf_congruence_and_uninterpreted_sorts_match_z3() {
        check_native_vs_z3(
            r#"
            (declare-sort T 0)
            (declare-const a T)
            (declare-const b T)
            (declare-const c T)
            (declare-fun f (T) T)
            (assert (= a b))
            (assert (= b c))
            (assert (not (= (f (f a)) (f (f c)))))
            "#,
            CheckSat::Unsat,
        );
        check_native_vs_z3(
            r#"
            (declare-sort T 0)
            (declare-const a T)
            (declare-const b T)
            (declare-fun f (T) T)
            (assert (not (= (f a) (f b))))
            "#,
            CheckSat::Sat,
        );
    }

    #[test]
    fn phase1_lia_and_lra_branch_and_bound_gcd_and_div_mod_match_z3() {
        // Strict LRA conflict
        check_native_vs_z3(
            r#"
            (declare-const x Real)
            (declare-const y Real)
            (assert (> x 1.5))
            (assert (> y 2.5))
            (assert (<= (+ x y) 4.0))
            "#,
            CheckSat::Unsat,
        );
        // LIA GCD infeasibility (2x + 2y = 1)
        check_native_vs_z3(
            r#"
            (declare-const x Int)
            (declare-const y Int)
            (assert (= (+ (* 2 x) (* 2 y)) 1))
            "#,
            CheckSat::Unsat,
        );
        // LIA branch-and-bound: 2x + 3y = 7, x >= 0, y >= 0, x <= 1 -> only y = 7/3 or y = 5/3 (UNSAT!)
        check_native_vs_z3(
            r#"
            (declare-const x Int)
            (declare-const y Int)
            (assert (= (+ (* 2 x) (* 3 y)) 7))
            (assert (>= x 0))
            (assert (<= x 1))
            (assert (>= y 0))
            "#,
            CheckSat::Unsat,
        );
        // Same with x <= 2 -> SAT (x = 2, y = 1)
        check_native_vs_z3(
            r#"
            (declare-const x Int)
            (declare-const y Int)
            (assert (= (+ (* 2 x) (* 3 y)) 7))
            (assert (>= x 0))
            (assert (<= x 2))
            (assert (>= y 0))
            "#,
            CheckSat::Sat,
        );
        // Euclidean div/mod + abs
        check_native_vs_z3(
            r#"
            (declare-const x Int)
            (assert (= x (- 7)))
            (assert (not (and (= (div x 3) (- 3)) (= (mod x 3) 2) (= (abs x) 7))))
            "#,
            CheckSat::Unsat,
        );
    }

    #[test]
    fn phase1_arrays_row1_row2_const_ext_and_mbtc_match_z3() {
        // ROW1 + ROW2 + ConstArray
        check_native_vs_z3(
            r#"
            (declare-const a (Array Int Int))
            (declare-const i Int)
            (declare-const j Int)
            (assert (= a (store ((as const (Array Int Int)) 0) i 42)))
            (assert (not (= i j)))
            (assert (not (= (select a j) 0)))
            "#,
            CheckSat::Unsat,
        );
        // Extensionality: a != b, yet a and b are equal stores
        check_native_vs_z3(
            r#"
            (declare-const a (Array Int Bool))
            (declare-const b (Array Int Bool))
            (declare-const k Int)
            (assert (= a (store b k (select b k))))
            (assert (not (= a b)))
            "#,
            CheckSat::Unsat,
        );
        // Combined EUF + LIA + Arrays (MBTC): x + 1 = y + 1 => f(x) = f(y)
        check_native_vs_z3(
            r#"
            (declare-const x Int)
            (declare-const y Int)
            (declare-fun f (Int) Int)
            (assert (= (+ x 1) (+ y 1)))
            (assert (not (= (f x) (f y))))
            "#,
            CheckSat::Unsat,
        );
        // Combined EUF + LIA: f(x) != f(y) /\ 0 <= x <= 1 /\ 0 <= y <= 1 /\ x + y = 1 -> SAT!
        check_native_vs_z3(
            r#"
            (declare-const x Int)
            (declare-const y Int)
            (declare-fun f (Int) Int)
            (assert (not (= (f x) (f y))))
            (assert (>= x 0)) (assert (<= x 1))
            (assert (>= y 0)) (assert (<= y 1))
            (assert (= (+ x y) 1))
            "#,
            CheckSat::Sat,
        );
    }

    #[test]
    fn phase1_adts_structs_enums_options_and_match_match_z3() {
        // Spock-like State struct + Opt_0 map + match
        let script = r#"
            (declare-datatypes ((Opt_0 0) (State 0)) (
              ((OptNone_0) (OptSome_0 (opt_val_0 Int)))
              ((mk_State (T_0_f0 Int) (T_0_f1 (Array Int Opt_0))))
            ))
            (declare-const s0 State)
            (declare-const s1 State)
            (assert (= (T_0_f0 s0) 0))
            (assert (= (T_0_f1 s0) ((as const (Array Int Opt_0)) OptNone_0)))
            (assert (= s1 (mk_State (+ (T_0_f0 s0) 1) (store (T_0_f1 s0) 5 (OptSome_0 99)))))
            (assert (match (select (T_0_f1 s1) 5)
              ((OptNone_0 true)
               ((OptSome_0 v) (not (= (+ v (T_0_f0 s1)) 100))))))
        "#;
        check_native_vs_z3(script, CheckSat::Unsat);

        // Satisfiable ADT + model extraction via `get_values`
        let sat_script = r#"
            (declare-datatypes ((Opt_0 0) (State 0)) (
              ((OptNone_0) (OptSome_0 (opt_val_0 Int)))
              ((mk_State (T_0_f0 Int) (T_0_f1 (Array Int Opt_0))))
            ))
            (declare-const s0 State)
            (assert (= (T_0_f0 s0) 7))
            (assert (= (select (T_0_f1 s0) 3) (OptSome_0 42)))
        "#;
        let mut native = NativeSession::start(Duration::from_secs(5), false);
        native.send(sat_script).unwrap();
        assert_eq!(native.check_sat().unwrap(), CheckSat::Sat);
        let vals = native
            .get_values(&[
                "(T_0_f0 s0)".to_owned(),
                "(opt_val_0 (select (T_0_f1 s0) 3))".to_owned(),
                "((_ is OptSome_0) (select (T_0_f1 s0) 3))".to_owned(),
            ])
            .unwrap();
        assert_eq!(vals[0], Sexp::Atom("7".to_owned()));
        assert_eq!(vals[1], Sexp::Atom("42".to_owned()));
        assert_eq!(vals[2], Sexp::Atom("true".to_owned()));
    }

    #[test]
    fn lost_update_depth0_wd_regression() {
        let script = r#"
            (declare-datatypes ((T_0 0)) (((T_0_a0)(T_0_a1))))
            (declare-datatypes ((T_1 0)) (((T_1_c0)(T_1_c1)(T_1_c2))))
            (declare-datatypes ((Opt_3 0)) (((OptNone_3) (OptSome_3 (opt_val_3 T_1)))))
            (declare-datatypes ((Opt_1 0)) (((OptNone_1) (OptSome_1 (opt_val_1 Int)))))
            (declare-datatypes ((T_2 0)) (((mk_T_2 (T_2_f0 Int) (T_2_f1 (Array T_0 Opt_3)) (T_2_f2 (Array T_0 Opt_1))))))
            (declare-const s_0 T_2)
            (declare-const act_0 Int)
            (assert (and (= act_0 0) (= s_0 (mk_T_2 0 (store (store ((as const (Array T_0 Opt_3)) OptNone_3) T_0_a0 (OptSome_3 T_1_c0)) T_0_a1 (OptSome_3 T_1_c0)) (store (store ((as const (Array T_0 Opt_1)) OptNone_1) T_0_a0 (OptSome_1 0)) T_0_a1 (OptSome_1 0))))))
            (declare-const __step_ch_2_ev0_1 T_0)
            (assert (not (=> (= (opt_val_3 (select (T_2_f1 s_0) __step_ch_2_ev0_1)) T_1_c1) ((_ is OptSome_1) (select (T_2_f2 s_0) __step_ch_2_ev0_1)))))
        "#;
        check_native_vs_z3(script, CheckSat::Unsat);
    }

    #[test]
    fn p1k_sets_wd_regression() {
        let script = r#"
            (declare-datatypes ((T_0 0)) (((T_0_a0)(T_0_a1))))
            (declare-datatypes ((Tup_3 0)) (((mk_Tup_3 (tup_3_0 Int) (tup_3_1 Int)))))
            (declare-datatypes ((T_2 0)) (((T_2_c0)(T_2_c1 (T_2_c1_f0 Int)))))
            (declare-datatypes ((T_1 0)) (((mk_T_1 (T_1_f0 (Array Int Bool)) (T_1_f1 (Array Tup_3 Bool)) (T_1_f2 (Array Tup_3 Bool)) (T_1_f3 (Array Bool Bool)) (T_1_f4 (Array (Array Int Bool) Bool)) (T_1_f5 (Array T_2 Bool)) (T_1_f6 Int) (T_1_f7 (Array T_0 Bool))))))
            (declare-const c_0 T_0)
            (assert (= c_0 T_0_a0))
            (declare-const s_0 T_1)
            (declare-const act_0 Int)
            (assert (and (= act_0 0) (= s_0 (mk_T_1 (store (store ((as const (Array Int Bool)) false) 0 true) 1 true) (store (store ((as const (Array Tup_3 Bool)) false) (mk_Tup_3 0 5) true) (mk_Tup_3 1 1) true) (store (store ((as const (Array Tup_3 Bool)) false) (mk_Tup_3 0 9) true) (mk_Tup_3 1 1) true) (store (store ((as const (Array Bool Bool)) false) true true) false true) (store (store ((as const (Array (Array Int Bool) Bool)) false) (store ((as const (Array Int Bool)) false) 1 true) true) (store (store ((as const (Array Int Bool)) false) 0 true) 1 true) true) (store (store ((as const (Array T_2 Bool)) false) T_2_c0 true) (T_2_c1 0) true) 0 ((as const (Array T_0 Bool)) true)))))
            (assert (not (forall ((__q_12 (Array Int Bool))) (=> (select (T_1_f4 s_0) __q_12) (=> (not (and (exists ((__u0_14 Int)) (select __q_12 __u0_14)) (forall ((__u1_15 Int) (__u2_16 Int)) (=> (and (select __q_12 __u1_15) (select __q_12 __u2_16)) (= __u1_15 __u2_16))))) (not (= (T_1_f6 s_0) 0)))))))
        "#;
        let mut native = NativeSession::start(Duration::from_secs(5), false);
        native.send(script).unwrap();
        assert_eq!(native.check_sat().unwrap(), CheckSat::Sat);
    }

    #[test]
    fn incremental_push_pop_nested_scopes_match_z3_and_preserve_soundness() {
        let has_z3 = std::process::Command::new("z3")
            .arg("--version")
            .output()
            .is_ok_and(|o| o.status.success());

        // Exercise nested `(push 1)` / `(pop 1)` across LIA, EUF, Arrays, and finite-domain ADTs,
        // ensuring base-scope learned clauses survive while popped assertions never leak.
        let mut native = NativeSession::start(Duration::from_secs(5), false);
        let mut z3 =
            has_z3.then(|| Session::start(Solver::Z3, Duration::from_secs(5), false).unwrap());

        let send_both = |n: &mut NativeSession, z: &mut Option<Session>, cmd: &str| {
            n.send(cmd).expect("native send");
            if let Some(zs) = z.as_mut() {
                zs.send(cmd).expect("z3 send");
            }
        };
        let check_both =
            |n: &mut NativeSession, z: &mut Option<Session>, label: &str| -> CheckSat {
                let nr = n.check_sat().expect("native check_sat");
                if let Some(zs) = z.as_mut() {
                    let zr = zs.check_sat().expect("z3 check_sat");
                    assert_eq!(nr, zr, "incremental push/pop mismatch vs Z3 at `{label}`");
                }
                nr
            };

        let preamble = r#"
            (declare-datatypes ((RM 0)) (((r1) (r2) (r3))))
            (declare-datatypes ((Msg 0)) (((Prep (p_rm RM)) (Commit) (Abort))))
            (declare-const x Int)
            (declare-const y Int)
            (declare-const m (Array RM Int))
            (declare-const msgs (Array Msg Bool))
            (assert (and (<= 0 x) (<= x 10)))
            (assert (and (<= 0 y) (<= y 10)))
            (assert (= (select m r1) x))
            (assert (= (select m r2) y))
        "#;
        send_both(&mut native, &mut z3, preamble);
        assert_eq!(check_both(&mut native, &mut z3, "base_sat"), CheckSat::Sat);

        // Deterministic seeded multi-scope sequence mixing SAT, UNSAT, nested pushes, and array stores.
        let mut rng: u64 = 0x5EED_C0DE_1234_ABCD;
        let mut next_u64 = || {
            rng = rng.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            rng
        };

        for round in 0..24 {
            let a = (next_u64() % 13) as i64;
            let b = (next_u64() % 13) as i64;
            let add_commit = (next_u64() & 1) == 1;
            let req_sum = (next_u64() % 25) as i64;

            send_both(&mut native, &mut z3, "(push 1)\n");
            let scope1 = format!(
                "(assert (= (+ x y) {req_sum}))\n\
                 (assert (= msgs (store ((as const (Array Msg Bool)) false) {} true)))\n",
                if add_commit { "Commit" } else { "Abort" }
            );
            send_both(&mut native, &mut z3, &scope1);
            let r1 = check_both(&mut native, &mut z3, &format!("round_{round}_scope1"));
            assert_eq!(
                r1,
                if req_sum <= 20 { CheckSat::Sat } else { CheckSat::Unsat },
                "round {round} scope1 arithmetic sanity"
            );

            // Nested scope 2: push a conflicting or satisfiable array + arithmetic constraint.
            send_both(&mut native, &mut z3, "(push 1)\n");
            let scope2 = format!(
                "(assert (= (select (store m r3 {a}) r1) {b}))\n\
                 (assert (select msgs Commit))\n"
            );
            send_both(&mut native, &mut z3, &scope2);
            let r2 = check_both(&mut native, &mut z3, &format!("round_{round}_scope2"));
            let expected_r2 = if req_sum <= 20
                && add_commit
                && b <= 10
                && req_sum - b >= 0
                && req_sum - b <= 10
            {
                CheckSat::Sat
            } else {
                CheckSat::Unsat
            };
            assert_eq!(r2, expected_r2, "round {round} scope2 exact expectation");

            send_both(&mut native, &mut z3, "(pop 1)\n");
            // Popping scope 2 must restore scope 1's exact satisfiability!
            assert_eq!(check_both(&mut native, &mut z3, &format!("round_{round}_after_pop2")), r1);
            send_both(&mut native, &mut z3, "(pop 1)\n");
            // Popping scope 1 must restore base satisfiability (no leaked clauses)!
            assert_eq!(
                check_both(&mut native, &mut z3, &format!("round_{round}_after_pop1")),
                CheckSat::Sat
            );
        }

        // Also verify glue-clause export and ProofCert DRAT-trim + CertCache + tamper rejection.
        let glue = native.engine.export_glue_clauses(4, 8);
        assert!(glue.iter().all(|c| !c.is_empty() && c.len() <= 8));

        let unsat_script = r#"
            (declare-const a Int)
            (declare-const b Int)
            (declare-const arr (Array Int Int))
            (assert (= (select (store arr 1 (+ a b)) 1) 10))
            (assert (<= a 4))
            (assert (<= b 5))
        "#;
        let mut arena = ast::TermArena::new();
        let mut asserts = Vec::new();
        for sexp in parse_sexps(unsat_script).unwrap() {
            if let Command::Assert(t) = parse_command(&mut arena, &sexp).unwrap() {
                asserts.push(t);
            }
        }
        let NativeSolveResult::Unsat(trace) =
            combine::solve_assertions(&mut arena, &asserts, ResourceBudget::default())
        else {
            panic!("expected UNSAT for cert roundtrip test");
        };
        let digest = spock_cache::Digest::of(&unsat_script);
        let cert = cert::ProofCert::from_trace(digest, &trace);
        assert!(cert.verify(), "trimmed ProofCert must verify");
        let mut cache = cert::CertCache::default();
        assert!(
            cache.insert_verified(cert.clone()),
            "valid ProofCert must be accepted by CertCache"
        );
        assert!(cache.get(&digest).is_some(), "CertCache lookup must hit");
        let mut tampered = cert;
        tampered.proof.rup_steps.pop();
        assert!(!tampered.verify(), "tampered ProofCert must be rejected");
        assert!(
            !cache.insert_verified(tampered),
            "CertCache must refuse unverified / tampered ProofCert"
        );
    }
}
