//! CDCL(T) orchestrator combining SAT, EUF, LIA/LRA, Arrays, and Algebraic Datatypes
//! via Model-Based Theory Combination (MBTC).

use rustc_hash::{FxHashMap, FxHashSet};

use crate::cdcl::{Lit, Var};
use crate::native::adt::{AdtLemma, AdtTheory};
use crate::native::arrays::{ArrayLemma, ArrayTheory};
use crate::native::ast::{BvCmpOp, RoundingMode, Sort, SortId, Term, TermArena, TermId};
use crate::native::bv::{BvBlaster, BvSink};
use crate::native::euf::{EufSolver, FuncTag, NodeId};
use crate::native::lia::{ArithCheck, ArithVar, LiaSolver};
use crate::native::model::{Model, ModelVal};
use crate::native::proof::{ProofTrace, TheoryLemmaKind};
use crate::native::quant::{
    QuantTheory, eval_under_model_for_mbqi, extract_array_finite_support,
    extract_finite_member_domain, extract_guarded_finite_member_domain, extract_int_range_bounds,
    model_val_to_term, simplify_quantifier_der, simplify_quantifier_der_with_supports, substitute,
    try_expand_finite_quantifier,
};
use crate::native::rational::{BigInt, BigRat};
use crate::native::sat::{
    CdclResult, CdclT, ResourceBudget, SatContext, TheoryAction, TheorySolver,
};
use crate::native::seq::SeqTheory;

/// Result of solving an SMT problem with the native CDCL(T) engine.
#[derive(Debug, Clone)]
pub enum NativeSolveResult {
    Sat(Model),
    Unsat(ProofTrace),
    Unknown(String),
}

/// Key identifying a canonical linear bound atom: `var <= bound` (or `<`, `>=`, `>`).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct ArithAtomKey {
    var: ArithVar,
    bound: BigRat,
    is_upper: bool,
    strict: bool,
}

#[derive(Debug, Clone, Default)]
struct VarHooks {
    /// `Bool`-sorted EUF nodes linked to this SAT var: `(node, is_negated)`.
    euf_bool_nodes: Vec<(NodeId, bool)>,
    /// If this SAT var represents `lhs = rhs` in EUF.
    euf_eq: Option<(NodeId, NodeId)>,
    /// If this SAT var represents a linear arithmetic bound.
    arith_bound: Option<ArithAtomKey>,
}

/// Abstraction over initial clausification (`CdclT`) vs mid-search lemma emission (`SatContext`).
trait ClauseSink {
    fn fresh_var(&mut self) -> Var;
    fn add_clause(&mut self, lits: Vec<Lit>, kind: TheoryLemmaKind);
}

struct InitSink<'a>(&'a mut CdclT);

impl ClauseSink for InitSink<'_> {
    fn fresh_var(&mut self) -> Var {
        self.0.fresh_var()
    }
    fn add_clause(&mut self, lits: Vec<Lit>, _kind: TheoryLemmaKind) {
        self.0.add_clause(lits);
    }
}

struct DynamicSink<'a, 'b> {
    ctx: &'a mut SatContext<'b>,
    lemmas: Vec<(Vec<Lit>, TheoryLemmaKind)>,
}

impl ClauseSink for DynamicSink<'_, '_> {
    fn fresh_var(&mut self) -> Var {
        self.ctx.fresh_var()
    }
    fn add_clause(&mut self, lits: Vec<Lit>, kind: TheoryLemmaKind) {
        self.lemmas.push((lits, kind));
    }
}

struct BvSinkAdapter<'a> {
    sink: &'a mut dyn ClauseSink,
    max_var: u32,
}

impl BvSink for BvSinkAdapter<'_> {
    fn fresh_var(&mut self) -> u32 {
        let v = self.sink.fresh_var();
        if v > self.max_var {
            self.max_var = v;
        }
        v
    }
    fn add_clause(&mut self, lits: Vec<Lit>, kind: TheoryLemmaKind) {
        self.sink.add_clause(lits, kind);
    }
}

/// Combined theory state plugged into [`CdclT`].
pub(crate) struct CombinedTheory {
    pub(crate) arena: TermArena,
    euf: EufSolver,
    lia: LiaSolver,
    arrays: ArrayTheory,
    adt: AdtTheory,
    quant: QuantTheory,
    seq: SeqTheory,
    bv: BvBlaster,

    true_lit: Lit,
    true_node: NodeId,
    false_node: NodeId,

    term_to_lit: FxHashMap<TermId, Lit>,
    eq_to_lit: FxHashMap<(TermId, TermId), Lit>,
    arith_atoms: FxHashMap<ArithAtomKey, Lit>,
    /// Sorted 1D upper-bound atoms `(k, lit_for_var_le_k)` per integer `ArithVar`, used to emit
    /// O(N) binary order-encoding implications `var <= k1 => var <= k2`.
    int_var_bounds: FxHashMap<ArithVar, Vec<(BigInt, Lit)>>,
    var_hooks: Vec<VarHooks>,

    /// Numeric terms that also appear inside EUF/Arrays/ADTs (candidates for MBTC).
    shared_numeric_terms: Vec<TermId>,
    shared_numeric_set: FxHashSet<TermId>,
    /// Cached 0/1 integer `ArithVar` for each SAT bit literal linked into LIA (`bv2nat`/`int2bv`).
    bv_bit_arith: FxHashMap<Lit, ArithVar>,
    /// Bit-vector terms that also appear inside EUF/Arrays/ADTs/Seq (candidates for BV<->EUF MBTC).
    shared_bv_terms: Vec<TermId>,
    shared_bv_set: FxHashSet<TermId>,
    registered_terms: FxHashSet<TermId>,
    /// Non-constant integer division/modulo pairs `(a, b)` for model-driven linearization.
    div_mod_pairs: Vec<(TermId, TermId)>,
    div_mod_set: FxHashSet<(TermId, TermId)>,
    /// Nonlinear multiplication terms for model-driven linearization.
    nonlin_muls: Vec<TermId>,
    nonlin_mul_set: FxHashSet<TermId>,

    /// Set when the input contains constructs outside the complete QF fragment
    /// (bitvectors, real division by variable). UNSAT remains 100% sound;
    /// SAT downgrades to `Unknown` unless verified.
    unsupported_reason: Option<String>,
    budget: ResourceBudget,
    /// Dirty flags set by `on_assign` so `check_partial` is O(1) when a theory saw no new lits.
    euf_dirty: bool,
    lia_dirty: bool,
}

impl CombinedTheory {
    fn new(arena: TermArena, sat: &mut CdclT, budget: ResourceBudget) -> Self {
        let mut euf = EufSolver::new();
        let true_term = arena.true_term;
        let false_term = arena.false_term;
        let true_node = euf.ensure_node(true_term, true);
        let false_node = euf.ensure_node(false_term, true);

        let true_var = sat.fresh_var();
        let true_lit = Lit::pos(true_var);
        sat.add_clause(vec![true_lit]);

        let mut th = Self {
            arena,
            euf,
            lia: LiaSolver::new(),
            arrays: ArrayTheory::new(),
            adt: AdtTheory::new(),
            quant: QuantTheory::new(),
            seq: SeqTheory::new(),
            bv: BvBlaster::new(),
            true_lit,
            true_node,
            false_node,
            term_to_lit: FxHashMap::default(),
            eq_to_lit: FxHashMap::default(),
            arith_atoms: FxHashMap::default(),
            int_var_bounds: FxHashMap::default(),
            var_hooks: vec![VarHooks::default()],
            shared_numeric_terms: Vec::new(),
            shared_numeric_set: FxHashSet::default(),
            bv_bit_arith: FxHashMap::default(),
            shared_bv_terms: Vec::new(),
            shared_bv_set: FxHashSet::default(),
            registered_terms: FxHashSet::default(),
            div_mod_pairs: Vec::new(),
            div_mod_set: FxHashSet::default(),
            nonlin_muls: Vec::new(),
            nonlin_mul_set: FxHashSet::default(),
            unsupported_reason: None,
            budget,
            euf_dirty: false,
            lia_dirty: false,
        };
        th.term_to_lit.insert(true_term, true_lit);
        th.term_to_lit.insert(false_term, true_lit.not());
        th
    }

    fn ensure_hook_slot(&mut self, v: Var) {
        let idx = v as usize;
        if idx >= self.var_hooks.len() {
            self.var_hooks.resize_with(idx + 1, VarHooks::default);
        }
    }

    /// For every shared integer variable `t` (appearing in EUF/Arrays/ADTs) with adjacent
    /// 1D order-encoding bounds `(k_lo, l_lo)` and `(k_hi, l_hi)` where `1 <= k_hi - k_lo <= 8`,
    /// emits the universally valid domain-splitting clause:
    ///   `!(t <= k_lo) /\ (t <= k_hi) => (t = k_lo + 1 \/ ... \/ t = k_hi)`.
    /// This immediately exposes finite index ranges (like `1..=3` in Hanoi or `1..=4` in
    /// `bcast_byz`) to EUF congruence and array read-over-write at decision level 0/1 instead
    /// of waiting for MBTC at `check_full`.
    /// Model-driven exact linearization for non-constant `div`/`mod` and nonlinear `Mul`.
    /// Every returned term is a globally valid arithmetic tautology (`b = d => ...`), so it is
    /// sound to assert at root scope in both one-shot and incremental engines.
    fn refine_arith_from_model(&mut self, model: &Model) -> Vec<TermId> {
        let mut arith_lemmas = Vec::new();
        for &(a, b) in &self.div_mod_pairs {
            let vb = match model.eval(&self.arena, b) {
                ModelVal::Int(n) => n,
                _ => continue,
            };
            if vb.is_zero() {
                continue; // div/mod by 0 is uninterpreted in SMT-LIB2
            }
            let va = match model.eval(&self.arena, a) {
                ModelVal::Int(n) => n,
                _ => continue,
            };
            let (eq_q, eq_r) = va.div_rem_euclid(&vb);
            let q_t = self.arena.intern_term(Term::IntDiv(a, b), self.arena.int_sort);
            let r_t = self.arena.intern_term(Term::IntMod(a, b), self.arena.int_sort);
            let q_ok = match model.term_vals.get(&q_t) {
                Some(ModelVal::Int(v)) => *v == eq_q,
                None => true,
                _ => false,
            };
            let r_ok = match model.term_vals.get(&r_t) {
                Some(ModelVal::Int(v)) => *v == eq_r,
                None => true,
                _ => false,
            };
            if !q_ok || !r_ok {
                let d_term = self.arena.mk_int(vb.clone());
                let b_eq_d = self.arena.mk_eq(b, d_term);
                let dq = self.arena.intern_term(Term::Mul(vec![d_term, q_t]), self.arena.int_sort);
                let rhs = self.arena.intern_term(Term::Add(vec![dq, r_t]), self.arena.int_sort);
                let eq_div = self.arena.mk_eq(a, rhs);
                let zero = self.arena.mk_int(BigInt::ZERO);
                let abs_d = self.arena.mk_int(vb.abs());
                let r_ge0 = self.arena.intern_term(Term::Ge(r_t, zero), self.arena.bool_sort);
                let r_lt_d = self.arena.intern_term(Term::Lt(r_t, abs_d), self.arena.bool_sort);
                let body = self.arena.mk_and(vec![eq_div, r_ge0, r_lt_d]);
                arith_lemmas.push(self.arena.mk_implies(b_eq_d, body));
            }
        }
        for &mt in &self.nonlin_muls {
            let Term::Mul(args) = self.arena.term(mt).clone() else {
                continue;
            };
            let msort = self.arena.term_sort(mt);
            let cur_val = model.term_vals.get(&mt).cloned();
            let exact_val = model.eval(&self.arena, mt);
            if cur_val.as_ref().is_some_and(|cv| !model.val_eq(&self.arena, cv, &exact_val)) {
                if args.len() == 2 {
                    let (a, b) = (args[0], args[1]);
                    let va_val = model.eval(&self.arena, a);
                    let vb_val = model.eval(&self.arena, b);
                    let mk_const = |arena: &mut TermArena, v: &ModelVal| match v {
                        ModelVal::Int(n) => Some(arena.mk_int(n.clone())),
                        ModelVal::Real(r) => Some(arena.mk_real(r.clone())),
                        _ => None,
                    };
                    if let Some(ca) = mk_const(&mut self.arena, &va_val) {
                        let guard_t = self.arena.mk_eq(a, ca);
                        let lin = self.arena.intern_term(Term::Mul(vec![ca, b]), msort);
                        let eq = self.arena.mk_eq(mt, lin);
                        arith_lemmas.push(self.arena.mk_implies(guard_t, eq));
                    }
                    if let Some(cb) = mk_const(&mut self.arena, &vb_val) {
                        let guard_t = self.arena.mk_eq(b, cb);
                        let lin = self.arena.intern_term(Term::Mul(vec![cb, a]), msort);
                        let eq = self.arena.mk_eq(mt, lin);
                        arith_lemmas.push(self.arena.mk_implies(guard_t, eq));
                    }
                } else {
                    let mut guards = Vec::with_capacity(args.len());
                    let mut ok = true;
                    for &a in &args {
                        let av = model.eval(&self.arena, a);
                        let ct = match av {
                            ModelVal::Int(n) => self.arena.mk_int(n),
                            ModelVal::Real(r) => self.arena.mk_real(r),
                            _ => {
                                ok = false;
                                break;
                            }
                        };
                        guards.push(self.arena.mk_eq(a, ct));
                    }
                    if ok {
                        let pt = match exact_val {
                            ModelVal::Int(n) => Some(self.arena.mk_int(n)),
                            ModelVal::Real(r) => Some(self.arena.mk_real(r)),
                            _ => None,
                        };
                        if let Some(pt) = pt {
                            let g = self.arena.mk_and(guards);
                            let eq = self.arena.mk_eq(mt, pt);
                            arith_lemmas.push(self.arena.mk_implies(g, eq));
                        }
                    }
                }
            }
        }
        arith_lemmas
    }

    fn emit_bounded_int_domains<S: ClauseSink>(&mut self, sink: &mut S) {
        let mut emitted = FxHashSet::default();
        self.emit_bounded_int_domains_incremental(&mut emitted, sink);
    }

    fn emit_bounded_int_domains_incremental<S: ClauseSink>(
        &mut self,
        emitted: &mut FxHashSet<(TermId, i64, i64)>,
        sink: &mut S,
    ) {
        let mut splits: Vec<(TermId, i64, Lit, i64, Lit)> = Vec::new();
        for &term in &self.shared_numeric_terms {
            if self.arena.term_sort(term) != self.arena.int_sort {
                continue;
            }
            if matches!(self.arena.term(term), Term::IntConst(_)) {
                continue;
            }
            let Some(avar) = self.lia.var_of(term) else {
                continue;
            };
            let Some(chain) = self.int_var_bounds.get(&avar) else {
                continue;
            };
            if chain.len() < 2 {
                continue;
            }
            for w in chain.windows(2) {
                if let (Some(lo), Some(hi)) = (w[0].0.to_i64(), w[1].0.to_i64()) {
                    let span = hi.saturating_sub(lo);
                    if (1..=8).contains(&span) && emitted.insert((term, lo, hi)) {
                        splits.push((term, lo, w[0].1, hi, w[1].1));
                    }
                }
            }
        }
        for (term, lo, l_lo, hi, l_hi) in splits {
            let mut clause = Vec::with_capacity((hi - lo) as usize + 2);
            clause.push(l_lo);
            clause.push(l_hi.not());
            for k in (lo + 1)..=hi {
                let kt = self.arena.mk_int(BigInt::from(k));
                let eq = self.encode_eq(term, kt, sink);
                clause.push(eq);
            }
            sink.add_clause(clause, TheoryLemmaKind::LiaGcd);
        }
    }

    /// For every registered `select(arr, idx)` where `arr` has a provable finite boolean support
    /// `{e_1, ..., e_k}` (e.g. from `(assert (typeok s_1))`), emits the universally valid clause:
    ///   `select(arr, idx) => (idx = e_1 \/ ... \/ idx = e_k)`.
    /// This immediately exposes finite membership domains (like `p in self.corr` in `bcast_byz`)
    /// to EUF congruence and array read-over-write at decision level 1!
    fn emit_finite_support_selects<S: ClauseSink>(
        &mut self,
        known_supports: &FxHashMap<TermId, Vec<TermId>>,
        sink: &mut S,
    ) {
        let mut emitted = FxHashSet::default();
        self.emit_finite_support_selects_incremental(known_supports, &mut emitted, sink);
    }

    fn emit_finite_support_selects_incremental<S: ClauseSink>(
        &mut self,
        known_supports: &FxHashMap<TermId, Vec<TermId>>,
        emitted: &mut FxHashSet<TermId>,
        sink: &mut S,
    ) {
        if known_supports.is_empty() {
            return;
        }
        let mut to_emit: Vec<(TermId, TermId, Vec<TermId>)> = Vec::new();
        for sel in &self.arrays.selects {
            if self.arena.term_sort(sel.term) != self.arena.bool_sort {
                continue;
            }
            if matches!(self.arena.term(sel.idx_term), Term::IntConst(_) | Term::BoolConst(_)) {
                continue;
            }
            if let Some(elems) = known_supports.get(&sel.arr_term)
                && elems.len() <= 16
                && emitted.insert(sel.term)
            {
                to_emit.push((sel.term, sel.idx_term, elems.clone()));
            }
        }
        for (sel_term, idx_term, elems) in to_emit {
            let sel_lit = self.encode_bool(sel_term, sink);
            let mut clause = Vec::with_capacity(1 + elems.len());
            clause.push(sel_lit.not());
            for e in elems {
                let eq = self.encode_eq(idx_term, e, sink);
                clause.push(eq);
            }
            sink.add_clause(clause, TheoryLemmaKind::Axiom);
        }
    }

    fn note_unsupported(&mut self, reason: &str) {
        if self.unsupported_reason.is_none() {
            self.unsupported_reason = Some(reason.to_owned());
        }
    }

    fn is_numeric_sort(&self, term: TermId) -> bool {
        let s = self.arena.term_sort(term);
        s == self.arena.int_sort || s == self.arena.real_sort
    }

    fn mark_shared_numeric(&mut self, term: TermId, sink: &mut dyn ClauseSink) {
        if self.is_numeric_sort(term) && self.shared_numeric_set.insert(term) {
            self.shared_numeric_terms.push(term);
            let is_int = self.arena.term_sort(term) == self.arena.int_sort;
            let av = self.lia.ensure_var(term, is_int);
            // If `term` is a numeric constant or linear expression, bind `av` to its value in LIA!
            match self.arena.term(term).clone() {
                Term::IntConst(n) => {
                    let r = BigRat::from_bigint(n);
                    self.lia.assert_lower(av, r.clone(), false, None, 0);
                    self.lia.assert_upper(av, r, false, None, 0);
                }
                Term::RealConst(r) => {
                    self.lia.assert_lower(av, r.clone(), false, None, 0);
                    self.lia.assert_upper(av, r, false, None, 0);
                }
                Term::Add(_)
                | Term::Sub(_)
                | Term::Neg(_)
                | Term::Mul(_)
                | Term::RealDiv(_, _)
                | Term::ToReal(_)
                | Term::BvToNat(_) => {
                    if let Some((lin_terms, lin_const)) = self.extract_linear(term, sink) {
                        // Bind `av = sum lin_terms + lin_const`, i.e., `av - sum lin_terms = lin_const`.
                        let mut diff = vec![(av, BigRat::ONE)];
                        for (v, c) in lin_terms {
                            diff.push((v, c.negate()));
                        }
                        let slack = self.lia.ensure_linear_expr(diff);
                        self.lia.assert_lower(slack, lin_const.clone(), false, None, 0);
                        self.lia.assert_upper(slack, lin_const, false, None, 0);
                    }
                }
                _ => {}
            }
        }
    }

    fn mark_shared_bv(&mut self, term: TermId, sink: &mut dyn ClauseSink) {
        if matches!(
            self.arena.sort(self.arena.term_sort(term)),
            Sort::BitVec(_) | Sort::FloatingPoint { .. }
        ) && self.shared_bv_set.insert(term)
        {
            self.shared_bv_terms.push(term);
            self.blast_bv(term, sink);
        }
    }

    /// Registers a non-Boolean (or Boolean-in-term-position) term in EUF, Arrays, ADTs, and LIA.
    fn register_term(&mut self, term: TermId, sink: &mut dyn ClauseSink) -> NodeId {
        if let Some(n) = self.euf.node_of(term)
            && self.registered_terms.contains(&term)
        {
            return n;
        }
        self.registered_terms.insert(term);
        self.mark_shared_bv(term, sink);

        let sort = self.arena.term_sort(term);
        let t_clone = self.arena.term(term).clone();
        let node = match t_clone {
            Term::BoolConst(true) => self.true_node,
            Term::BoolConst(false) => self.false_node,
            Term::IntConst(_) | Term::RealConst(_) => {
                let n = self.euf.ensure_node(term, true);
                self.mark_shared_numeric(term, sink);
                n
            }
            Term::BvConst { .. } | Term::FpConst { .. } | Term::RoundingModeConst(_) => {
                self.euf.ensure_node(term, true)
            }
            Term::FpToBv { rm: RoundingMode::Rtz, signed: true, width: 64, arg } => {
                // Even out of range the result is a function of the input.
                let arg_node = self.register_term(arg, sink);
                self.euf.ensure_app(term, FuncTag::Other(23), vec![arg_node])
            }
            Term::BvToNat(_) => {
                let n = self.euf.ensure_node(term, false);
                self.mark_shared_numeric(term, sink);
                n
            }
            Term::StrConst(_) | Term::SeqEmpty(_) => self.euf.ensure_node(term, true),
            Term::SeqUnit(e, ssort) => {
                let ne = self.register_term(e, sink);
                self.euf.ensure_app(term, FuncTag::SeqUnit(ssort), vec![ne])
            }
            Term::SeqConcat(a, b) => {
                let na = self.register_term(a, sink);
                let nb = self.register_term(b, sink);
                self.euf.ensure_app(term, FuncTag::Other(11), vec![na, nb])
            }
            Term::SeqLen(s) => {
                let ns = self.register_term(s, sink);
                let n = self.euf.ensure_app(term, FuncTag::Other(12), vec![ns]);
                self.mark_shared_numeric(term, sink);
                n
            }
            Term::SeqNth(s, i) => {
                let ns = self.register_term(s, sink);
                let ni = self.register_term(i, sink);
                let n = self.euf.ensure_app(term, FuncTag::Other(13), vec![ns, ni]);
                if self.is_numeric_sort(term) {
                    self.mark_shared_numeric(term, sink);
                }
                n
            }
            Term::SeqExtract(s, off, len) => {
                let ns = self.register_term(s, sink);
                let no = self.register_term(off, sink);
                let nl = self.register_term(len, sink);
                self.euf.ensure_app(term, FuncTag::Other(14), vec![ns, no, nl])
            }
            Term::StrFromCode(c) => {
                let nc = self.register_term(c, sink);
                self.euf.ensure_app(term, FuncTag::Other(15), vec![nc])
            }
            Term::StrToCode(s) => {
                let ns = self.register_term(s, sink);
                let n = self.euf.ensure_app(term, FuncTag::Other(16), vec![ns]);
                self.mark_shared_numeric(term, sink);
                n
            }
            Term::StrPrefixOf(a, b) => {
                let na = self.register_term(a, sink);
                let nb = self.register_term(b, sink);
                self.euf.ensure_app(term, FuncTag::Other(17), vec![na, nb])
            }
            Term::StrSuffixOf(a, b) => {
                let na = self.register_term(a, sink);
                let nb = self.register_term(b, sink);
                self.euf.ensure_app(term, FuncTag::Other(18), vec![na, nb])
            }
            Term::StrContains(a, b) => {
                let na = self.register_term(a, sink);
                let nb = self.register_term(b, sink);
                self.euf.ensure_app(term, FuncTag::Other(19), vec![na, nb])
            }
            Term::StrLt(a, b) => {
                let na = self.register_term(a, sink);
                let nb = self.register_term(b, sink);
                self.euf.ensure_app(term, FuncTag::Other(20), vec![na, nb])
            }
            Term::StrLe(a, b) => {
                let na = self.register_term(a, sink);
                let nb = self.register_term(b, sink);
                self.euf.ensure_app(term, FuncTag::Other(21), vec![na, nb])
            }
            Term::StrInCharRanges { str_term, .. } => {
                let ns = self.register_term(str_term, sink);
                self.euf.ensure_app(term, FuncTag::Other(22), vec![ns])
            }
            Term::Var { .. } => {
                let n = self.euf.ensure_node(term, false);
                if self.is_numeric_sort(term) {
                    self.mark_shared_numeric(term, sink);
                }
                n
            }
            Term::Ite(c, t, f) => {
                let c_lit = self.encode_bool(c, sink);
                let _nt = self.register_term(t, sink);
                let _nf = self.register_term(f, sink);
                let n = self.euf.ensure_node(term, false);
                if self.is_numeric_sort(term) {
                    self.mark_shared_numeric(term, sink);
                }
                let eq_t = self.encode_eq(term, t, sink);
                let eq_f = self.encode_eq(term, f, sink);
                sink.add_clause(vec![c_lit.not(), eq_t], TheoryLemmaKind::Axiom);
                sink.add_clause(vec![c_lit, eq_f], TheoryLemmaKind::Axiom);
                n
            }
            Term::Select(arr, idx) => {
                let na = self.register_term(arr, sink);
                let ni = self.register_term(idx, sink);
                let n = self.euf.ensure_app(term, FuncTag::Select, vec![na, ni]);
                self.arrays.register_select(term, n, arr, na, idx, ni);
                if self.is_numeric_sort(term) {
                    self.mark_shared_numeric(term, sink);
                }
                // Eager level-0 folding for `select(const(v), idx)` and `select(store(base, si, sv), idx)`.
                match self.arena.term(arr).clone() {
                    Term::ConstArray { value, .. } => {
                        let eq = self.encode_eq(term, value, sink);
                        sink.add_clause(vec![eq], TheoryLemmaKind::ArrayConst);
                    }
                    Term::Store(base, si, sv) => {
                        if idx == si || self.arena.const_eq(idx, si, 0) == Some(true) {
                            let eq = self.encode_eq(term, sv, sink);
                            sink.add_clause(vec![eq], TheoryLemmaKind::ArrayRow1);
                        } else if self.arena.const_eq(idx, si, 0) == Some(false) {
                            let bsel = self.arena.mk_select(base, idx);
                            let eq = self.encode_eq(term, bsel, sink);
                            sink.add_clause(vec![eq], TheoryLemmaKind::ArrayRow2);
                        } else if is_ground_const_term(&self.arena, idx, 0) {
                            // Eager ROW1/ROW2 split for concrete index lookups into symbolic
                            // store chains (e.g. `contents_6[j1]` or `towers_5[1]`): lets BCP
                            // and LIA resolve array reads immediately without waiting for
                            // full-assignment `check_full`.
                            let keq = self.encode_eq(idx, si, sink);
                            let eq_sv = self.encode_eq(term, sv, sink);
                            let bsel = self.arena.mk_select(base, idx);
                            let eq_base = self.encode_eq(term, bsel, sink);
                            sink.add_clause(vec![keq.not(), eq_sv], TheoryLemmaKind::ArrayRow1);
                            sink.add_clause(vec![keq, eq_base], TheoryLemmaKind::ArrayRow2);
                        }
                    }
                    _ => {}
                }
                n
            }
            Term::Store(arr, idx, val) => {
                let na = self.register_term(arr, sink);
                let ni = self.register_term(idx, sink);
                let nv = self.register_term(val, sink);
                let n = self.euf.ensure_app(term, FuncTag::Store, vec![na, ni, nv]);
                self.arrays.register_store(term, n, arr, na, idx, ni, val, nv);
                n
            }
            Term::ConstArray { sort: arr_sort, value } => {
                let nv = self.register_term(value, sink);
                let n = self.euf.ensure_app(term, FuncTag::ConstArray(arr_sort), vec![nv]);
                self.arrays.register_const(term, n, value, nv);
                n
            }
            Term::MapArray { op, args, .. } => {
                let mut arg_nodes = Vec::with_capacity(args.len());
                for &a in &args {
                    arg_nodes.push(self.register_term(a, sink));
                }
                let n = self.euf.ensure_app(term, FuncTag::MapArray(op.clone()), arg_nodes);
                self.arrays.register_map(term, n, op, args);
                n
            }
            Term::App { func, args, .. } => {
                let mut arg_nodes = Vec::with_capacity(args.len());
                let mut arg_pairs = Vec::with_capacity(args.len());
                for &a in &args {
                    let an = self.register_term(a, sink);
                    arg_nodes.push(an);
                    arg_pairs.push((a, an));
                }
                let n = self.euf.ensure_app(term, FuncTag::App(func.clone()), arg_nodes);
                if let Some((dt_name, ctor_idx)) =
                    self.arena.ctor_lookup.get(func.as_str()).cloned()
                {
                    self.adt.register_ctor(term, n, dt_name, ctor_idx, arg_pairs);
                } else if let Some((dt_name, ctor_idx, field_idx)) =
                    self.arena.selector_lookup.get(func.as_str()).cloned()
                    && args.len() == 1
                {
                    let (arg_term, arg_node) = arg_pairs[0];
                    self.adt.register_selector(
                        term, n, arg_term, arg_node, dt_name, ctor_idx, field_idx,
                    );
                }
                if self.is_numeric_sort(term) {
                    self.mark_shared_numeric(term, sink);
                }
                n
            }
            Term::Abs(a) => {
                let _na = self.register_term(a, sink);
                let n = self.euf.ensure_node(term, false);
                self.mark_shared_numeric(term, sink);
                // x >= 0 => abs(x) = x; x < 0 => abs(x) = -x
                let zero = if sort == self.arena.real_sort {
                    self.arena.mk_real(BigRat::ZERO)
                } else {
                    self.arena.mk_int(BigInt::ZERO)
                };
                let neg_a = self.arena.intern_term(Term::Neg(a), sort);
                let ge0 = self.arena.intern_term(Term::Ge(a, zero), self.arena.bool_sort);
                let ge0_lit = self.encode_bool(ge0, sink);
                let eq_pos = self.encode_eq(term, a, sink);
                let eq_neg = self.encode_eq(term, neg_a, sink);
                sink.add_clause(vec![ge0_lit.not(), eq_pos], TheoryLemmaKind::Axiom);
                sink.add_clause(vec![ge0_lit, eq_neg], TheoryLemmaKind::Axiom);
                n
            }
            Term::IntDiv(a, b) | Term::IntMod(a, b) => {
                let na = self.register_term(a, sink);
                let nb = self.register_term(b, sink);
                let tag = if matches!(self.arena.term(term), Term::IntDiv(_, _)) {
                    FuncTag::Other(1)
                } else {
                    FuncTag::Other(2)
                };
                let n = self.euf.ensure_app(term, tag, vec![na, nb]);
                self.mark_shared_numeric(term, sink);
                self.axiomatize_int_div_mod(a, b, sink);
                n
            }
            Term::ToInt(a) => {
                let na = self.register_term(a, sink);
                let n = self.euf.ensure_app(term, FuncTag::Other(3), vec![na]);
                self.mark_shared_numeric(term, sink);
                // to_real(to_int(a)) <= a /\ a < to_real(to_int(a)) + 1
                let as_real = self.arena.intern_term(Term::ToReal(term), self.arena.real_sort);
                let one = self.arena.mk_real(BigRat::ONE);
                let plus_one =
                    self.arena.intern_term(Term::Add(vec![as_real, one]), self.arena.real_sort);
                let c1 = self.arena.intern_term(Term::Le(as_real, a), self.arena.bool_sort);
                let c2 = self.arena.intern_term(Term::Lt(a, plus_one), self.arena.bool_sort);
                let l1 = self.encode_bool(c1, sink);
                let l2 = self.encode_bool(c2, sink);
                sink.add_clause(vec![l1], TheoryLemmaKind::Axiom);
                sink.add_clause(vec![l2], TheoryLemmaKind::Axiom);
                n
            }
            Term::Add(_)
            | Term::Sub(_)
            | Term::Neg(_)
            | Term::Mul(_)
            | Term::RealDiv(_, _)
            | Term::ToReal(_) => {
                let n = self.euf.ensure_node(term, false);
                self.mark_shared_numeric(term, sink);
                n
            }
            Term::Lambda { vars, body, .. } => {
                let n = self.euf.ensure_node(term, false);
                if vars.len() == 1 {
                    let body = simplify_inner_quants_der(&mut self.arena, body, 0);
                    let (vname, vsort) = vars[0].clone();
                    // If `(lambda ((x K)) (or (and c_1 (= x e_1)) ... (and c_k (= x e_k))))`
                    // is a (possibly guarded) finite set comprehension, equate it directly to the
                    // quantifier-free store/ite chain over `((as const (Array K Bool)) false)`!
                    let mut vset = FxHashSet::default();
                    vset.insert(vname.as_str());
                    if self.arena.term_sort(body) == self.arena.bool_sort {
                        if let Some((_, elems)) =
                            extract_finite_member_domain(&self.arena, body, &vset)
                        {
                            let lam_sort = self.arena.term_sort(term);
                            let f_term = self.arena.false_term;
                            let t_term = self.arena.true_term;
                            let mut acc = self.arena.intern_term(
                                Term::ConstArray { sort: lam_sort, value: f_term },
                                lam_sort,
                            );
                            for e in elems {
                                acc = self.arena.mk_store(acc, e, t_term);
                            }
                            let eq = self.encode_eq(term, acc, sink);
                            sink.add_clause(vec![eq], TheoryLemmaKind::Axiom);
                            self.quant.register_lambda(term, n, vname, body);
                            return n;
                        }
                        if let Some(guarded) =
                            extract_guarded_finite_member_domain(&mut self.arena, body, &vname)
                        {
                            let lam_sort = self.arena.term_sort(term);
                            let f_term = self.arena.false_term;
                            let t_term = self.arena.true_term;
                            let mut acc = self.arena.intern_term(
                                Term::ConstArray { sort: lam_sort, value: f_term },
                                lam_sort,
                            );
                            for (g, e) in guarded {
                                if g == self.arena.true_term {
                                    acc = self.arena.mk_store(acc, e, t_term);
                                } else {
                                    let with_e = self.arena.mk_store(acc, e, t_term);
                                    acc = self.arena.mk_ite(g, with_e, acc);
                                }
                            }
                            let eq = self.encode_eq(term, acc, sink);
                            sink.add_clause(vec![eq], TheoryLemmaKind::Axiom);
                            self.quant.register_lambda(term, n, vname, body);
                            return n;
                        }
                    }
                    // Axiomatize single-arg lambda as `(forall ((x S)) (= (select lam x) body))`
                    // so E-matching, finite-domain expansion, and MBQI all verify it cleanly!
                    let vterm = self.arena.mk_var(vname.clone(), vsort);
                    let sel = self.arena.mk_select(term, vterm);
                    let eq = self.arena.mk_eq(sel, body);
                    let forall = self.arena.intern_term(
                        Term::Forall {
                            vars: vec![(vname.clone(), vsort)],
                            body: eq,
                            patterns: vec![vec![sel]],
                        },
                        self.arena.bool_sort,
                    );
                    let flit = self.encode_bool(forall, sink);
                    sink.add_clause(vec![flit], TheoryLemmaKind::Axiom);
                    self.quant.register_lambda(term, n, vname, body);
                } else {
                    self.note_unsupported("multi-arg lambda");
                }
                n
            }
            Term::Forall { .. } | Term::Exists { .. } => {
                let n = self.euf.ensure_node(term, false);
                let lit = self.encode_bool(term, sink);
                self.link_bool_node(lit, n);
                n
            }
            // Boolean-sorted formula used in a term position (e.g. `select(s, x)` or `f(p)`):
            _ => {
                let n = self.euf.ensure_node(term, false);
                if sort == self.arena.bool_sort {
                    let lit = self.encode_bool(term, sink);
                    self.link_bool_node(lit, n);
                }
                n
            }
        };

        // Link Boolean term nodes to SAT so `p = true` merges `p` with `true_node` in EUF.
        if sort == self.arena.bool_sort && !matches!(self.arena.term(term), Term::BoolConst(_)) {
            let lit = self.encode_bool(term, sink);
            self.link_bool_node(lit, node);
        }

        // For any Datatype-sorted term, ensure exhaustiveness & single-constructor expansion.
        if let Sort::Datatype(dt_name) = self.arena.sort(sort).clone()
            && self.adt.mark_exhaustiveness_done(term)
        {
            self.ensure_datatype_axioms(term, node, &dt_name, sink);
        }

        // Register sequence/string terms and assert their universally valid structural axioms.
        let seq_axioms = self.seq.register_term(term, &mut self.arena);
        for ax in seq_axioms {
            let lit = self.encode_bool(ax, sink);
            sink.add_clause(vec![lit], TheoryLemmaKind::Axiom);
        }

        node
    }

    fn link_bool_node(&mut self, lit: Lit, node: NodeId) {
        let v = lit.var();
        self.ensure_hook_slot(v);
        let pair = (node, lit.is_neg());
        if !self.var_hooks[v as usize].euf_bool_nodes.contains(&pair) {
            self.var_hooks[v as usize].euf_bool_nodes.push(pair);
        }
    }

    fn ensure_datatype_axioms(
        &mut self,
        term: TermId,
        _node: NodeId,
        dt_name: &str,
        sink: &mut dyn ClauseSink,
    ) {
        let Some(def) = self.arena.datatypes.get(dt_name).cloned() else {
            return;
        };
        if def.ctors.is_empty() {
            return;
        }
        // Single-constructor struct/tuple: if `term` isn't already a constructor application,
        // assert `term = C_0(sel_0(term), ..., sel_{m-1}(term))` (except for recursive self-sorts).
        if def.ctors.len() == 1 {
            let is_ctor_app = matches!(
                self.arena.term(term),
                Term::App { func, .. } if func == &def.ctors[0].name
            );
            let is_recursive = def.ctors[0].fields.iter().any(|(_, fs)| *fs == def.sort);
            if !is_ctor_app && !is_recursive {
                let expanded =
                    AdtTheory::build_ctor_from_selectors(&mut self.arena, dt_name, 0, term);
                let eq = self.encode_eq(term, expanded, sink);
                sink.add_clause(vec![eq], TheoryLemmaKind::Adt);
            }
            return;
        }

        // Multi-constructor enum/sum (e.g. `Opt_N`, enums): emit exhaustiveness + mutual exclusion
        // over tester literals `((_ is C_k) term)`.
        let mut tester_lits = Vec::with_capacity(def.ctors.len());
        for ctor in &def.ctors {
            let tester = self.arena.intern_term(
                Term::Tester { ctor: ctor.name.clone(), arg: term },
                self.arena.bool_sort,
            );
            tester_lits.push(self.encode_bool(tester, sink));
        }
        // Exhaustiveness: at least one constructor matches.
        sink.add_clause(tester_lits.clone(), TheoryLemmaKind::Adt);
        // Mutual exclusion: at most one constructor matches.
        for i in 0..tester_lits.len() {
            for j in (i + 1)..tester_lits.len() {
                sink.add_clause(
                    vec![tester_lits[i].not(), tester_lits[j].not()],
                    TheoryLemmaKind::Adt,
                );
            }
        }
    }

    fn axiomatize_int_div_mod(&mut self, a: TermId, b: TermId, sink: &mut dyn ClauseSink) {
        // Constant non-zero divisor `d`: add exact Euclidean division axioms!
        let Some(d) = eval_const_int(&self.arena, b) else {
            if self.div_mod_set.insert((a, b)) {
                self.div_mod_pairs.push((a, b));
                // Add lightweight universal identities for common divisors (1, -1).
                let zero = self.arena.mk_int(BigInt::ZERO);
                let one = self.arena.mk_int(BigInt::ONE);
                let neg1 = self.arena.mk_int(BigInt::from_i64(-1));
                let q = self.arena.intern_term(Term::IntDiv(a, b), self.arena.int_sort);
                let r = self.arena.intern_term(Term::IntMod(a, b), self.arena.int_sort);
                let neg_a = self.arena.intern_term(Term::Neg(a), self.arena.int_sort);
                let b_eq_1 = self.encode_eq(b, one, sink);
                let q_eq_a = self.encode_eq(q, a, sink);
                let r_eq_0 = self.encode_eq(r, zero, sink);
                sink.add_clause(vec![b_eq_1.not(), q_eq_a], TheoryLemmaKind::Axiom);
                sink.add_clause(vec![b_eq_1.not(), r_eq_0], TheoryLemmaKind::Axiom);
                let b_eq_m1 = self.encode_eq(b, neg1, sink);
                let q_eq_na = self.encode_eq(q, neg_a, sink);
                sink.add_clause(vec![b_eq_m1.not(), q_eq_na], TheoryLemmaKind::Axiom);
                sink.add_clause(vec![b_eq_m1.not(), r_eq_0], TheoryLemmaKind::Axiom);
                // Sign/range axioms for Euclidean division when `a >= 0`:
                // - `(a >= 0 /\ b < 0) => div(a, b) <= 0`
                // - `(a >= 0 /\ b > 0) => div(a, b) >= 0`
                // - `(a >= 0 /\ b > a) => div(a, b) == 0`
                let a_ge_0_t = self.arena.intern_term(Term::Ge(a, zero), self.arena.bool_sort);
                let b_lt_0_t = self.arena.intern_term(Term::Lt(b, zero), self.arena.bool_sort);
                let b_gt_0_t = self.arena.intern_term(Term::Gt(b, zero), self.arena.bool_sort);
                let b_gt_a_t = self.arena.intern_term(Term::Gt(b, a), self.arena.bool_sort);
                let q_le_0_t = self.arena.intern_term(Term::Le(q, zero), self.arena.bool_sort);
                let q_ge_0_t = self.arena.intern_term(Term::Ge(q, zero), self.arena.bool_sort);
                let a_ge_0 = self.encode_bool(a_ge_0_t, sink);
                let b_lt_0 = self.encode_bool(b_lt_0_t, sink);
                let b_gt_0 = self.encode_bool(b_gt_0_t, sink);
                let b_gt_a = self.encode_bool(b_gt_a_t, sink);
                let q_le_0 = self.encode_bool(q_le_0_t, sink);
                let q_ge_0 = self.encode_bool(q_ge_0_t, sink);
                let q_eq_0 = self.encode_eq(q, zero, sink);
                sink.add_clause(vec![a_ge_0.not(), b_lt_0.not(), q_le_0], TheoryLemmaKind::Axiom);
                sink.add_clause(vec![a_ge_0.not(), b_gt_0.not(), q_ge_0], TheoryLemmaKind::Axiom);
                sink.add_clause(vec![a_ge_0.not(), b_gt_a.not(), q_eq_0], TheoryLemmaKind::Axiom);
            }
            return;
        };
        if d.is_zero() {
            return; // div/mod by 0 is uninterpreted in SMT-LIB2
        }
        let d_term = self.arena.mk_int(d.clone());
        let q = self.arena.intern_term(Term::IntDiv(a, b), self.arena.int_sort);
        let r = self.arena.intern_term(Term::IntMod(a, b), self.arena.int_sort);
        let dq = self.arena.intern_term(Term::Mul(vec![d_term, q]), self.arena.int_sort);
        let rhs = self.arena.intern_term(Term::Add(vec![dq, r]), self.arena.int_sort);
        let eq = self.encode_eq(a, rhs, sink);
        let zero = self.arena.mk_int(BigInt::ZERO);
        let abs_d = self.arena.mk_int(d.abs());
        let r_ge_0 = self.arena.intern_term(Term::Ge(r, zero), self.arena.bool_sort);
        let r_lt_d = self.arena.intern_term(Term::Lt(r, abs_d), self.arena.bool_sort);
        let l1 = self.encode_bool(r_ge_0, sink);
        let l2 = self.encode_bool(r_lt_d, sink);
        sink.add_clause(vec![eq], TheoryLemmaKind::Axiom);
        sink.add_clause(vec![l1], TheoryLemmaKind::Axiom);
        sink.add_clause(vec![l2], TheoryLemmaKind::Axiom);
    }

    /// Encodes a Boolean term into a SAT [`Lit`] via Tseitin transformation.
    fn encode_bool(&mut self, term: TermId, sink: &mut dyn ClauseSink) -> Lit {
        if let Some(&lit) = self.term_to_lit.get(&term) {
            return lit;
        }
        let lit = match self.arena.term(term).clone() {
            Term::BoolConst(true) => self.true_lit,
            Term::BoolConst(false) => self.true_lit.not(),
            Term::Not(a) => self.encode_bool(a, sink).not(),
            Term::And(args) => {
                let lits: Vec<Lit> = args.into_iter().map(|a| self.encode_bool(a, sink)).collect();
                let out = Lit::pos(sink.fresh_var());
                self.ensure_hook_slot(out.var());
                let mut big = Vec::with_capacity(lits.len() + 1);
                big.push(out);
                for l in lits {
                    sink.add_clause(vec![out.not(), l], TheoryLemmaKind::Axiom);
                    big.push(l.not());
                }
                sink.add_clause(big, TheoryLemmaKind::Axiom);
                out
            }
            Term::Or(args) => {
                let lits: Vec<Lit> = args.into_iter().map(|a| self.encode_bool(a, sink)).collect();
                let out = Lit::pos(sink.fresh_var());
                self.ensure_hook_slot(out.var());
                let mut big = Vec::with_capacity(lits.len() + 1);
                big.push(out.not());
                for l in lits {
                    sink.add_clause(vec![out, l.not()], TheoryLemmaKind::Axiom);
                    big.push(l);
                }
                sink.add_clause(big, TheoryLemmaKind::Axiom);
                out
            }
            Term::Xor(a, b) => {
                let la = self.encode_bool(a, sink);
                let lb = self.encode_bool(b, sink);
                let out = Lit::pos(sink.fresh_var());
                self.ensure_hook_slot(out.var());
                sink.add_clause(vec![out.not(), la, lb], TheoryLemmaKind::Axiom);
                sink.add_clause(vec![out.not(), la.not(), lb.not()], TheoryLemmaKind::Axiom);
                sink.add_clause(vec![out, la.not(), lb], TheoryLemmaKind::Axiom);
                sink.add_clause(vec![out, la, lb.not()], TheoryLemmaKind::Axiom);
                out
            }
            Term::Implies(a, b) => {
                let la = self.encode_bool(a, sink);
                let lb = self.encode_bool(b, sink);
                let out = Lit::pos(sink.fresh_var());
                self.ensure_hook_slot(out.var());
                sink.add_clause(vec![out, la], TheoryLemmaKind::Axiom);
                sink.add_clause(vec![out, lb.not()], TheoryLemmaKind::Axiom);
                sink.add_clause(vec![out.not(), la.not(), lb], TheoryLemmaKind::Axiom);
                out
            }
            Term::Ite(c, t, f) => {
                let lc = self.encode_bool(c, sink);
                let lt = self.encode_bool(t, sink);
                let lf = self.encode_bool(f, sink);
                let out = Lit::pos(sink.fresh_var());
                self.ensure_hook_slot(out.var());
                sink.add_clause(vec![out.not(), lc.not(), lt], TheoryLemmaKind::Axiom);
                sink.add_clause(vec![out.not(), lc, lf], TheoryLemmaKind::Axiom);
                sink.add_clause(vec![out, lc.not(), lt.not()], TheoryLemmaKind::Axiom);
                sink.add_clause(vec![out, lc, lf.not()], TheoryLemmaKind::Axiom);
                out
            }
            Term::Eq(a, b) => self.encode_eq(a, b, sink),
            Term::Distinct(args) => {
                let mut neqs = Vec::new();
                for i in 0..args.len() {
                    for j in (i + 1)..args.len() {
                        neqs.push(self.encode_eq(args[i], args[j], sink).not());
                    }
                }
                if neqs.is_empty() {
                    self.true_lit
                } else if neqs.len() == 1 {
                    neqs[0]
                } else {
                    let out = Lit::pos(sink.fresh_var());
                    self.ensure_hook_slot(out.var());
                    let mut big = Vec::with_capacity(neqs.len() + 1);
                    big.push(out);
                    for l in neqs {
                        sink.add_clause(vec![out.not(), l], TheoryLemmaKind::Axiom);
                        big.push(l.not());
                    }
                    sink.add_clause(big, TheoryLemmaKind::Axiom);
                    out
                }
            }
            Term::Lt(a, b) => self.encode_arith_cmp(a, b, true, sink),
            Term::Le(a, b) => self.encode_arith_cmp(a, b, false, sink),
            Term::Gt(a, b) => self.encode_arith_cmp(b, a, true, sink),
            Term::Ge(a, b) => self.encode_arith_cmp(b, a, false, sink),
            Term::IsInt(a) => {
                let ti = self.arena.intern_term(Term::ToInt(a), self.arena.int_sort);
                let tr = self.arena.intern_term(Term::ToReal(ti), self.arena.real_sort);
                self.encode_eq(a, tr, sink)
            }
            Term::Tester { ctor, arg } => {
                let arg_node = self.register_term(arg, sink);
                // `register_term(arg)` calls `ensure_datatype_axioms`, which may have
                // already encoded this exact `Tester` term! Reuse its SAT literal if so.
                if let Some(&existing) = self.term_to_lit.get(&term) {
                    return existing;
                }
                let out = Lit::pos(sink.fresh_var());
                self.ensure_hook_slot(out.var());
                self.term_to_lit.insert(term, out);
                if let Some((dt_name, ctor_idx)) =
                    self.arena.ctor_lookup.get(ctor.as_str()).cloned()
                {
                    self.adt.register_tester(arg, arg_node, dt_name, ctor_idx, out);
                }
                return out;
            }
            Term::Forall { vars, body, patterns } => {
                let (vars, body) = simplify_quantifier_der(&mut self.arena, true, &vars, body);
                if vars.is_empty() {
                    let lit = self.encode_bool(body, sink);
                    self.term_to_lit.insert(term, lit);
                    return lit;
                }
                if let Some(expanded) =
                    try_expand_finite_quantifier(&mut self.arena, true, &vars, body)
                {
                    let lit = self.encode_bool(expanded, sink);
                    self.term_to_lit.insert(term, lit);
                    return lit;
                }
                let out = Lit::pos(sink.fresh_var());
                self.ensure_hook_slot(out.var());
                self.term_to_lit.insert(term, out);
                // Negative polarity (`!out`): Skolemize `exists vars. !body`.
                let mut sk_subst = FxHashMap::default();
                for (vname, vsort) in &vars {
                    let sk = self.quant.fresh_skolem(&mut self.arena, vname, *vsort);
                    sk_subst.insert(vname.clone(), sk);
                }
                let sk_body = substitute(&mut self.arena, body, &sk_subst);
                let sk_lit = self.encode_bool(sk_body, sink);
                sink.add_clause(vec![out, sk_lit.not()], TheoryLemmaKind::Axiom);
                // Positive polarity (`out`): register universal for E-matching & MBQI.
                self.quant.register_universal(&self.arena, out, term, vars, body, patterns);
                return out;
            }
            Term::Exists { vars, body, patterns } => {
                let (vars, body) = simplify_quantifier_der(&mut self.arena, false, &vars, body);
                if vars.is_empty() {
                    let lit = self.encode_bool(body, sink);
                    self.term_to_lit.insert(term, lit);
                    return lit;
                }
                if let Some(expanded) =
                    try_expand_finite_quantifier(&mut self.arena, false, &vars, body)
                {
                    let lit = self.encode_bool(expanded, sink);
                    self.term_to_lit.insert(term, lit);
                    return lit;
                }
                let out = Lit::pos(sink.fresh_var());
                self.ensure_hook_slot(out.var());
                self.term_to_lit.insert(term, out);
                // Positive polarity (`out`): Skolemize `exists vars. body`.
                let mut sk_subst = FxHashMap::default();
                for (vname, vsort) in &vars {
                    let sk = self.quant.fresh_skolem(&mut self.arena, vname, *vsort);
                    sk_subst.insert(vname.clone(), sk);
                }
                let sk_body = substitute(&mut self.arena, body, &sk_subst);
                let sk_lit = self.encode_bool(sk_body, sink);
                sink.add_clause(vec![out.not(), sk_lit], TheoryLemmaKind::Axiom);
                // Negative polarity (`!out`): register universal `forall vars. !body`.
                let neg_body = self.arena.mk_not(body);
                let guard = self.arena.mk_not(term);
                self.quant.register_universal(
                    &self.arena,
                    out.not(),
                    guard,
                    vars,
                    neg_body,
                    patterns,
                );
                return out;
            }
            Term::BvCmp { op, lhs, rhs } if op != BvCmpOp::Comp => {
                let lb = self.blast_bv(lhs, sink);
                let rb = self.blast_bv(rhs, sink);
                let mut adapter = BvSinkAdapter { sink, max_var: 0 };
                let lit = BvBlaster::blast_cmp(op, &lb, &rb, self.true_lit, &mut adapter);
                let max_v = adapter.max_var;
                if max_v > 0 {
                    self.ensure_hook_slot(max_v);
                }
                lit
            }
            Term::FpPred { op, arg } => {
                let Sort::FloatingPoint { eb, sb } = *self.arena.sort(self.arena.term_sort(arg))
                else {
                    return self.true_lit.not();
                };
                let ab = self.blast_bv(arg, sink);
                let mut adapter = BvSinkAdapter { sink, max_var: 0 };
                let lit =
                    crate::native::fp::blast_fp_pred(op, &ab, eb, sb, self.true_lit, &mut adapter);
                let max_v = adapter.max_var;
                if max_v > 0 {
                    self.ensure_hook_slot(max_v);
                }
                lit
            }
            Term::FpCmp { op, lhs, rhs } => {
                let Sort::FloatingPoint { eb, sb } = *self.arena.sort(self.arena.term_sort(lhs))
                else {
                    return self.true_lit.not();
                };
                let lb = self.blast_bv(lhs, sink);
                let rb = self.blast_bv(rhs, sink);
                let mut adapter = BvSinkAdapter { sink, max_var: 0 };
                let lit = crate::native::fp::blast_fp_cmp(
                    op,
                    &lb,
                    &rb,
                    eb,
                    sb,
                    self.true_lit,
                    &mut adapter,
                );
                let max_v = adapter.max_var;
                if max_v > 0 {
                    self.ensure_hook_slot(max_v);
                }
                lit
            }
            // Atomic Boolean variable or Boolean-valued application (`select(set, k)`, `p(x)`):
            _ => {
                let out = Lit::pos(sink.fresh_var());
                self.ensure_hook_slot(out.var());
                self.term_to_lit.insert(term, out);
                let node = self.register_term(term, sink);
                self.link_bool_node(out, node);
                return out;
            }
        };

        self.term_to_lit.insert(term, lit);
        lit
    }

    /// Bit-blasts a `Sort::BitVec(w)` term lazily into `w` LSB-first SAT literals.
    fn blast_bv(&mut self, term: TermId, sink: &mut dyn ClauseSink) -> Vec<Lit> {
        if let Some(bits) = self.bv.bits.get(&term) {
            return bits.clone();
        }
        let width = BvBlaster::bv_width(&self.arena, term).unwrap_or(1);
        let bits = match self.arena.term(term).clone() {
            Term::BvConst { value, width } => BvBlaster::const_bits(&value, width, self.true_lit),
            Term::BvUnary { op, arg, .. } => {
                let a = self.blast_bv(arg, sink);
                let mut adapter = BvSinkAdapter { sink, max_var: 0 };
                let out = BvBlaster::blast_unary(op, &a, self.true_lit, &mut adapter);
                let max_v = adapter.max_var;
                if max_v > 0 {
                    self.ensure_hook_slot(max_v);
                }
                out
            }
            Term::BvBinary { op, lhs, rhs, .. } => {
                let a = self.blast_bv(lhs, sink);
                let b = self.blast_bv(rhs, sink);
                let mut adapter = BvSinkAdapter { sink, max_var: 0 };
                let out = BvBlaster::blast_binary(op, &a, &b, self.true_lit, &mut adapter);
                let max_v = adapter.max_var;
                if max_v > 0 {
                    self.ensure_hook_slot(max_v);
                }
                out
            }
            Term::BvCmp { op: BvCmpOp::Comp, lhs, rhs } => {
                let a = self.blast_bv(lhs, sink);
                let b = self.blast_bv(rhs, sink);
                let mut adapter = BvSinkAdapter { sink, max_var: 0 };
                let eq = BvBlaster::blast_eq(&a, &b, self.true_lit, &mut adapter);
                let max_v = adapter.max_var;
                if max_v > 0 {
                    self.ensure_hook_slot(max_v);
                }
                vec![eq]
            }
            Term::Ite(c, t, f) => {
                let cl = self.encode_bool(c, sink);
                let tb = self.blast_bv(t, sink);
                let fb = self.blast_bv(f, sink);
                let mut adapter = BvSinkAdapter { sink, max_var: 0 };
                let out: Vec<Lit> = tb
                    .iter()
                    .zip(fb.iter())
                    .map(|(&ti, &fi)| BvBlaster::mk_ite(cl, ti, fi, self.true_lit, &mut adapter))
                    .collect();
                let max_v = adapter.max_var;
                if max_v > 0 {
                    self.ensure_hook_slot(max_v);
                }
                out
            }
            Term::IntToBv { arg, width } => {
                if let Term::IntConst(n) = self.arena.term(arg).clone() {
                    let u = crate::native::bv::mask_bv(&n, width);
                    BvBlaster::const_bits(&u, width, self.true_lit)
                } else if let Term::BvToNat(inner) = self.arena.term(arg).clone() {
                    // Exact bit-level identity: `int2bv_w(bv2nat(x))` is `x mod 2^w`, i.e., the
                    // low `w` bits of `x` zero-extended with `false_lit` when `w > width(x)`.
                    let inner_bits = self.blast_bv(inner, sink);
                    let false_lit = self.true_lit.not();
                    let out: Vec<Lit> = (0..width as usize)
                        .map(|i| inner_bits.get(i).copied().unwrap_or(false_lit))
                        .collect();
                    self.bv.bits.insert(term, out.clone());
                    return out;
                } else {
                    let mut out = Vec::with_capacity(width as usize);
                    for _ in 0..width {
                        let v = sink.fresh_var();
                        self.ensure_hook_slot(v);
                        out.push(Lit::pos(v));
                    }
                    self.bv.bits.insert(term, out.clone());
                    let (bv_terms, bv_const) = self.link_bv_bits_to_arith(&out, sink);
                    if let Some((x_terms, x_const)) = self.extract_linear(arg, sink) {
                        // `x = 2^width * q + bv_nat`, with `0 <= bv_nat < 2^width` guaranteed by
                        // the 0/1 bit encoding, so `bv_nat == x mod 2^width` uniquely for all x!
                        let q = self.lia.fresh_var(true);
                        let two_w = BigRat::from_bigint(crate::native::bv::pow2(width));
                        let mut diff_terms = x_terms;
                        diff_terms.push((q, two_w.negate()));
                        for (v, c) in bv_terms {
                            diff_terms.push((v, c.negate()));
                        }
                        let diff_const = x_const.sub_ref(&bv_const);
                        // diff_terms + diff_const <= 0  <=>  diff_terms <= -diff_const
                        let le_lit = self.encode_norm_le(
                            diff_terms.clone(),
                            diff_const.negate(),
                            false,
                            sink,
                        );
                        sink.add_clause(vec![le_lit], TheoryLemmaKind::Axiom);
                        // -(diff_terms + diff_const) <= 0  <=>  -diff_terms <= diff_const
                        let neg_terms: Vec<(ArithVar, BigRat)> =
                            diff_terms.into_iter().map(|(v, c)| (v, c.negate())).collect();
                        let ge_lit = self.encode_norm_le(neg_terms, diff_const, false, sink);
                        sink.add_clause(vec![ge_lit], TheoryLemmaKind::Axiom);
                    }
                    return out;
                }
            }
            Term::FpConst { eb, sb, bits } => {
                let c = crate::native::fp::canonicalize_fp(&bits, eb, sb);
                BvBlaster::const_bits(&c, eb + sb, self.true_lit)
            }
            Term::FpFromParts { sign, exp, sig, eb, sb } => {
                let sb_bits = self.blast_bv(sig, sink);
                let eb_bits = self.blast_bv(exp, sink);
                let s_bits = self.blast_bv(sign, sink);
                let mut raw = Vec::with_capacity((eb + sb) as usize);
                raw.extend_from_slice(&sb_bits);
                raw.extend_from_slice(&eb_bits);
                raw.extend_from_slice(&s_bits);
                let mut adapter = BvSinkAdapter { sink, max_var: 0 };
                let is_nan = crate::native::fp::blast_fp_pred(
                    crate::native::ast::FpPredOp::IsNan,
                    &raw,
                    eb,
                    sb,
                    self.true_lit,
                    &mut adapter,
                );
                let nan_bv = BvBlaster::const_bits(
                    &crate::native::fp::fp_canonical_nan(eb, sb),
                    eb + sb,
                    self.true_lit,
                );
                let out: Vec<Lit> = raw
                    .iter()
                    .zip(nan_bv.iter())
                    .map(|(&ri, &ni)| {
                        BvBlaster::mk_ite(is_nan, ni, ri, self.true_lit, &mut adapter)
                    })
                    .collect();
                let max_v = adapter.max_var;
                if max_v > 0 {
                    self.ensure_hook_slot(max_v);
                }
                out
            }
            Term::FpUnary { op, arg, .. } => {
                let Sort::FloatingPoint { eb: in_eb, sb: in_sb } =
                    *self.arena.sort(self.arena.term_sort(arg))
                else {
                    return BvBlaster::const_bits(&BigInt::ZERO, width, self.true_lit);
                };
                let a = self.blast_bv(arg, sink);
                let mut adapter = BvSinkAdapter { sink, max_var: 0 };
                let out = crate::native::fp::blast_fp_unary(
                    op,
                    &a,
                    in_eb,
                    in_sb,
                    self.true_lit,
                    &mut adapter,
                );
                let max_v = adapter.max_var;
                if max_v > 0 {
                    self.ensure_hook_slot(max_v);
                }
                out
            }
            Term::FpBinary { op, lhs, rhs, eb, sb } => {
                let a = self.blast_bv(lhs, sink);
                let b = self.blast_bv(rhs, sink);
                let mut adapter = BvSinkAdapter { sink, max_var: 0 };
                let out = crate::native::fp::blast_fp_binary(
                    op,
                    &a,
                    &b,
                    eb,
                    sb,
                    self.true_lit,
                    &mut adapter,
                );
                let max_v = adapter.max_var;
                if max_v > 0 {
                    self.ensure_hook_slot(max_v);
                }
                out
            }
            Term::FpFromBv { arg, eb, sb, signed, unsigned } => {
                let bv = self.blast_bv(arg, sink);
                let mut adapter = BvSinkAdapter { sink, max_var: 0 };
                let out = if let Some(rm) = signed {
                    crate::native::fp::blast_bv_to_fp(
                        &bv,
                        true,
                        rm,
                        eb,
                        sb,
                        self.true_lit,
                        &mut adapter,
                    )
                } else if let Some(rm) = unsigned {
                    crate::native::fp::blast_bv_to_fp(
                        &bv,
                        false,
                        rm,
                        eb,
                        sb,
                        self.true_lit,
                        &mut adapter,
                    )
                } else {
                    let is_nan = crate::native::fp::blast_fp_pred(
                        crate::native::ast::FpPredOp::IsNan,
                        &bv,
                        eb,
                        sb,
                        self.true_lit,
                        &mut adapter,
                    );
                    let nan_bv = BvBlaster::const_bits(
                        &crate::native::fp::fp_canonical_nan(eb, sb),
                        eb + sb,
                        self.true_lit,
                    );
                    bv.iter()
                        .zip(nan_bv.iter())
                        .map(|(&ri, &ni)| {
                            BvBlaster::mk_ite(is_nan, ni, ri, self.true_lit, &mut adapter)
                        })
                        .collect()
                };
                let max_v = adapter.max_var;
                if max_v > 0 {
                    self.ensure_hook_slot(max_v);
                }
                out
            }
            Term::FpFromReal { rm, arg, eb, sb } => {
                if let Some(r) = eval_const_rat_term(&self.arena, arg) {
                    let bits = crate::native::fp::round_exact_rat_to_fp(&r, false, eb, sb, rm);
                    BvBlaster::const_bits(&bits, eb + sb, self.true_lit)
                } else {
                    // Exact symbolic conversion for `(to_fp rm (to_real int_expr))` via 65-bit
                    // signed BV (covers every Spock `i64` without double rounding!).
                    let int_src = match self.arena.term(arg).clone() {
                        Term::ToReal(inner) => Some(inner),
                        _ if self.arena.term_sort(arg) == self.arena.int_sort => Some(arg),
                        _ => None,
                    };
                    if let Some(int_t) = int_src {
                        let bv65_sort = self.arena.intern_sort(Sort::BitVec(65));
                        let int_bv_t = self
                            .arena
                            .intern_term(Term::IntToBv { arg: int_t, width: 65 }, bv65_sort);
                        let bv = self.blast_bv(int_bv_t, sink);
                        let mut adapter = BvSinkAdapter { sink, max_var: 0 };
                        let out = crate::native::fp::blast_bv_to_fp(
                            &bv,
                            true,
                            rm,
                            eb,
                            sb,
                            self.true_lit,
                            &mut adapter,
                        );
                        let max_v = adapter.max_var;
                        if max_v > 0 {
                            self.ensure_hook_slot(max_v);
                        }
                        out
                    } else {
                        self.note_unsupported("symbolic real to_fp conversion");
                        let mut out = Vec::with_capacity(width as usize);
                        for _ in 0..width {
                            let v = sink.fresh_var();
                            self.ensure_hook_slot(v);
                            out.push(Lit::pos(v));
                        }
                        let mut adapter = BvSinkAdapter { sink, max_var: 0 };
                        crate::native::fp::emit_canonical_nan_constraint(
                            &out,
                            eb,
                            sb,
                            self.true_lit,
                            &mut adapter,
                        );
                        let max_v = adapter.max_var;
                        if max_v > 0 {
                            self.ensure_hook_slot(max_v);
                        }
                        out
                    }
                }
            }
            Term::FpToBv { rm: RoundingMode::Rtz, signed: true, width: 64, arg }
                if matches!(
                    self.arena.sort(self.arena.term_sort(arg)),
                    Sort::FloatingPoint { eb: 5, sb: 11 }
                        | Sort::FloatingPoint { eb: 8, sb: 24 }
                        | Sort::FloatingPoint { eb: 11, sb: 53 }
                ) =>
            {
                let Sort::FloatingPoint { eb, sb } = *self.arena.sort(self.arena.term_sort(arg))
                else {
                    unreachable!()
                };
                let bits = self.blast_bv(arg, sink);
                let mut adapter = BvSinkAdapter { sink, max_var: 0 };
                let out =
                    crate::native::fp::blast_fp_to_i64(&bits, eb, sb, self.true_lit, &mut adapter);
                if adapter.max_var > 0 {
                    self.ensure_hook_slot(adapter.max_var);
                }
                self.bv.bits.insert(term, out.clone());
                self.register_term(term, sink);
                return out;
            }
            Term::FpToBv { .. } => {
                self.note_unsupported("fp.to_bv");
                let mut out = Vec::with_capacity(width as usize);
                for _ in 0..width {
                    let v = sink.fresh_var();
                    self.ensure_hook_slot(v);
                    out.push(Lit::pos(v));
                }
                out
            }
            Term::App { .. } | Term::Select(..) | Term::SeqNth(..) => {
                let mut out = Vec::with_capacity(width as usize);
                for _ in 0..width {
                    let v = sink.fresh_var();
                    self.ensure_hook_slot(v);
                    out.push(Lit::pos(v));
                }
                if let Sort::FloatingPoint { eb, sb } = *self.arena.sort(self.arena.term_sort(term))
                {
                    let mut adapter = BvSinkAdapter { sink, max_var: 0 };
                    crate::native::fp::emit_canonical_nan_constraint(
                        &out,
                        eb,
                        sb,
                        self.true_lit,
                        &mut adapter,
                    );
                    let max_v = adapter.max_var;
                    if max_v > 0 {
                        self.ensure_hook_slot(max_v);
                    }
                }
                self.bv.bits.insert(term, out.clone());
                self.register_term(term, sink);
                return out;
            }
            _ => {
                let mut out = Vec::with_capacity(width as usize);
                for _ in 0..width {
                    let v = sink.fresh_var();
                    self.ensure_hook_slot(v);
                    out.push(Lit::pos(v));
                }
                if let Sort::FloatingPoint { eb, sb } = *self.arena.sort(self.arena.term_sort(term))
                {
                    let mut adapter = BvSinkAdapter { sink, max_var: 0 };
                    crate::native::fp::emit_canonical_nan_constraint(
                        &out,
                        eb,
                        sb,
                        self.true_lit,
                        &mut adapter,
                    );
                    let max_v = adapter.max_var;
                    if max_v > 0 {
                        self.ensure_hook_slot(max_v);
                    }
                }
                out
            }
        };
        self.bv.bits.insert(term, bits.clone());
        bits
    }

    /// Encodes `lhs = rhs`, wiring EUF, LIA/LRA (for numeric sorts), and Arrays (for extensionality).
    fn encode_eq(&mut self, a: TermId, b: TermId, sink: &mut dyn ClauseSink) -> Lit {
        if a == b {
            return self.true_lit;
        }
        debug_assert_eq!(
            self.arena.term_sort(a),
            self.arena.term_sort(b),
            "cross-sort equality between {:?} and {:?}",
            self.arena.term(a),
            self.arena.term(b)
        );
        let (a, b) = if a <= b { (a, b) } else { (b, a) };
        if let Some(&lit) = self.eq_to_lit.get(&(a, b)) {
            return lit;
        }

        let sort = self.arena.term_sort(a);
        if sort == self.arena.bool_sort {
            let la = self.encode_bool(a, sink);
            let lb = self.encode_bool(b, sink);
            let out = Lit::pos(sink.fresh_var());
            self.ensure_hook_slot(out.var());
            sink.add_clause(vec![out.not(), la.not(), lb], TheoryLemmaKind::Axiom);
            sink.add_clause(vec![out.not(), la, lb.not()], TheoryLemmaKind::Axiom);
            sink.add_clause(vec![out, la, lb], TheoryLemmaKind::Axiom);
            sink.add_clause(vec![out, la.not(), lb.not()], TheoryLemmaKind::Axiom);
            self.eq_to_lit.insert((a, b), out);
            return out;
        }
        if matches!(self.arena.sort(sort), Sort::BitVec(_) | Sort::FloatingPoint { .. }) {
            let ab = self.blast_bv(a, sink);
            let bb = self.blast_bv(b, sink);
            let mut adapter = BvSinkAdapter { sink, max_var: 0 };
            let bv_eq = BvBlaster::blast_eq(&ab, &bb, self.true_lit, &mut adapter);
            let max_v = adapter.max_var;
            if max_v > 0 {
                self.ensure_hook_slot(max_v);
            }
            if !self.shared_bv_terms.is_empty() {
                let na = self.register_term(a, sink);
                let nb = self.register_term(b, sink);
                let out_v = sink.fresh_var();
                self.ensure_hook_slot(out_v);
                self.var_hooks[out_v as usize].euf_eq = Some((na, nb));
                let out = Lit::pos(out_v);
                sink.add_clause(vec![out.not(), bv_eq], TheoryLemmaKind::Axiom);
                sink.add_clause(vec![out, bv_eq.not()], TheoryLemmaKind::Axiom);
                self.eq_to_lit.insert((a, b), out);
                return out;
            }
            self.eq_to_lit.insert((a, b), bv_eq);
            return bv_eq;
        }

        let na = self.register_term(a, sink);
        let nb = self.register_term(b, sink);
        if let Some(&lit) = self.eq_to_lit.get(&(a, b)) {
            return lit;
        }
        let out = Lit::pos(sink.fresh_var());
        self.ensure_hook_slot(out.var());
        self.var_hooks[out.var() as usize].euf_eq = Some((na, nb));
        self.eq_to_lit.insert((a, b), out);

        // Numeric equality: link `out <=> (a <= b /\ b <= a)` so LIA handles both `=` and `!=`!
        if sort == self.arena.int_sort || sort == self.arena.real_sort {
            let le = self.encode_arith_cmp(a, b, false, sink);
            let ge = self.encode_arith_cmp(b, a, false, sink);
            sink.add_clause(vec![out.not(), le], TheoryLemmaKind::Axiom);
            sink.add_clause(vec![out.not(), ge], TheoryLemmaKind::Axiom);
            sink.add_clause(vec![out, le.not(), ge.not()], TheoryLemmaKind::Axiom);
        }

        // Array equality: for tiny exhaustive finite key sorts (`|K| <= 6`, non-array value
        // sort, e.g. `Map<Jug, Int>`, `Map<RM, RMState>`, `Set<Message>`), eagerly blast
        // pointwise extensionality `a = b <=> /\_{k in K} select(a, k) = select(b, k)` so BCP +
        // LIA/EUF propagate directly without waiting for `check_full`. Otherwise register lazily.
        if let Sort::Array(key_sort, val_sort) = *self.arena.sort(sort) {
            let finite_keys: Option<Vec<TermId>> =
                if !matches!(self.arena.sort(val_sort), Sort::Array(_, _)) {
                    enum_finite_domain_terms(&mut self.arena, key_sort, 6)
                } else {
                    None
                };

            if let Some(keys) = finite_keys {
                let mut conv = Vec::with_capacity(keys.len() + 1);
                conv.push(out);
                for k in keys {
                    let sa = self.arena.mk_select(a, k);
                    let sb = self.arena.mk_select(b, k);
                    let eq_k = self.encode_eq(sa, sb, sink);
                    sink.add_clause(vec![out.not(), eq_k], TheoryLemmaKind::ArrayExt);
                    conv.push(eq_k.not());
                }
                sink.add_clause(conv, TheoryLemmaKind::ArrayExt);
            } else {
                self.arrays.register_array_eq(a, b, na, nb, out);
            }
        }

        // Eager ADT clash, injectivity, and 1-constructor struct field projection at level 0/1:
        // avoids waiting for `check_full` to propagate `s_1 = mk_T(a_0..a_k) => sel_j(s_1) = a_j`
        // across symbolic unrolling steps!
        match (self.arena.term(a).clone(), self.arena.term(b).clone()) {
            (Term::App { func: fa, args: aa, .. }, Term::App { func: fb, args: ab, .. })
                if self.arena.ctor_lookup.contains_key(fa.as_str())
                    && self.arena.ctor_lookup.contains_key(fb.as_str()) =>
            {
                if fa != fb {
                    sink.add_clause(vec![out.not()], TheoryLemmaKind::Adt);
                } else {
                    for (&xa, &xb) in aa.iter().zip(ab.iter()) {
                        let feq = self.encode_eq(xa, xb, sink);
                        sink.add_clause(vec![out.not(), feq], TheoryLemmaKind::Adt);
                    }
                }
            }
            (Term::Var { .. }, Term::App { func, args, .. })
                if args.len() <= 12 && self.arena.ctor_lookup.contains_key(func.as_str()) =>
            {
                if let Some((dt_name, ctor_idx)) =
                    self.arena.ctor_lookup.get(func.as_str()).cloned()
                    && let Some(dt) = self.arena.datatypes.get(&dt_name).cloned()
                    && dt.ctors.len() == 1
                {
                    let fields = dt.ctors[ctor_idx].fields.clone();
                    for ((sel_name, sel_sort), &arg_t) in fields.iter().zip(args.iter()) {
                        if let Sort::Array(ks, vs) = *self.arena.sort(*sel_sort)
                            && (matches!(self.arena.sort(ks), Sort::Datatype(_))
                                || matches!(self.arena.sort(vs), Sort::Array(_, _)))
                        {
                            continue;
                        }
                        let key =
                            Term::App { func: sel_name.clone(), args: vec![a], sort: *sel_sort };
                        if let Some(sel_t) = self.arena.lookup_term(&key) {
                            let feq = self.encode_eq(sel_t, arg_t, sink);
                            sink.add_clause(vec![out.not(), feq], TheoryLemmaKind::Adt);
                        }
                    }
                }
            }
            (Term::App { func, args, .. }, Term::Var { .. })
                if args.len() <= 12 && self.arena.ctor_lookup.contains_key(func.as_str()) =>
            {
                if let Some((dt_name, ctor_idx)) =
                    self.arena.ctor_lookup.get(func.as_str()).cloned()
                    && let Some(dt) = self.arena.datatypes.get(&dt_name).cloned()
                    && dt.ctors.len() == 1
                {
                    let fields = dt.ctors[ctor_idx].fields.clone();
                    for ((sel_name, sel_sort), &arg_t) in fields.iter().zip(args.iter()) {
                        if let Sort::Array(ks, vs) = *self.arena.sort(*sel_sort)
                            && (matches!(self.arena.sort(ks), Sort::Datatype(_))
                                || matches!(self.arena.sort(vs), Sort::Array(_, _)))
                        {
                            continue;
                        }
                        let key =
                            Term::App { func: sel_name.clone(), args: vec![b], sort: *sel_sort };
                        if let Some(sel_t) = self.arena.lookup_term(&key) {
                            let feq = self.encode_eq(sel_t, arg_t, sink);
                            sink.add_clause(vec![out.not(), feq], TheoryLemmaKind::Adt);
                        }
                    }
                }
            }
            _ => {}
        }

        out
    }

    /// Encodes `a <= b` (`strict == false`) or `a < b` (`strict == true`) as a canonical LRA/LIA atom.
    fn encode_arith_cmp(
        &mut self,
        a: TermId,
        b: TermId,
        strict: bool,
        sink: &mut dyn ClauseSink,
    ) -> Lit {
        let Some((ta, ca)) = self.extract_linear(a, sink) else {
            self.note_unsupported("nonlinear arithmetic");
            let v = sink.fresh_var();
            self.ensure_hook_slot(v);
            return Lit::pos(v);
        };
        let Some((tb, cb)) = self.extract_linear(b, sink) else {
            self.note_unsupported("nonlinear arithmetic");
            let v = sink.fresh_var();
            self.ensure_hook_slot(v);
            return Lit::pos(v);
        };

        // Build `(a - b) <= 0` (or `< 0`): `sum terms + c_diff <= 0` => `sum terms <= -c_diff`.
        let mut combined: Vec<(ArithVar, BigRat)> = ta;
        for (v, c) in tb {
            combined.push((v, c.negate()));
        }
        let c_diff = ca.sub_ref(&cb);
        let rhs = c_diff.negate();

        // Normalize linear terms.
        combined.sort_by_key(|&(v, _)| v);
        let mut norm: Vec<(ArithVar, BigRat)> = Vec::new();
        for (v, c) in combined {
            if c.is_zero() {
                continue;
            }
            if let Some(last) = norm.last_mut()
                && last.0 == v
            {
                last.1 = last.1.add_ref(&c);
                if last.1.is_zero() {
                    norm.pop();
                }
            } else {
                norm.push((v, c));
            }
        }

        self.encode_norm_le(norm, rhs, strict, sink)
    }

    fn encode_norm_le(
        &mut self,
        mut norm: Vec<(ArithVar, BigRat)>,
        rhs: BigRat,
        strict: bool,
        sink: &mut dyn ClauseSink,
    ) -> Lit {
        // Normalize: sort by var, merge duplicates, drop zeros.
        norm.sort_by_key(|&(v, _)| v);
        let mut clean: Vec<(ArithVar, BigRat)> = Vec::with_capacity(norm.len());
        for (v, c) in norm {
            if c.is_zero() {
                continue;
            }
            if let Some(last) = clean.last_mut()
                && last.0 == v
            {
                last.1 = last.1.add_ref(&c);
                if last.1.is_zero() {
                    clean.pop();
                }
            } else {
                clean.push((v, c));
            }
        }
        let mut norm = clean;

        // Constant comparison `0 <= rhs` or `0 < rhs`.
        if norm.is_empty() {
            let holds = if strict { rhs.is_pos() } else { !rhs.is_neg() };
            return if holds { self.true_lit } else { self.true_lit.not() };
        }

        // Canonicalize sign of leading coefficient so `x <= c` and `x >= c` share one `ArithVar`.
        let mut is_upper = true;
        let mut bound = rhs;
        let lead_coeff = norm[0].1.clone();
        if lead_coeff.is_neg() {
            for (_, c) in &mut norm {
                *c = c.negate();
            }
            bound = bound.negate();
            is_upper = false;
        }
        // If single variable `c * x op bound`, divide by `c > 0` to bound `x` directly!
        let var = if norm.len() == 1 {
            let c = &norm[0].1;
            if !c.is_one() {
                bound = bound.div_ref(c);
            }
            norm[0].0
        } else {
            // For pure integer linear forms `c_1 x_1 + ... + c_k x_k <= b`, divide through by
            // `g = gcd(|c_1|, ..., |c_k|)` so `2x - 2y <= 9` tightens directly to `x - y <= 4`
            // and `2x - 2y = 9` becomes an immediate level-0 contradiction `lit /\ !lit`!
            if norm.iter().all(|(v, c)| self.lia.is_int_var(*v) && c.is_integer()) {
                let mut g = BigInt::ZERO;
                for (_, c) in &norm {
                    g = g.gcd(c.num());
                    if g.is_one() {
                        break;
                    }
                }
                if !g.is_zero() && !g.is_one() {
                    let gr = BigRat::from_bigint(g);
                    for (_, c) in &mut norm {
                        *c = c.div_ref(&gr);
                    }
                    bound = bound.div_ref(&gr);
                }
            }
            self.lia.ensure_linear_expr(norm)
        };

        self.get_or_create_arith_atom(var, bound, is_upper, strict, sink)
    }

    fn get_or_create_arith_atom(
        &mut self,
        var: ArithVar,
        bound: BigRat,
        is_upper: bool,
        strict: bool,
        sink: &mut dyn ClauseSink,
    ) -> Lit {
        // Canonicalize every integer inequality to a non-strict upper bound `var <= k` (or its
        // negation `!(var <= k)` for `>=` / `>`) so `<`, `<=`, `>`, `>=` share a single SAT
        // variable AND chain cleanly via 1D order-encoding binary clauses!
        if self.lia.is_int_var(var) {
            let (k, negated) = match (is_upper, strict) {
                // `var <= b` <=> `var <= floor(b)`
                (true, false) => (bound.floor(), false),
                // `var < b` <=> `var <= ceil(b) - 1`
                (true, true) => (bound.ceil().sub_ref(&BigInt::ONE), false),
                // `var >= b` <=> `!(var <= ceil(b) - 1)`
                (false, false) => (bound.ceil().sub_ref(&BigInt::ONE), true),
                // `var > b` <=> `!(var <= floor(b))`
                (false, true) => (bound.floor(), true),
            };
            let key = ArithAtomKey {
                var,
                bound: BigRat::from_bigint(k.clone()),
                is_upper: true,
                strict: false,
            };
            let base_lit = if let Some(&lit) = self.arith_atoms.get(&key) {
                lit
            } else {
                let v = sink.fresh_var();
                self.ensure_hook_slot(v);
                self.var_hooks[v as usize].arith_bound = Some(key.clone());
                let lit = Lit::pos(v);
                self.arith_atoms.insert(key, lit);

                // Link into sorted 1D order-encoding chain: `var <= prev => var <= k => var <= next`.
                let chain = self.int_var_bounds.entry(var).or_default();
                let pos = chain.partition_point(|(ek, _)| ek < &k);
                if pos > 0 {
                    let prev_lit = chain[pos - 1].1;
                    sink.add_clause(vec![prev_lit.not(), lit], TheoryLemmaKind::LraFarkas);
                }
                if pos < chain.len() {
                    let next_lit = chain[pos].1;
                    sink.add_clause(vec![lit.not(), next_lit], TheoryLemmaKind::LraFarkas);
                }
                chain.insert(pos, (k, lit));
                lit
            };
            return if negated { base_lit.not() } else { base_lit };
        }

        let key = ArithAtomKey { var, bound, is_upper, strict };
        if let Some(&lit) = self.arith_atoms.get(&key) {
            return lit;
        }
        let v = sink.fresh_var();
        self.ensure_hook_slot(v);
        self.var_hooks[v as usize].arith_bound = Some(key.clone());
        let lit = Lit::pos(v);
        self.arith_atoms.insert(key, lit);
        lit
    }

    /// Expresses the unsigned integer value `sum_{i=0}^{w-1} 2^i * bit_i` of `bits` as an exact
    /// LIA linear form, coupling each non-constant SAT bit to a 0/1 integer variable.
    fn link_bv_bits_to_arith(
        &mut self,
        bits: &[Lit],
        sink: &mut dyn ClauseSink,
    ) -> (Vec<(ArithVar, BigRat)>, BigRat) {
        let mut terms = Vec::new();
        let mut const_acc = BigInt::ZERO;
        let mut weight = BigInt::ONE;
        for &b in bits {
            if b == self.true_lit {
                const_acc = const_acc.add_ref(&weight);
            } else if b != self.true_lit.not() {
                let bv_var = if let Some(&v) = self.bv_bit_arith.get(&b) {
                    v
                } else {
                    let v = self.lia.fresh_var(true);
                    self.bv_bit_arith.insert(b, v);
                    // 0 <= v <= 1
                    let ge0 = self.get_or_create_arith_atom(v, BigRat::ZERO, false, false, sink);
                    let le1 = self.get_or_create_arith_atom(v, BigRat::ONE, true, false, sink);
                    sink.add_clause(vec![ge0], TheoryLemmaKind::Axiom);
                    sink.add_clause(vec![le1], TheoryLemmaKind::Axiom);
                    // b <=> (v >= 1)  (equivalently, !b <=> (v <= 0))
                    let le0 = self.get_or_create_arith_atom(v, BigRat::ZERO, true, false, sink);
                    sink.add_clause(vec![b.not(), le0.not()], TheoryLemmaKind::Axiom);
                    sink.add_clause(vec![b, le0], TheoryLemmaKind::Axiom);
                    v
                };
                terms.push((bv_var, BigRat::from_bigint(weight.clone())));
            }
            weight = weight.add_ref(&weight);
        }
        (terms, BigRat::from_bigint(const_acc))
    }

    /// Extracts an exact linear combination `(terms, constant)` for a numeric `term`.
    fn extract_linear(
        &mut self,
        term: TermId,
        sink: &mut dyn ClauseSink,
    ) -> Option<(Vec<(ArithVar, BigRat)>, BigRat)> {
        match self.arena.term(term).clone() {
            Term::IntConst(n) => Some((Vec::new(), BigRat::from_bigint(n))),
            Term::RealConst(r) => Some((Vec::new(), r)),
            Term::BvToNat(arg) => {
                let bits = self.blast_bv(arg, sink);
                Some(self.link_bv_bits_to_arith(&bits, sink))
            }
            Term::Neg(a) => {
                let (mut t, c) = self.extract_linear(a, sink)?;
                for (_, coeff) in &mut t {
                    *coeff = coeff.negate();
                }
                Some((t, c.negate()))
            }
            Term::Add(args) => {
                let mut acc_t = Vec::new();
                let mut acc_c = BigRat::ZERO;
                for a in args {
                    let (t, c) = self.extract_linear(a, sink)?;
                    acc_t.extend(t);
                    acc_c = acc_c.add_ref(&c);
                }
                Some((acc_t, acc_c))
            }
            Term::Sub(args) => {
                let (mut acc_t, mut acc_c) = self.extract_linear(args[0], sink)?;
                for &a in &args[1..] {
                    let (t, c) = self.extract_linear(a, sink)?;
                    for (v, coeff) in t {
                        acc_t.push((v, coeff.negate()));
                    }
                    acc_c = acc_c.sub_ref(&c);
                }
                Some((acc_t, acc_c))
            }
            Term::Mul(args) => {
                let mut const_prod = BigRat::ONE;
                let mut non_const: Option<(Vec<(ArithVar, BigRat)>, BigRat)> = None;
                for a in args {
                    let (t, c) = self.extract_linear(a, sink)?;
                    if t.is_empty() {
                        const_prod = const_prod.mul_ref(&c);
                    } else if non_const.is_none() {
                        non_const = Some((t, c));
                    } else {
                        // Nonlinear product of two non-constant expressions: track for
                        // model-driven exact linearization refinement and add cheap 0/1
                        // annihilation/identity axioms so trivial witnesses solve in round 1.
                        let is_new = self.nonlin_mul_set.insert(term);
                        if is_new {
                            self.nonlin_muls.push(term);
                        }
                        let _ = self.register_term(term, sink);
                        let is_int = self.arena.term_sort(term) == self.arena.int_sort;
                        let av = self.lia.ensure_var(term, is_int);
                        if is_new && let Term::Mul(margs) = self.arena.term(term).clone() {
                            let sort = self.arena.term_sort(term);
                            let zero = if is_int {
                                self.arena.mk_int(BigInt::ZERO)
                            } else {
                                self.arena.mk_real(BigRat::ZERO)
                            };
                            let eq_zero = self.encode_eq(term, zero, sink);
                            for &ma in &margs {
                                let ma_eq_0 = self.encode_eq(ma, zero, sink);
                                sink.add_clause(
                                    vec![ma_eq_0.not(), eq_zero],
                                    TheoryLemmaKind::Axiom,
                                );
                            }
                            if margs.len() == 2 {
                                let one = if is_int {
                                    self.arena.mk_int(BigInt::ONE)
                                } else {
                                    self.arena.mk_real(BigRat::ONE)
                                };
                                let a_eq_1 = self.encode_eq(margs[0], one, sink);
                                let m_eq_b = self.encode_eq(term, margs[1], sink);
                                sink.add_clause(vec![a_eq_1.not(), m_eq_b], TheoryLemmaKind::Axiom);
                                let b_eq_1 = self.encode_eq(margs[1], one, sink);
                                let m_eq_a = self.encode_eq(term, margs[0], sink);
                                sink.add_clause(vec![b_eq_1.not(), m_eq_a], TheoryLemmaKind::Axiom);
                            }
                            let _ = sort;
                        }
                        return Some((vec![(av, BigRat::ONE)], BigRat::ZERO));
                    }
                }
                if const_prod.is_zero() {
                    return Some((Vec::new(), BigRat::ZERO));
                }
                match non_const {
                    None => Some((Vec::new(), const_prod)),
                    Some((mut t, c)) => {
                        for (_, coeff) in &mut t {
                            *coeff = coeff.mul_ref(&const_prod);
                        }
                        Some((t, c.mul_ref(&const_prod)))
                    }
                }
            }
            Term::RealDiv(a, b) => {
                let (tb, cb) = self.extract_linear(b, sink)?;
                if tb.is_empty() && !cb.is_zero() {
                    let (mut ta, ca) = self.extract_linear(a, sink)?;
                    let inv = cb.recip();
                    for (_, coeff) in &mut ta {
                        *coeff = coeff.mul_ref(&inv);
                    }
                    Some((ta, ca.mul_ref(&inv)))
                } else {
                    self.note_unsupported("nonlinear/zero division");
                    let _ = self.register_term(term, sink);
                    let av = self.lia.ensure_var(term, false);
                    Some((vec![(av, BigRat::ONE)], BigRat::ZERO))
                }
            }
            Term::ToReal(a) => self.extract_linear(a, sink),
            // Leaf or alien term (`Var`, `App`, `Select`, `Ite`, `Abs`, `IntDiv`, `IntMod`, `ToInt`)
            _ => {
                let _ = self.register_term(term, sink);
                let is_int = self.arena.term_sort(term) == self.arena.int_sort;
                let av = self.lia.ensure_var(term, is_int);
                Some((vec![(av, BigRat::ONE)], BigRat::ZERO))
            }
        }
    }

    /// Converts ADT lemmas into SAT clauses dynamically.
    fn materialize_adt_lemmas(
        &mut self,
        adt_lemmas: Vec<AdtLemma>,
        sink: &mut DynamicSink<'_, '_>,
    ) -> Option<Vec<Lit>> {
        for lemma in adt_lemmas {
            match lemma {
                AdtLemma::Conflict(c) => return Some(c),
                AdtLemma::ImplyEq { mut premises, lhs, rhs } => {
                    let eq = self.encode_eq(lhs, rhs, sink);
                    premises.push(eq);
                    sink.add_clause(premises, TheoryLemmaKind::Adt);
                }
                AdtLemma::ExpandTester { tester_lit, arg, dt_name, ctor_idx } => {
                    let ctor_term = AdtTheory::build_ctor_from_selectors(
                        &mut self.arena,
                        &dt_name,
                        ctor_idx,
                        arg,
                    );
                    let eq = self.encode_eq(arg, ctor_term, sink);
                    sink.add_clause(vec![tester_lit.not(), eq], TheoryLemmaKind::Adt);
                }
                AdtLemma::CtorCongruence { lhs, rhs, arg_pairs } => {
                    let eq_top = self.encode_eq(lhs, rhs, sink);
                    let mut clause = Vec::with_capacity(arg_pairs.len() + 1);
                    clause.push(eq_top);
                    for (a, b) in arg_pairs {
                        clause.push(self.encode_eq(a, b, sink).not());
                    }
                    sink.add_clause(clause, TheoryLemmaKind::Adt);
                }
            }
        }
        None
    }

    /// Converts Array lemmas into SAT clauses dynamically.
    fn materialize_array_lemmas(
        &mut self,
        arr_lemmas: Vec<ArrayLemma>,
        sink: &mut DynamicSink<'_, '_>,
    ) {
        for lemma in arr_lemmas {
            match lemma {
                ArrayLemma::ImplyEq { mut premises, lhs, rhs, kind } => {
                    let eq = self.encode_eq(lhs, rhs, sink);
                    premises.push(eq);
                    sink.add_clause(premises, kind);
                }
                ArrayLemma::Row2 { mut premises, idx_a, idx_b, val_a, val_b } => {
                    let eq_idx = self.encode_eq(idx_a, idx_b, sink);
                    let eq_val = self.encode_eq(val_a, val_b, sink);
                    premises.push(eq_idx);
                    premises.push(eq_val);
                    sink.add_clause(premises, TheoryLemmaKind::ArrayRow2);
                }
                ArrayLemma::Ext { eq_lit, sel_a, sel_b } => {
                    let eq_sel = self.encode_eq(sel_a, sel_b, sink);
                    sink.add_clause(vec![eq_lit, eq_sel.not()], TheoryLemmaKind::ArrayExt);
                }
                ArrayLemma::MapEval { mut premises, sel_map, rhs } => {
                    let eq = self.encode_eq(sel_map, rhs, sink);
                    premises.push(eq);
                    sink.add_clause(premises, TheoryLemmaKind::ArrayMap);
                }
            }
        }
    }

    /// Model-Based Theory Combination (MBTC) between EUF and Bit-Vectors on shared `BitVec` terms
    /// appearing inside EUF applications, Arrays, ADTs, or Sequences.
    fn check_bv_combination(&mut self, sink: &mut DynamicSink<'_, '_>) -> bool {
        if self.shared_bv_terms.len() < 2 {
            return false;
        }
        let mut added = false;
        let mut by_euf: FxHashMap<(SortId, NodeId), (TermId, NodeId, BigInt)> =
            FxHashMap::default();
        let mut by_val: FxHashMap<(SortId, BigInt), Vec<(TermId, NodeId)>> = FxHashMap::default();

        let shared = self.shared_bv_terms.clone();
        for t in shared {
            let (Some(n), Some(lits)) = (self.euf.node_of(t), self.bv.bits.get(&t)) else {
                continue;
            };
            let bits: Vec<bool> =
                lits.iter().map(|&l| sink.ctx.value(l).unwrap_or(false)).collect();
            let val = BigInt::from_bits_lsb(&bits);
            let sort = self.arena.term_sort(t);
            let root = self.euf.find(n);
            if let Some((t0, n0, v0)) = by_euf.get(&(sort, root)) {
                if *v0 != val {
                    let mut clause = self.euf.explain_as_conflict_lits(*n0, n);
                    let eq = self.encode_eq(*t0, t, sink);
                    clause.push(eq);
                    sink.add_clause(clause, TheoryLemmaKind::TheoryCombination);
                    added = true;
                }
            } else {
                by_euf.insert((sort, root), (t, n, val.clone()));
            }
            by_val.entry((sort, val)).or_default().push((t, n));
        }

        for bucket in by_val.values() {
            if bucket.len() < 2 {
                continue;
            }
            let (t0, n0) = bucket[0];
            for &(t, n) in &bucket[1..] {
                if !self.euf.are_equal(n0, n) {
                    let eq = self.encode_eq(t0, t, sink);
                    if sink.ctx.value(eq).is_none() {
                        sink.add_clause(vec![eq, eq.not()], TheoryLemmaKind::TheoryCombination);
                        added = true;
                    }
                }
            }
        }
        added
    }

    /// A model can collapse two keys that congruence closure kept separate.
    /// Ask the theories to decide equality for those keys. Either the reads
    /// agree, or a distinguishing field or array index must exist.
    fn refine_extensional_keys(&mut self, model: &Model, sat: &mut CdclT) -> bool {
        #[derive(Hash, PartialEq, Eq)]
        enum Table<'a> {
            Reads(NodeId),
            Applications(&'a str),
        }

        fn contains_array(value: &ModelVal) -> bool {
            match value {
                ModelVal::Array { .. } | ModelVal::Lambda { .. } => true,
                ModelVal::Datatype { args, .. } | ModelVal::Seq(_, args) => {
                    args.iter().any(contains_array)
                }
                _ => false,
            }
        }

        // Compare concrete scalar fields first. Different representations of
        // the same array (including pointwise lambdas) can look unequal here.
        fn may_coincide(x: &ModelVal, y: &ModelVal) -> bool {
            match (x, y) {
                (ModelVal::Array { .. } | ModelVal::Lambda { .. }, _) => true,
                (
                    ModelVal::Datatype { ctor: c1, args: a },
                    ModelVal::Datatype { ctor: c2, args: b },
                ) => c1 == c2 && a.iter().zip(b).all(|(u, v)| may_coincide(u, v)),
                (ModelVal::Seq(_, a), ModelVal::Seq(_, b)) => {
                    a.len() == b.len() && a.iter().zip(b).all(|(u, v)| may_coincide(u, v))
                }
                _ => x == y,
            }
        }

        let mut tables: FxHashMap<Table<'_>, Vec<(TermId, &[TermId])>> = FxHashMap::default();
        let mut pending = FxHashSet::default();
        for &term in &self.registered_terms {
            let (table, args) = match self.arena.term(term) {
                Term::Select(base, key) => {
                    let Some(node) = self.euf.node_of(*base) else { continue };
                    (Table::Reads(self.euf.find(node)), std::slice::from_ref(key))
                }
                Term::App { func, args, .. }
                    if !self.arena.ctor_lookup.contains_key(func)
                        && !self.arena.selector_lookup.contains_key(func) =>
                {
                    (Table::Applications(func), args.as_slice())
                }
                _ => continue,
            };
            let values = &model.term_vals;
            if !args.iter().any(|key| values.get(key).is_some_and(contains_array)) {
                continue;
            }
            let entries = tables.entry(table).or_default();
            for &(prev, keys) in entries.iter() {
                if values.get(&prev) == values.get(&term)
                    || args.len() != keys.len()
                    || !args.iter().zip(keys).all(|(a, b)| {
                        a == b
                            || self.arena.term_sort(*a) == self.arena.term_sort(*b)
                                && values
                                    .get(a)
                                    .zip(values.get(b))
                                    .is_some_and(|(x, y)| may_coincide(x, y))
                    })
                {
                    continue;
                }
                for (&a, &b) in args.iter().zip(keys) {
                    let pair = (a.min(b), a.max(b));
                    if a != b
                        && !self.eq_to_lit.contains_key(&pair)
                        && let (Some(na), Some(nb)) = (self.euf.node_of(a), self.euf.node_of(b))
                        && !self.euf.are_equal(na, nb)
                    {
                        pending.insert(pair);
                    }
                }
            }
            entries.push((term, args));
        }
        if pending.is_empty() {
            return false;
        }
        // The candidate only guides which interface atoms to introduce.
        // As in numeric MBTC, neither polarity is assumed, so the split
        // remains valid even after backtracking or popping an SMT scope.
        let mut pending: Vec<_> = pending.into_iter().collect();
        pending.sort_unstable();
        sat.reset_to_root(self);
        let mut sink = InitSink(sat);
        for (a, b) in pending {
            let eq = self.encode_eq(a, b, &mut sink);
            sink.add_clause(vec![eq, eq.not()], TheoryLemmaKind::TheoryCombination);
        }
        true
    }

    /// Model-Based Theory Combination (MBTC) between EUF and LIA/LRA on shared numeric terms
    /// in O(N) time via hash-bucketing by EUF root and by LIA model value.
    fn check_theory_combination(&mut self, sink: &mut DynamicSink<'_, '_>) -> bool {
        if self.shared_numeric_terms.len() < 2 {
            return false;
        }
        let lia_vals = self.lia.compute_concrete_model();
        let mut added = false;

        // 1. EUF -> LIA (O(N)): within each EUF class, all shared numeric terms must agree in LIA.
        let mut by_euf: FxHashMap<
            (crate::native::ast::SortId, NodeId),
            (TermId, NodeId, ArithVar),
        > = FxHashMap::default();
        // 2. LIA -> EUF (O(N)): within each `(sort, lia_val)` bucket, terms in different EUF
        //    classes need an interface equality atom `t1 = t2` so CDCL can merge or separate them.
        let mut by_lia: FxHashMap<(crate::native::ast::SortId, BigRat), Vec<(TermId, NodeId)>> =
            FxHashMap::default();

        let shared = self.shared_numeric_terms.clone();
        for t in shared {
            let (Some(n), Some(v)) = (self.euf.node_of(t), self.lia.var_of(t)) else {
                continue;
            };
            let sort = self.arena.term_sort(t);
            let root = self.euf.find(n);
            if let Some(&(t0, n0, v0)) = by_euf.get(&(sort, root)) {
                if lia_vals[v0 as usize] != lia_vals[v as usize] {
                    let mut clause = self.euf.explain_as_conflict_lits(n0, n);
                    let eq = self.encode_eq(t0, t, sink);
                    clause.push(eq);
                    sink.add_clause(clause, TheoryLemmaKind::TheoryCombination);
                    added = true;
                }
            } else {
                by_euf.insert((sort, root), (t, n, v));
            }
            by_lia.entry((sort, lia_vals[v as usize].clone())).or_default().push((t, n));
        }

        for bucket in by_lia.into_values() {
            if bucket.len() < 2 {
                continue;
            }
            // Pick one representative per distinct EUF class inside this LIA value bucket.
            let mut reps: Vec<(TermId, NodeId)> = Vec::new();
            let mut seen_roots: FxHashSet<NodeId> = FxHashSet::default();
            for (t, n) in bucket {
                let r = self.euf.find(n);
                if seen_roots.insert(r) {
                    reps.push((t, n));
                }
            }
            if reps.len() < 2 {
                continue;
            }
            // Star-chain interface equalities from `reps[0]` to every other EUF class with the
            // same LIA value (O(k) instead of O(k^2), equivalent by transitivity of `=`!).
            let (t0, _) = reps[0];
            for &(tj, _) in &reps[1..] {
                let _eq = self.encode_eq(t0, tj, sink);
                added = true;
            }
        }
        added
    }
}

impl TheorySolver for CombinedTheory {
    fn on_assign(&mut self, lit: Lit, level: u32) {
        let v = lit.var() as usize;
        if v >= self.var_hooks.len() {
            return;
        }
        let hooks = &self.var_hooks[v];
        let is_pos = !lit.is_neg();

        if !hooks.euf_bool_nodes.is_empty() {
            self.euf_dirty = true;
            for &(bnode, is_neg) in &hooks.euf_bool_nodes {
                let eff_true = is_pos ^ is_neg;
                let target = if eff_true { self.true_node } else { self.false_node };
                self.euf.assert_eq(bnode, target, lit, level);
            }
        }
        if let Some((a, b)) = hooks.euf_eq {
            self.euf_dirty = true;
            if is_pos {
                self.euf.assert_eq(a, b, lit, level);
            } else {
                // `lit` is `neg(eq_var)`, so `lit.not()` is `pos(eq_var)` (currently False!).
                self.euf.assert_neq(a, b, lit.not(), level);
            }
        }
        if let Some(ab) = &hooks.arith_bound {
            self.lia_dirty = true;
            if is_pos {
                if ab.is_upper {
                    self.lia.assert_upper(ab.var, ab.bound.clone(), ab.strict, Some(lit), level);
                } else {
                    self.lia.assert_lower(ab.var, ab.bound.clone(), ab.strict, Some(lit), level);
                }
            } else if ab.is_upper {
                // Negation of `x <= c` is `x > c`; negation of `x < c` is `x >= c`.
                self.lia.assert_lower(ab.var, ab.bound.clone(), !ab.strict, Some(lit), level);
            } else {
                // Negation of `x >= c` is `x < c`; negation of `x > c` is `x <= c`.
                self.lia.assert_upper(ab.var, ab.bound.clone(), !ab.strict, Some(lit), level);
            }
        }
    }

    fn on_backtrack(&mut self, target_level: u32) {
        self.euf.backtrack(target_level);
        self.lia.backtrack(target_level);
        self.euf_dirty = false;
        self.lia_dirty = false;
    }

    fn check_partial(&mut self, _ctx: &mut SatContext<'_>) -> TheoryAction {
        if self.euf_dirty {
            self.euf_dirty = false;
            if let Some(confl) = self.euf.check_conflict() {
                return TheoryAction::Conflict(confl, TheoryLemmaKind::Euf);
            }
        }
        if self.lia_dirty {
            self.lia_dirty = false;
            match self.lia.check_with_budget(false, Some(&self.budget)) {
                Ok(ArithCheck::Conflict { clause, is_gcd }) => {
                    let kind =
                        if is_gcd { TheoryLemmaKind::LiaGcd } else { TheoryLemmaKind::LraFarkas };
                    return TheoryAction::Conflict(clause, kind);
                }
                Ok(_) => {}
                Err(e) => return TheoryAction::Unknown(e),
            }
        }
        TheoryAction::Consistent
    }

    fn check_full(&mut self, ctx: &mut SatContext<'_>) -> TheoryAction {
        self.euf.set_level(ctx.decision_level());
        // 1. EUF consistency.
        if let Some(confl) = self.euf.check_conflict() {
            return TheoryAction::Conflict(confl, TheoryLemmaKind::Euf);
        }

        // 2. Full LRA + LIA check (GCD + branch-and-bound).
        match self.lia.check_with_budget(true, Some(&self.budget)) {
            Ok(ArithCheck::Conflict { clause, is_gcd }) => {
                let kind =
                    if is_gcd { TheoryLemmaKind::LiaGcd } else { TheoryLemmaKind::LraFarkas };
                return TheoryAction::Conflict(clause, kind);
            }
            Ok(ArithCheck::GomoryCut { mut premises, terms, rhs }) => {
                // Convert `sum_i c_i * x_i >= rhs` into canonical `<=` form: `sum_i (-c_i) * x_i <= -rhs`.
                let mut sink = DynamicSink { ctx, lemmas: Vec::new() };
                let neg_terms: Vec<(ArithVar, BigRat)> =
                    terms.into_iter().map(|(v, c)| (v, c.negate())).collect();
                let cut_lit = self.encode_norm_le(neg_terms, rhs.negate(), false, &mut sink);
                premises.push(cut_lit);
                sink.add_clause(premises, TheoryLemmaKind::LiaGcd);
                return TheoryAction::AddLemmas(sink.lemmas);
            }
            Ok(ArithCheck::NeedIntBranch { var, floor, ceil }) => {
                let mut sink = DynamicSink { ctx, lemmas: Vec::new() };
                let le_lit = self.get_or_create_arith_atom(
                    var,
                    BigRat::from_bigint(floor),
                    true,
                    false,
                    &mut sink,
                );
                let ge_lit = self.get_or_create_arith_atom(
                    var,
                    BigRat::from_bigint(ceil),
                    false,
                    false,
                    &mut sink,
                );
                sink.add_clause(vec![le_lit, ge_lit], TheoryLemmaKind::LiaSplit);
                return TheoryAction::AddLemmas(sink.lemmas);
            }
            Ok(ArithCheck::Consistent) => {}
            Err(e) => return TheoryAction::Unknown(e),
        }

        // Collect lemmas across all theories without prematurely returning `Consistent` if a
        // theory only emitted already-satisfied clauses!
        let mut all_lemmas: Vec<(Vec<Lit>, TheoryLemmaKind)> = Vec::new();
        let vars_before = ctx.num_vars();

        // 3. Algebraic Datatypes (clash, injectivity, projection, testers, acyclicity).
        let adt_lemmas = self.adt.check(&self.arena, &self.euf, |l| ctx.value(l));
        if !adt_lemmas.is_empty() {
            let mut sink = DynamicSink { ctx, lemmas: Vec::new() };
            if let Some(confl) = self.materialize_adt_lemmas(adt_lemmas, &mut sink) {
                return TheoryAction::Conflict(confl, TheoryLemmaKind::Adt);
            }
            let lemmas = sink.lemmas;
            all_lemmas.extend(lemmas);
            if let Some(confl) = self.euf.check_conflict() {
                all_lemmas.push((confl, TheoryLemmaKind::Euf));
                return TheoryAction::AddLemmas(all_lemmas);
            }
            if ctx.num_vars() > vars_before || has_active_lemma(ctx, &all_lemmas) {
                return TheoryAction::AddLemmas(all_lemmas);
            }
        }

        // 4. Arrays (ROW1, ROW2, Const, Map, Extensionality).
        //    Loop if a batch of eager-folded ROW1/ROW2 lemmas were already satisfied so they
        //    can never shadow Extensionality!
        loop {
            let arr_lemmas = self.arrays.check(&mut self.arena, &self.euf, |l| ctx.value(l));
            if arr_lemmas.is_empty() {
                break;
            }
            let mut sink = DynamicSink { ctx, lemmas: Vec::new() };
            self.materialize_array_lemmas(arr_lemmas, &mut sink);
            all_lemmas.extend(sink.lemmas);
            if let Some(confl) = self.euf.check_conflict() {
                all_lemmas.push((confl, TheoryLemmaKind::Euf));
                return TheoryAction::AddLemmas(all_lemmas);
            }
            if ctx.num_vars() > vars_before || has_active_lemma(ctx, &all_lemmas) {
                return TheoryAction::AddLemmas(all_lemmas);
            }
        }

        // 4b. Lambda beta-reduction (`select((lambda ((x K)) body), k) = body[x := k]`).
        let lam_lemmas = self.quant.check_lambdas(&mut self.arena, &self.euf, &self.arrays.selects);
        if !lam_lemmas.is_empty() {
            let mut sink = DynamicSink { ctx, lemmas: Vec::new() };
            for (mut premises, sel_term, rhs) in lam_lemmas {
                let eq = self.encode_eq(sel_term, rhs, &mut sink);
                premises.push(eq);
                sink.add_clause(premises, TheoryLemmaKind::ArrayMap);
            }
            all_lemmas.extend(sink.lemmas);
            if let Some(confl) = self.euf.check_conflict() {
                all_lemmas.push((confl, TheoryLemmaKind::Euf));
                return TheoryAction::AddLemmas(all_lemmas);
            }
            if ctx.num_vars() > vars_before || has_active_lemma(ctx, &all_lemmas) {
                return TheoryAction::AddLemmas(all_lemmas);
            }
        }

        // 5. Nelson–Oppen / Model-Based Theory Combination (EUF <-> LIA/LRA and EUF <-> BV).
        {
            let mut sink = DynamicSink { ctx, lemmas: Vec::new() };
            let bv_changed =
                !self.shared_bv_terms.is_empty() && self.check_bv_combination(&mut sink);
            let mbtc_changed = self.check_theory_combination(&mut sink) || bv_changed;
            all_lemmas.extend(sink.lemmas);
            if let Some(confl) = self.euf.check_conflict() {
                all_lemmas.push((confl, TheoryLemmaKind::Euf));
                return TheoryAction::AddLemmas(all_lemmas);
            }
            if mbtc_changed || ctx.num_vars() > vars_before || has_active_lemma(ctx, &all_lemmas) {
                if !all_lemmas.is_empty() {
                    return TheoryAction::AddLemmas(all_lemmas);
                }
                if mbtc_changed {
                    return TheoryAction::Consistent;
                }
            }
        }

        // 6. Quantifier E-matching round for active universal quantifiers.
        let q_insts = self.quant.ematch_round(&mut self.arena, &self.euf, |l| ctx.value(l));
        if !q_insts.is_empty() {
            let mut sink = DynamicSink { ctx, lemmas: Vec::new() };
            for (active_lit, inst_body) in q_insts {
                let inst_lit = self.encode_bool(inst_body, &mut sink);
                sink.add_clause(vec![active_lit.not(), inst_lit], TheoryLemmaKind::Axiom);
            }
            all_lemmas.extend(sink.lemmas);
            if let Some(confl) = self.euf.check_conflict() {
                all_lemmas.push((confl, TheoryLemmaKind::Euf));
                return TheoryAction::AddLemmas(all_lemmas);
            }
            if ctx.num_vars() > vars_before || has_active_lemma(ctx, &all_lemmas) {
                return TheoryAction::AddLemmas(all_lemmas);
            }
        }

        if let Some(confl) = self.euf.check_conflict() {
            return TheoryAction::Conflict(confl, TheoryLemmaKind::Euf);
        }
        if !all_lemmas.is_empty()
            && (ctx.num_vars() > vars_before || has_active_lemma(ctx, &all_lemmas))
        {
            return TheoryAction::AddLemmas(all_lemmas);
        }

        TheoryAction::Consistent
    }
}

fn eval_const_rat_term(arena: &TermArena, term: TermId) -> Option<BigRat> {
    match arena.term(term).clone() {
        Term::IntConst(n) => Some(BigRat::from_bigint(n)),
        Term::RealConst(r) => Some(r),
        Term::ToReal(a) => eval_const_rat_term(arena, a),
        Term::Neg(a) => Some(eval_const_rat_term(arena, a)?.negate()),
        Term::Abs(a) => Some(eval_const_rat_term(arena, a)?.abs()),
        Term::Add(args) => {
            let mut acc = BigRat::ZERO;
            for a in args {
                acc = acc.add_ref(&eval_const_rat_term(arena, a)?);
            }
            Some(acc)
        }
        Term::Sub(args) => {
            let mut acc = eval_const_rat_term(arena, *args.first()?)?;
            for &a in &args[1..] {
                acc = acc.sub_ref(&eval_const_rat_term(arena, a)?);
            }
            Some(acc)
        }
        Term::Mul(args) => {
            let mut acc = BigRat::ONE;
            for a in args {
                acc = acc.mul_ref(&eval_const_rat_term(arena, a)?);
            }
            Some(acc)
        }
        Term::RealDiv(a, b) => {
            let ra = eval_const_rat_term(arena, a)?;
            let rb = eval_const_rat_term(arena, b)?;
            if rb.is_zero() { None } else { Some(ra.div_ref(&rb)) }
        }
        _ => None,
    }
}

fn has_active_lemma(ctx: &SatContext<'_>, lemmas: &[(Vec<Lit>, TheoryLemmaKind)]) -> bool {
    lemmas.iter().any(|(c, _)| !c.iter().any(|&l| ctx.value(l) == Some(true)))
}

const MAX_MBQI_ROUNDS: usize = 32;

/// Solves `assertions` in `arena` using the native proof-producing CDCL(T) engine (with MBQI).
pub fn solve_assertions(
    arena: &mut TermArena,
    assertions: &[TermId],
    budget: ResourceBudget,
) -> NativeSolveResult {
    solve_assertions_inner(arena, assertions, budget, 2)
}

fn solve_assertions_inner(
    arena: &mut TermArena,
    assertions: &[TermId],
    budget: ResourceBudget,
    mbqi_depth: u8,
) -> NativeSolveResult {
    // Propagate top-level constant equalities `(= c_i const)` into other assertions so
    // bounded-range quantifiers like `(and (<= c_0 x) (<= x c_1))` and finite set constants
    // `(= c_5 {1, 2, 3, 4})` become statically visible to finite-domain quantifier expansion!
    let propagated = propagate_top_level_consts(arena, assertions);
    let known_supports = collect_known_array_supports(arena, &propagated);
    let effective_assertions: Vec<TermId> = propagated
        .into_iter()
        .map(|a| simplify_inner_quants_der_with_supports(arena, a, &known_supports, 0))
        .collect();
    let mut extra_clauses_terms: Vec<TermId> = Vec::new();

    struct ArenaGuard<'a> {
        dest: &'a mut TermArena,
        theory: Option<CombinedTheory>,
    }
    impl ArenaGuard<'_> {
        fn get(&mut self) -> &mut CombinedTheory {
            self.theory.as_mut().expect("theory present")
        }
    }
    impl Drop for ArenaGuard<'_> {
        fn drop(&mut self) {
            if let Some(th) = self.theory.take() {
                *self.dest = th.arena;
            }
        }
    }

    let mut sat = CdclT::new();
    sat.set_budget(budget.clone());
    let owned_arena = std::mem::take(arena);
    let mut guard = ArenaGuard {
        dest: arena,
        theory: Some(CombinedTheory::new(owned_arena, &mut sat, budget.clone())),
    };
    let theory = guard.get();

    #[cfg(not(target_arch = "wasm32"))]
    let t_init_enc = std::time::Instant::now();
    {
        let mut sink = InitSink(&mut sat);
        for &a in &effective_assertions {
            let lit = theory.encode_bool(a, &mut sink);
            sink.add_clause(vec![lit], TheoryLemmaKind::Axiom);
        }
        theory.emit_bounded_int_domains(&mut sink);
        theory.emit_finite_support_selects(&known_supports, &mut sink);
    }
    #[cfg(not(target_arch = "wasm32"))]
    let init_enc_ms = t_init_enc.elapsed().as_secs_f64() * 1000.0;
    let mut encoded_extras: usize = 0;
    let mut nonlin_rounds: usize = 0;

    for round in 0..=MAX_MBQI_ROUNDS {
        if budget.is_exhausted(0) {
            return NativeSolveResult::Unknown("timeout".into());
        }
        #[cfg(not(target_arch = "wasm32"))]
        let t_enc = std::time::Instant::now();
        if encoded_extras < extra_clauses_terms.len() {
            sat.reset_to_root(theory);
            let mut sink = InitSink(&mut sat);
            for &extra in &extra_clauses_terms[encoded_extras..] {
                let lit = theory.encode_bool(extra, &mut sink);
                sink.add_clause(vec![lit], TheoryLemmaKind::Axiom);
            }
            encoded_extras = extra_clauses_terms.len();
        }
        #[cfg(not(target_arch = "wasm32"))]
        let enc_ms = if round == 0 { init_enc_ms } else { t_enc.elapsed().as_secs_f64() * 1000.0 };
        #[cfg(not(target_arch = "wasm32"))]
        let t_solve = std::time::Instant::now();

        let solve_res = sat.solve(theory);
        #[cfg(not(target_arch = "wasm32"))]
        if std::env::var_os("SPOCK_SMT_PROFILE").is_some() {
            let solve_ms = t_solve.elapsed().as_secs_f64() * 1000.0;
            if enc_ms + solve_ms >= 20.0 {
                let tag = match &solve_res {
                    CdclResult::Sat(_) => "SAT",
                    CdclResult::Unsat(_) => "UNSAT",
                    CdclResult::Unknown(_) => "UNK",
                };
                eprintln!(
                    "[PROF] {tag:5} r={round} enc={enc_ms:6.1}ms solve={solve_ms:7.1}ms rup={:6.1}ms vars={:5} cls={:6} confl={:6} prop={:8} pchk={:6} fchk={:5} thlem={:5} arr_eq={:3} sel={:4}",
                    sat.stat_rup_us as f64 / 1000.0,
                    sat.num_vars(),
                    sat.num_clauses(),
                    sat.stat_conflicts,
                    sat.stat_propagations,
                    sat.stat_partial_checks,
                    sat.stat_full_checks,
                    sat.num_theory_lemmas(),
                    theory.arrays.array_eqs.len(),
                    theory.arrays.selects.len(),
                );
            }
        }
        match solve_res {
            CdclResult::Unsat(proof) => return NativeSolveResult::Unsat(proof),
            CdclResult::Unknown(reason) => return NativeSolveResult::Unknown(reason),
            CdclResult::Sat(sat_model) => {
                let unsupported_reason = theory.unsupported_reason.take();

                let has_active_quants = theory.quant.universals.iter().any(|q| {
                    let v = sat_model.get(q.active_lit.var() as usize).copied().unwrap_or(false);
                    if q.active_lit.is_neg() { !v } else { v }
                });

                let bv_vals = if theory.bv.has_bv_terms() {
                    theory.bv.extract_model(&sat_model)
                } else {
                    FxHashMap::default()
                };
                let mut model = Model::build(
                    &theory.arena,
                    &sat_model,
                    &theory.term_to_lit,
                    &theory.euf,
                    &theory.lia,
                    &theory.arrays,
                    &theory.adt,
                    &bv_vals,
                    has_active_quants,
                );
                if !bv_vals.is_empty() {
                    model.apply_bv_values(&theory.arena, &bv_vals);
                }

                if !has_active_quants && theory.refine_extensional_keys(&model, &mut sat) {
                    continue;
                }

                // Fast path: if there are no active quantifiers or sequence terms and the exact
                // concrete model already satisfies every assertion under exact evaluation (including
                // exact `*`/`div`/`mod`), return `Sat` immediately without nonlinear refinement.
                if !has_active_quants
                    && !theory.seq.has_seq_terms()
                    && model.verify_assertions_skip_quants(&theory.arena, assertions).is_ok()
                {
                    return NativeSolveResult::Sat(model);
                }

                // Model-driven exact linearization for non-constant `div`/`mod` and nonlinear `Mul`.
                let arith_lemmas = theory.refine_arith_from_model(&model);
                if !arith_lemmas.is_empty() {
                    if !theory.nonlin_muls.is_empty() {
                        nonlin_rounds += 1;
                        if nonlin_rounds > 8 {
                            return NativeSolveResult::Unknown(
                                "nonlinear arithmetic incomplete".into(),
                            );
                        }
                    }
                    let prev_len = extra_clauses_terms.len();
                    for l in arith_lemmas {
                        if !extra_clauses_terms.contains(&l) {
                            extra_clauses_terms.push(l);
                        }
                    }
                    if extra_clauses_terms.len() > prev_len {
                        continue;
                    }
                }

                // If an incomplete theory fragment was encountered (e.g. real division by
                // variable), a concrete model that directly satisfies EVERY quantifier-free
                // assertion under exact evaluation is still 100% sound!
                if let Some(reason) = unsupported_reason {
                    let has_quants = !theory.quant.universals.is_empty();
                    if !has_quants && model.verify_assertions(&theory.arena, assertions).is_ok() {
                        return NativeSolveResult::Sat(model);
                    }
                    return NativeSolveResult::Unknown(format!(
                        "native solver incomplete for {reason}"
                    ));
                }

                struct ActiveQuant {
                    guard_term: TermId,
                    vars: Vec<(String, crate::native::ast::SortId)>,
                    body: TermId,
                }
                // Collect active unbounded universal quantifiers (`sat_val(q.active_lit) == true`).
                let active_quants: Vec<ActiveQuant> = theory
                    .quant
                    .universals
                    .iter()
                    .filter(|q| {
                        let v =
                            sat_model.get(q.active_lit.var() as usize).copied().unwrap_or(false);
                        if q.active_lit.is_neg() { !v } else { v }
                    })
                    .map(|q| ActiveQuant {
                        guard_term: q.guard_term,
                        vars: q.vars.clone(),
                        body: q.body,
                    })
                    .collect();

                // Detect pointwise array definitions `(forall ((x K)) (= (select arr x) rhs(x)))`
                // among active quantifiers and install them as exact `ModelVal::Lambda` values
                // so MBQI and `get-value` decode wide/infinite comprehensions in O(1) rounds!
                if !active_quants.is_empty() {
                    let mut defined_arrays: FxHashMap<
                        NodeId,
                        (String, crate::native::ast::SortId, TermId),
                    > = FxHashMap::default();
                    let const_roots: FxHashSet<NodeId> =
                        theory.arrays.consts.iter().map(|c| theory.euf.find(c.node)).collect();
                    let store_roots: FxHashSet<NodeId> =
                        theory.arrays.stores.iter().map(|s| theory.euf.find(s.node)).collect();
                    for aq in &active_quants {
                        if aq.vars.len() != 1 {
                            continue;
                        }
                        let (ref vname, vsort) = aq.vars[0];
                        let Some((arr_term, rhs_term)) =
                            extract_pointwise_array_def(&mut theory.arena, aq.body, vname)
                        else {
                            continue;
                        };
                        let Some(arr_node) = theory.euf.node_of(arr_term) else {
                            continue;
                        };
                        let root = theory.euf.find(arr_node);
                        if defined_arrays.contains_key(&root)
                            || const_roots.contains(&root)
                            || store_roots.contains(&root)
                        {
                            continue;
                        }
                        if term_mentions_euf_root(&theory.arena, &theory.euf, rhs_term, root) {
                            continue;
                        }
                        // Verify consistency with every observed ground `select` on `root`.
                        let consistent = theory.arrays.selects.iter().all(|sel| {
                            if theory.euf.find(sel.arr_node) != root {
                                return true;
                            }
                            let k_val = model.eval(&theory.arena, sel.idx_term);
                            let mut env = FxHashMap::default();
                            env.insert(vname.clone(), k_val);
                            let rhs_val = model.eval_with_env(&theory.arena, rhs_term, &env);
                            let sel_val = model.eval(&theory.arena, sel.term);
                            model.val_eq(&theory.arena, &rhs_val, &sel_val)
                        });
                        if consistent {
                            defined_arrays.insert(root, (vname.clone(), vsort, rhs_term));
                        }
                    }
                    if !defined_arrays.is_empty() {
                        model.apply_defined_arrays(
                            &mut theory.arena,
                            &theory.euf,
                            &theory.arrays,
                            &defined_arrays,
                        );
                    }
                }

                if has_active_quants && theory.refine_extensional_keys(&model, &mut sat) {
                    continue;
                }

                // Model-driven sequence/string refinement (concat, extract, extensionality,
                // char-range regexes, `str.contains`, `str.<`).
                if theory.seq.has_seq_terms() {
                    let (mut seq_lemmas, seq_hit_cap) =
                        theory.seq.refine_from_model(&mut theory.arena, &theory.euf, &model);
                    seq_lemmas.retain(|t| !extra_clauses_terms.contains(t));
                    if !seq_lemmas.is_empty() {
                        extra_clauses_terms.extend(seq_lemmas);
                        continue;
                    }
                    if seq_hit_cap {
                        return NativeSolveResult::Unknown(
                            "sequence length exceeds model refinement cap".into(),
                        );
                    }
                }

                // Collect representative ground terms for Uninterpreted atoms in `model`.
                let mut uninterp_reps: FxHashMap<String, TermId> = FxHashMap::default();
                let mut uninterp_by_sort: FxHashMap<crate::native::ast::SortId, Vec<TermId>> =
                    FxHashMap::default();
                for (&tid, val) in &model.term_vals {
                    if let ModelVal::Uninterpreted(atom) = val {
                        uninterp_reps.entry(atom.clone()).or_insert_with(|| {
                            uninterp_by_sort
                                .entry(theory.arena.term_sort(tid))
                                .or_default()
                                .push(tid);
                            tid
                        });
                    }
                }
                for reps in uninterp_by_sort.values_mut() {
                    reps.sort_unstable();
                    reps.dedup();
                }

                if active_quants.is_empty() {
                    if let Err(err) = model.verify_assertions_skip_quants(&theory.arena, assertions)
                    {
                        return NativeSolveResult::Unknown(format!(
                            "model verification failed: {err}"
                        ));
                    }
                    return NativeSolveResult::Sat(model);
                }

                if mbqi_depth == 0 {
                    return NativeSolveResult::Unknown("quantifier model unverified".into());
                }

                // MBQI: verify each active universal quantifier against `model` using
                // `&mut theory.arena` directly so `sat` keeps all learned clauses across rounds!
                let mut new_insts = Vec::new();
                for (qi, ActiveQuant { guard_term, vars, body }) in active_quants.iter().enumerate()
                {
                    let mut bound_map = FxHashMap::default();
                    let mut fresh_vars = Vec::with_capacity(vars.len());
                    let mut domain_guards = Vec::new();
                    // Keep all outer-model Uninterpreted representatives pairwise distinct in `ce_query`.
                    for reps in uninterp_by_sort.values() {
                        if reps.len() >= 2 {
                            domain_guards.push(
                                theory.arena.intern_term(
                                    Term::Distinct(reps.clone()),
                                    theory.arena.bool_sort,
                                ),
                            );
                        }
                    }
                    for (vi, (vname, vsort)) in vars.iter().enumerate() {
                        let cv = theory.arena.mk_var(format!("__mbqi_c_{qi}_{vi}"), *vsort);
                        bound_map.insert(vname.clone(), cv);
                        fresh_vars.push((vname.clone(), *vsort, cv));
                        // For Uninterpreted sorts, restrict `cv` to the exact finite universe
                        // of `model` (non-empty: if no ground terms of this sort exist yet,
                        // use one canonical witness).
                        if matches!(theory.arena.sort(*vsort), Sort::Uninterpreted(_)) {
                            let mut opts = uninterp_by_sort.get(vsort).cloned().unwrap_or_default();
                            if opts.is_empty() {
                                opts.push(
                                    theory.arena.mk_var(format!("__mbqi_only_{qi}_{vi}"), *vsort),
                                );
                            }
                            let eqs: Vec<TermId> =
                                opts.into_iter().map(|r| theory.arena.mk_eq(cv, r)).collect();
                            domain_guards.push(theory.arena.mk_or(eqs));
                        }
                    }

                    let Some(body_m) = eval_under_model_for_mbqi(
                        &mut theory.arena,
                        *body,
                        &model,
                        &bound_map,
                        &uninterp_reps,
                    ) else {
                        return NativeSolveResult::Unknown(
                            "MBQI unsupported nested quantifier".into(),
                        );
                    };

                    let mut ce_query = vec![theory.arena.mk_not(body_m)];
                    ce_query.extend(domain_guards);

                    match solve_assertions_inner(
                        &mut theory.arena,
                        &ce_query,
                        budget.clone(),
                        mbqi_depth - 1,
                    ) {
                        NativeSolveResult::Unsat(_) => {
                            // Model satisfies this universal quantifier everywhere!
                        }
                        NativeSolveResult::Sat(ce_model) => {
                            // Map `ce_model`'s own Uninterpreted atom names back to outer ground terms!
                            let mut ce_uninterp_reps: FxHashMap<String, TermId> =
                                FxHashMap::default();
                            for reps in uninterp_by_sort.values() {
                                for &r in reps {
                                    if let ModelVal::Uninterpreted(atom) =
                                        ce_model.eval(&theory.arena, r)
                                    {
                                        ce_uninterp_reps.entry(atom).or_insert(r);
                                    }
                                }
                            }
                            // Extract counterexample tuple and instantiate the universal!
                            let mut subst = FxHashMap::default();
                            let mut ok = true;
                            for (vname, vsort, cv) in &fresh_vars {
                                let cval = ce_model.eval(&theory.arena, *cv);
                                if let Some(gt) = model_val_to_term(
                                    &mut theory.arena,
                                    &cval,
                                    *vsort,
                                    &ce_uninterp_reps,
                                ) {
                                    subst.insert(vname.clone(), gt);
                                } else if matches!(
                                    theory.arena.sort(*vsort),
                                    Sort::Uninterpreted(_)
                                ) {
                                    // Fresh witness outside existing representatives
                                    let w = theory
                                        .arena
                                        .mk_var(format!("__mbqi_w_{qi}_{vname}_{round}"), *vsort);
                                    subst.insert(vname.clone(), w);
                                } else {
                                    ok = false;
                                    break;
                                }
                            }
                            if !ok {
                                return NativeSolveResult::Unknown(
                                    "MBQI failed to lift counterexample".into(),
                                );
                            }
                            let inst = substitute(&mut theory.arena, *body, &subst);
                            // Guarded implication `guard_term => inst` is 100% sound under
                            // arbitrary Boolean polarity!
                            let guarded = theory.arena.mk_implies(*guard_term, inst);
                            new_insts.push(guarded);
                        }
                        NativeSolveResult::Unknown(r) => {
                            return NativeSolveResult::Unknown(format!("MBQI sub-query: {r}"));
                        }
                    }
                }

                if new_insts.is_empty() {
                    // ALL active universal quantifiers verified by MBQI!
                    if let Err(err) = model.verify_assertions_skip_quants(&theory.arena, assertions)
                    {
                        return NativeSolveResult::Unknown(format!(
                            "model verification failed: {err}"
                        ));
                    }
                    return NativeSolveResult::Sat(model);
                }

                // We found counterexample witnesses — guard against duplicate MBQI lemmas
                // that would otherwise spin identically until the round limit.
                new_insts.retain(|t| !extra_clauses_terms.contains(t));
                if new_insts.is_empty() {
                    return NativeSolveResult::Unknown("MBQI made no progress".into());
                }
                extra_clauses_terms.extend(new_insts);
            }
        }
    }

    NativeSolveResult::Unknown("MBQI round limit reached".into())
}

/// Extracts `(arr_term, rhs_term)` from a pointwise array definition
/// `(= (select arr x) rhs)` or `(= rhs (select arr x))` where `arr` does not mention `x`.
/// Simplifies top-level inner `Exists`/`Forall` via linear DER so comprehensions like
/// `{ x * 2 for x in 0..=300 }` become quantifier-free `ModelVal::Lambda` definitions!
fn extract_pointwise_array_def(
    arena: &mut TermArena,
    body: TermId,
    vname: &str,
) -> Option<(TermId, TermId)> {
    let extract_eq_pair = |arena: &TermArena, eq_term: TermId| -> Option<(TermId, TermId)> {
        let Term::Eq(lhs, rhs) = arena.term(eq_term).clone() else {
            return None;
        };
        let check = |sel_side: TermId, val_side: TermId| -> Option<(TermId, TermId)> {
            if let Term::Select(arr, idx) = arena.term(sel_side).clone()
                && let Term::Var { name, .. } = arena.term(idx)
                && name == vname
                && !crate::native::model::term_contains_var(arena, arr, vname)
            {
                return Some((arr, val_side));
            }
            None
        };
        check(lhs, rhs).or_else(|| check(rhs, lhs))
    };

    // Case 1: direct `(= (select arr x) rhs)`.
    if let Some((arr, val_side)) = extract_eq_pair(arena, body) {
        let simplified = simplify_inner_quants_der(arena, val_side, 0);
        if !term_has_quantifier(arena, simplified) {
            return Some((arr, simplified));
        }
        return None;
    }

    // Case 2: map-comprehension guarded pair
    // `(and (=> cond (= (select arr x) then_val)) (=> (not cond) (= (select arr x) else_val)))`.
    if let Term::And(args) = arena.term(body).clone()
        && args.len() == 2
        && let (Term::Implies(c1, e1), Term::Implies(c2, e2)) =
            (arena.term(args[0]).clone(), arena.term(args[1]).clone())
        && let (Some((arr1, v1)), Some((arr2, v2))) =
            (extract_eq_pair(arena, e1), extract_eq_pair(arena, e2))
        && arr1 == arr2
    {
        let (cond, t_val, f_val) = if matches!(arena.term(c2), Term::Not(inner) if *inner == c1) {
            (c1, v1, v2)
        } else if matches!(arena.term(c1), Term::Not(inner) if *inner == c2) {
            (c2, v2, v1)
        } else {
            return None;
        };
        let sc = simplify_inner_quants_der(arena, cond, 0);
        let st = simplify_inner_quants_der(arena, t_val, 0);
        let sf = simplify_inner_quants_der(arena, f_val, 0);
        if !term_has_quantifier(arena, sc)
            && !term_has_quantifier(arena, st)
            && !term_has_quantifier(arena, sf)
        {
            return Some((arr1, arena.mk_ite(sc, st, sf)));
        }
    }

    None
}

fn simplify_inner_quants_der(arena: &mut TermArena, term: TermId, depth: usize) -> TermId {
    simplify_inner_quants_der_with_supports(arena, term, &FxHashMap::default(), depth)
}

fn simplify_inner_quants_der_with_supports(
    arena: &mut TermArena,
    term: TermId,
    known_supports: &FxHashMap<TermId, Vec<TermId>>,
    depth: usize,
) -> TermId {
    if depth > 16 {
        return term;
    }
    match arena.term(term).clone() {
        Term::Exists { vars, body, .. } => {
            let b = simplify_inner_quants_der_with_supports(arena, body, known_supports, depth + 1);
            let (rem, nb) =
                simplify_quantifier_der_with_supports(arena, false, &vars, b, known_supports);
            if rem.is_empty() {
                nb
            } else if let Some(exp) = try_expand_finite_quantifier(arena, false, &rem, nb) {
                exp
            } else {
                term
            }
        }
        Term::Forall { vars, body, .. } => {
            let b = simplify_inner_quants_der_with_supports(arena, body, known_supports, depth + 1);
            let (rem, nb) =
                simplify_quantifier_der_with_supports(arena, true, &vars, b, known_supports);
            if rem.is_empty() {
                nb
            } else if let Some(exp) = try_expand_finite_quantifier(arena, true, &rem, nb) {
                exp
            } else {
                term
            }
        }
        Term::Not(a) => {
            let sa = simplify_inner_quants_der_with_supports(arena, a, known_supports, depth + 1);
            if sa == a { term } else { arena.mk_not(sa) }
        }
        Term::And(args) => {
            // Collect local `(= var rhs)` equalities in this conjunction where `rhs` has a
            // provable finite boolean-array support (e.g. `let __step_let = expr; any x in __step_let.subsets()`),
            // so `forall` conjuncts referencing `var` can eliminate into quantifier-free finite stores.
            let mut local_arr_defs: FxHashMap<String, TermId> = FxHashMap::default();
            for &a in &args {
                if let Term::Eq(l, r) = *arena.term(a) {
                    if let Term::Var { name, .. } = arena.term(l)
                        && extract_array_finite_support(arena, r, known_supports, 0).is_some()
                    {
                        local_arr_defs.insert(name.clone(), r);
                    } else if let Term::Var { name, .. } = arena.term(r)
                        && extract_array_finite_support(arena, l, known_supports, 0).is_some()
                    {
                        local_arr_defs.insert(name.clone(), l);
                    }
                }
            }
            let mut changed = false;
            let sargs: Vec<TermId> = args
                .into_iter()
                .map(|a| {
                    let a_eff = if !local_arr_defs.is_empty()
                        && matches!(arena.term(a), Term::Forall { .. })
                    {
                        substitute(arena, a, &local_arr_defs)
                    } else {
                        a
                    };
                    let sa = simplify_inner_quants_der_with_supports(
                        arena,
                        a_eff,
                        known_supports,
                        depth + 1,
                    );
                    if sa != a {
                        changed = true;
                    }
                    sa
                })
                .collect();
            if changed { arena.mk_and(sargs) } else { term }
        }
        Term::Or(args) => {
            let mut changed = false;
            let sargs: Vec<TermId> = args
                .into_iter()
                .map(|a| {
                    let sa = simplify_inner_quants_der_with_supports(
                        arena,
                        a,
                        known_supports,
                        depth + 1,
                    );
                    if sa != a {
                        changed = true;
                    }
                    sa
                })
                .collect();
            if changed { arena.mk_or(sargs) } else { term }
        }
        Term::Implies(a, b) => {
            let sa = simplify_inner_quants_der_with_supports(arena, a, known_supports, depth + 1);
            let sb = simplify_inner_quants_der_with_supports(arena, b, known_supports, depth + 1);
            if sa == a && sb == b { term } else { arena.mk_implies(sa, sb) }
        }
        Term::Ite(c, t, f) => {
            let sc = simplify_inner_quants_der_with_supports(arena, c, known_supports, depth + 1);
            let st = simplify_inner_quants_der_with_supports(arena, t, known_supports, depth + 1);
            let sf = simplify_inner_quants_der_with_supports(arena, f, known_supports, depth + 1);
            if sc == c && st == t && sf == f { term } else { arena.mk_ite(sc, st, sf) }
        }
        Term::Eq(a, b) => {
            let sa = simplify_inner_quants_der_with_supports(arena, a, known_supports, depth + 1);
            let sb = simplify_inner_quants_der_with_supports(arena, b, known_supports, depth + 1);
            if sa == a && sb == b { term } else { arena.mk_eq(sa, sb) }
        }
        Term::Lambda { vars, body, sort } => {
            let sb =
                simplify_inner_quants_der_with_supports(arena, body, known_supports, depth + 1);
            if vars.len() == 1
                && let Some(expanded) =
                    try_expand_finite_lambda(arena, &vars[0].0, vars[0].1, sb, sort)
            {
                return expanded;
            }
            if sb == body {
                term
            } else {
                arena.intern_term(Term::Lambda { vars, body: sb, sort }, sort)
            }
        }
        Term::Store(a, i, v) => {
            let sa = simplify_inner_quants_der_with_supports(arena, a, known_supports, depth + 1);
            let si = simplify_inner_quants_der_with_supports(arena, i, known_supports, depth + 1);
            let sv = simplify_inner_quants_der_with_supports(arena, v, known_supports, depth + 1);
            if sa == a && si == i && sv == v { term } else { arena.mk_store(sa, si, sv) }
        }
        Term::Select(a, i) => {
            let sa = simplify_inner_quants_der_with_supports(arena, a, known_supports, depth + 1);
            let si = simplify_inner_quants_der_with_supports(arena, i, known_supports, depth + 1);
            if sa == a && si == i { term } else { arena.mk_select(sa, si) }
        }
        Term::SeqUnit(e, s) => {
            let se = simplify_inner_quants_der_with_supports(arena, e, known_supports, depth + 1);
            if se == e { term } else { arena.mk_seq_unit(se, s) }
        }
        Term::SeqConcat(a, b) => {
            let sa = simplify_inner_quants_der_with_supports(arena, a, known_supports, depth + 1);
            let sb = simplify_inner_quants_der_with_supports(arena, b, known_supports, depth + 1);
            if sa == a && sb == b { term } else { arena.mk_seq_concat(sa, sb) }
        }
        Term::MapArray { op, args, sort } => {
            let mut changed = false;
            let sargs: Vec<TermId> = args
                .into_iter()
                .map(|a| {
                    let sa = simplify_inner_quants_der_with_supports(
                        arena,
                        a,
                        known_supports,
                        depth + 1,
                    );
                    if sa != a {
                        changed = true;
                    }
                    sa
                })
                .collect();
            if changed {
                arena.intern_term(Term::MapArray { op, args: sargs, sort }, sort)
            } else {
                term
            }
        }
        Term::App { func, args, sort } => {
            let mut changed = false;
            let sargs: Vec<TermId> = args
                .into_iter()
                .map(|a| {
                    let sa = simplify_inner_quants_der_with_supports(
                        arena,
                        a,
                        known_supports,
                        depth + 1,
                    );
                    if sa != a {
                        changed = true;
                    }
                    sa
                })
                .collect();
            if changed {
                arena.intern_term(Term::App { func, args: sargs, sort }, sort)
            } else {
                term
            }
        }
        _ => term,
    }
}

/// Expands a 1-argument `Term::Lambda { vars: [(vname, ksort)], body, sort }` into an exact
/// quantifier-free finite `store` chain over `ConstArray` whenever its support is provably finite
/// and small (bounded `Int` range `lo <= v <= hi` with `<= 24` values, or finite member domain
/// `v = e_1 \/ ... \/ v = e_m` with `<= 16` values, either for Bool sets or `ite(cond, t, def)`).
fn try_expand_finite_lambda(
    arena: &mut TermArena,
    vname: &str,
    ksort: SortId,
    body: TermId,
    arr_sort: SortId,
) -> Option<TermId> {
    let Sort::Array(k_s, v_s) = *arena.sort(arr_sort) else {
        return None;
    };
    if k_s != ksort {
        return None;
    }

    let extract_small_dom = |arena: &mut TermArena, guard: TermId| -> Option<Vec<TermId>> {
        if ksort == arena.int_sort
            && let Some((lo, hi)) = extract_int_range_bounds(arena, vname, guard, false)
            && lo <= hi
        {
            let span = hi.sub_ref(&lo).to_i64()?;
            if (0..=24).contains(&span) {
                let mut dom = Vec::with_capacity((span + 1) as usize);
                let mut cur = lo;
                while cur <= hi {
                    dom.push(arena.mk_int(cur.clone()));
                    cur = cur.add_ref(&BigInt::ONE);
                }
                return Some(dom);
            }
        }
        if let Some(pairs) = extract_guarded_finite_member_domain(arena, guard, vname)
            && pairs.len() <= 16
        {
            let mut dom: Vec<TermId> = Vec::with_capacity(pairs.len());
            for (_, e) in pairs {
                if !dom.contains(&e) {
                    dom.push(e);
                }
            }
            return Some(dom);
        }
        None
    };

    if v_s == arena.bool_sort {
        if let Some(dom) = extract_small_dom(arena, body) {
            let mut acc = arena.intern_term(
                Term::ConstArray { sort: arr_sort, value: arena.false_term },
                arr_sort,
            );
            for k_t in dom {
                let mut sub = FxHashMap::default();
                sub.insert(vname.to_owned(), k_t);
                let val_t = substitute(arena, body, &sub);
                acc = arena.mk_store(acc, k_t, val_t);
            }
            return Some(acc);
        }
        return None;
    }

    if let Term::Ite(cond, _then_b, else_b) = *arena.term(body)
        && !crate::native::model::term_contains_var(arena, else_b, vname)
        && let Some(dom) = extract_small_dom(arena, cond)
    {
        let mut acc =
            arena.intern_term(Term::ConstArray { sort: arr_sort, value: else_b }, arr_sort);
        for k_t in dom {
            let mut sub = FxHashMap::default();
            sub.insert(vname.to_owned(), k_t);
            let val_t = substitute(arena, body, &sub);
            acc = arena.mk_store(acc, k_t, val_t);
        }
        return Some(acc);
    }

    None
}

/// Collects provable finite boolean-array supports (`TermId -> [e_1, ..., e_k]`) from top-level
/// asserted equalities (flattened through top-level `And`, such as `(assert (typeok s_1))`).
fn collect_known_array_supports(
    arena: &TermArena,
    assertions: &[TermId],
) -> FxHashMap<TermId, Vec<TermId>> {
    let mut eqs: Vec<(TermId, TermId)> = Vec::new();
    let mut stack: Vec<TermId> = assertions.to_vec();
    while let Some(t) = stack.pop() {
        match arena.term(t) {
            Term::And(args) => stack.extend(args.iter().copied()),
            Term::Eq(a, b) => eqs.push((*a, *b)),
            _ => {}
        }
    }
    let mut supports: FxHashMap<TermId, Vec<TermId>> = FxHashMap::default();
    let mut changed = true;
    while changed {
        changed = false;
        for &(a, b) in &eqs {
            if !supports.contains_key(&a)
                && let Some(s) = extract_array_finite_support(arena, b, &supports, 0)
            {
                supports.insert(a, s);
                changed = true;
            }
            if !supports.contains_key(&b)
                && let Some(s) = extract_array_finite_support(arena, a, &supports, 0)
            {
                supports.insert(b, s);
                changed = true;
            }
        }
    }
    supports
}

fn term_has_quantifier(arena: &TermArena, t: TermId) -> bool {
    let mut stack = vec![t];
    let mut seen = FxHashSet::default();
    while let Some(cur) = stack.pop() {
        if !seen.insert(cur) {
            continue;
        }
        match arena.term(cur) {
            Term::Forall { .. } | Term::Exists { .. } | Term::Lambda { .. } => return true,
            Term::Not(a)
            | Term::Neg(a)
            | Term::Abs(a)
            | Term::ToReal(a)
            | Term::ToInt(a)
            | Term::IsInt(a)
            | Term::Tester { arg: a, .. }
            | Term::ConstArray { value: a, .. } => stack.push(*a),
            Term::Xor(a, b)
            | Term::Implies(a, b)
            | Term::Eq(a, b)
            | Term::Lt(a, b)
            | Term::Le(a, b)
            | Term::Gt(a, b)
            | Term::Ge(a, b)
            | Term::RealDiv(a, b)
            | Term::IntDiv(a, b)
            | Term::IntMod(a, b)
            | Term::Select(a, b) => {
                stack.push(*a);
                stack.push(*b);
            }
            Term::Ite(a, b, c) | Term::Store(a, b, c) => {
                stack.push(*a);
                stack.push(*b);
                stack.push(*c);
            }
            Term::And(args)
            | Term::Or(args)
            | Term::Distinct(args)
            | Term::Add(args)
            | Term::Sub(args)
            | Term::Mul(args)
            | Term::App { args, .. }
            | Term::MapArray { args, .. } => stack.extend(args),
            _ => {}
        }
    }
    false
}

/// Collects top-level `(= var ground_const)` equalities (with fixpoint through `c_4 = c_0`)
/// and substitutes them into all *other* assertions while preserving the defining equalities
/// so `model.var_vals` and concrete model verification remain exact.
fn propagate_top_level_consts(arena: &mut TermArena, assertions: &[TermId]) -> Vec<TermId> {
    // Collect top-level `(= var ground_const)` equalities ONLY from direct top-level `Term::Eq`
    // assertions (so `is_def` below always preserves the defining equality for model extraction!).
    // Separately flatten top-level `And`s only for `ctor_fields` (`(sel s_0) -> field_val`),
    // which never substitutes `s_0` itself and therefore always keeps `(= s_0 (mk_T ...))` intact.
    let mut eq_pairs: Vec<(TermId, TermId)> = Vec::new();
    let mut ctor_fields: FxHashMap<(String, String), TermId> = FxHashMap::default();
    for &t in assertions {
        if let Term::Eq(a, b) = *arena.term(t) {
            eq_pairs.push((a, b));
        }
    }
    let mut stack: Vec<TermId> = assertions.to_vec();
    while let Some(t) = stack.pop() {
        match arena.term(t).clone() {
            Term::And(args) => stack.extend(args),
            Term::Eq(a, b) => {
                let mut record_ctor = |var_t: TermId, val_t: TermId| {
                    if let Term::Var { name: vname, .. } = arena.term(var_t)
                        && let Term::App { func, args, .. } = arena.term(val_t)
                        && let Some((dt_name, ctor_idx)) = arena.ctor_lookup.get(func.as_str())
                        && let Some(dt) = arena.datatypes.get(dt_name)
                    {
                        let fields = &dt.ctors[*ctor_idx].fields;
                        for ((sel_name, _), &arg_t) in fields.iter().zip(args.iter()) {
                            ctor_fields.insert((vname.clone(), sel_name.clone()), arg_t);
                        }
                    }
                };
                record_ctor(a, b);
                record_ctor(b, a);
            }
            _ => {}
        }
    }
    let mut const_map: FxHashMap<String, TermId> = FxHashMap::default();
    let mut changed = true;
    while changed {
        changed = false;
        for &(a, b) in &eq_pairs {
            let resolve = |t: TermId, map: &FxHashMap<String, TermId>| -> Option<TermId> {
                if let Term::Var { name, .. } = arena.term(t) {
                    if let Some(&ct) = map.get(name.as_str()) {
                        return Some(ct);
                    }
                    return None;
                }
                if is_ground_const_term(arena, t, 0) {
                    return Some(t);
                }
                None
            };
            if let Term::Var { name, .. } = arena.term(a)
                && !const_map.contains_key(name.as_str())
                && let Some(ct) = resolve(b, &const_map)
            {
                const_map.insert(name.clone(), ct);
                changed = true;
            } else if let Term::Var { name, .. } = arena.term(b)
                && !const_map.contains_key(name.as_str())
                && let Some(ct) = resolve(a, &const_map)
            {
                const_map.insert(name.clone(), ct);
                changed = true;
            }
        }
    }
    // Also resolve `(sel var)` -> `field_val` inside `ctor_fields` using `const_map`, and
    // rewrite `(sel s_0)` inside assertions when `field_val` has a provable finite array support
    // (or is a ground constant), keeping defining equalities intact.
    if !const_map.is_empty() && !ctor_fields.is_empty() {
        for v in ctor_fields.values_mut() {
            *v = substitute(arena, *v, &const_map);
        }
    }
    ctor_fields.retain(|_, &mut v| {
        is_ground_const_term(arena, v, 0)
            || extract_array_finite_support(arena, v, &FxHashMap::default(), 0).is_some()
    });
    if const_map.is_empty() && ctor_fields.is_empty() {
        return assertions.to_vec();
    }
    let mut out = Vec::with_capacity(assertions.len());
    for &a in assertions {
        // Keep top-level defining `(= c_i rhs)` intact so `c_i` stays bound in the model!
        let is_def = matches!(arena.term(a), Term::Eq(l, r) if matches!(arena.term(*l), Term::Var { name, .. } if const_map.contains_key(name.as_str())) || matches!(arena.term(*r), Term::Var { name, .. } if const_map.contains_key(name.as_str())));
        if is_def {
            out.push(a);
        } else {
            let mut cur = if const_map.is_empty() { a } else { substitute(arena, a, &const_map) };
            if !ctor_fields.is_empty() {
                let mut memo = FxHashMap::default();
                cur = rewrite_known_ctor_selectors(arena, cur, &ctor_fields, &mut memo);
            }
            out.push(cur);
        }
    }
    out
}

fn rewrite_known_ctor_selectors(
    arena: &mut TermArena,
    term: TermId,
    ctor_fields: &FxHashMap<(String, String), TermId>,
    memo: &mut FxHashMap<TermId, TermId>,
) -> TermId {
    if let Some(&res) = memo.get(&term) {
        return res;
    }
    let sort = arena.term_sort(term);
    let out = match arena.term(term).clone() {
        Term::App { func, args, sort: asort } => {
            if args.len() == 1
                && let Term::Var { name, .. } = arena.term(args[0])
                && let Some(&rep) = ctor_fields.get(&(name.clone(), func.clone()))
            {
                rep
            } else {
                let mut changed = false;
                let nargs: Vec<TermId> = args
                    .into_iter()
                    .map(|a| {
                        let na = rewrite_known_ctor_selectors(arena, a, ctor_fields, memo);
                        if na != a {
                            changed = true;
                        }
                        na
                    })
                    .collect();
                if changed {
                    arena.intern_term(Term::App { func, args: nargs, sort: asort }, sort)
                } else {
                    term
                }
            }
        }
        Term::And(args) => {
            let mut changed = false;
            let nargs: Vec<TermId> = args
                .into_iter()
                .map(|a| {
                    let na = rewrite_known_ctor_selectors(arena, a, ctor_fields, memo);
                    if na != a {
                        changed = true;
                    }
                    na
                })
                .collect();
            if changed { arena.mk_and(nargs) } else { term }
        }
        Term::Or(args) => {
            let mut changed = false;
            let nargs: Vec<TermId> = args
                .into_iter()
                .map(|a| {
                    let na = rewrite_known_ctor_selectors(arena, a, ctor_fields, memo);
                    if na != a {
                        changed = true;
                    }
                    na
                })
                .collect();
            if changed { arena.mk_or(nargs) } else { term }
        }
        Term::Not(a) => {
            let na = rewrite_known_ctor_selectors(arena, a, ctor_fields, memo);
            if na == a { term } else { arena.mk_not(na) }
        }
        Term::Implies(a, b) => {
            let na = rewrite_known_ctor_selectors(arena, a, ctor_fields, memo);
            let nb = rewrite_known_ctor_selectors(arena, b, ctor_fields, memo);
            if na == a && nb == b { term } else { arena.mk_implies(na, nb) }
        }
        Term::Eq(a, b) => {
            let na = rewrite_known_ctor_selectors(arena, a, ctor_fields, memo);
            let nb = rewrite_known_ctor_selectors(arena, b, ctor_fields, memo);
            if na == a && nb == b { term } else { arena.mk_eq(na, nb) }
        }
        Term::Ite(c, t, f) => {
            let nc = rewrite_known_ctor_selectors(arena, c, ctor_fields, memo);
            let nt = rewrite_known_ctor_selectors(arena, t, ctor_fields, memo);
            let nf = rewrite_known_ctor_selectors(arena, f, ctor_fields, memo);
            if nc == c && nt == t && nf == f { term } else { arena.mk_ite(nc, nt, nf) }
        }
        Term::Select(a, i) => {
            let na = rewrite_known_ctor_selectors(arena, a, ctor_fields, memo);
            let ni = rewrite_known_ctor_selectors(arena, i, ctor_fields, memo);
            if na == a && ni == i { term } else { arena.mk_select(na, ni) }
        }
        Term::Store(a, i, v) => {
            let na = rewrite_known_ctor_selectors(arena, a, ctor_fields, memo);
            let ni = rewrite_known_ctor_selectors(arena, i, ctor_fields, memo);
            let nv = rewrite_known_ctor_selectors(arena, v, ctor_fields, memo);
            if na == a && ni == i && nv == v { term } else { arena.mk_store(na, ni, nv) }
        }
        Term::MapArray { op, args, sort: msort } => {
            let mut changed = false;
            let nargs: Vec<TermId> = args
                .into_iter()
                .map(|a| {
                    let na = rewrite_known_ctor_selectors(arena, a, ctor_fields, memo);
                    if na != a {
                        changed = true;
                    }
                    na
                })
                .collect();
            if changed {
                arena.intern_term(Term::MapArray { op, args: nargs, sort: msort }, sort)
            } else {
                term
            }
        }
        Term::Forall { vars, body, patterns } => {
            let nb = rewrite_known_ctor_selectors(arena, body, ctor_fields, memo);
            if nb == body {
                term
            } else {
                arena.intern_term(Term::Forall { vars, body: nb, patterns }, sort)
            }
        }
        Term::Exists { vars, body, patterns } => {
            let nb = rewrite_known_ctor_selectors(arena, body, ctor_fields, memo);
            if nb == body {
                term
            } else {
                arena.intern_term(Term::Exists { vars, body: nb, patterns }, sort)
            }
        }
        _ => term,
    };
    memo.insert(term, out);
    out
}

fn is_ground_const_term(arena: &TermArena, t: TermId, depth: usize) -> bool {
    if depth > 24 {
        return false;
    }
    match arena.term(t) {
        Term::BoolConst(_) | Term::IntConst(_) | Term::RealConst(_) | Term::StrConst(_) => true,
        Term::App { func, args, .. } if arena.ctor_lookup.contains_key(func.as_str()) => {
            args.iter().all(|&a| is_ground_const_term(arena, a, depth + 1))
        }
        Term::ConstArray { value, .. } => is_ground_const_term(arena, *value, depth + 1),
        Term::Store(base, k, v) => {
            is_ground_const_term(arena, *base, depth + 1)
                && is_ground_const_term(arena, *k, depth + 1)
                && is_ground_const_term(arena, *v, depth + 1)
        }
        _ => false,
    }
}

fn term_mentions_euf_root(arena: &TermArena, euf: &EufSolver, t: TermId, root: NodeId) -> bool {
    let mut stack = vec![t];
    let mut seen = FxHashSet::default();
    while let Some(cur) = stack.pop() {
        if !seen.insert(cur) {
            continue;
        }
        if let Some(n) = euf.node_of(cur)
            && euf.find(n) == root
        {
            return true;
        }
        match arena.term(cur) {
            Term::Not(a)
            | Term::Neg(a)
            | Term::Abs(a)
            | Term::ToReal(a)
            | Term::ToInt(a)
            | Term::IsInt(a)
            | Term::Tester { arg: a, .. }
            | Term::ConstArray { value: a, .. } => stack.push(*a),
            Term::Xor(a, b)
            | Term::Implies(a, b)
            | Term::Eq(a, b)
            | Term::Lt(a, b)
            | Term::Le(a, b)
            | Term::Gt(a, b)
            | Term::Ge(a, b)
            | Term::RealDiv(a, b)
            | Term::IntDiv(a, b)
            | Term::IntMod(a, b)
            | Term::Select(a, b) => {
                stack.push(*a);
                stack.push(*b);
            }
            Term::Ite(a, b, c) | Term::Store(a, b, c) => {
                stack.push(*a);
                stack.push(*b);
                stack.push(*c);
            }
            Term::And(args)
            | Term::Or(args)
            | Term::Distinct(args)
            | Term::Add(args)
            | Term::Sub(args)
            | Term::Mul(args)
            | Term::App { args, .. }
            | Term::MapArray { args, .. } => stack.extend(args),
            _ => {}
        }
    }
    false
}

/// Evaluates constant integer expressions like `5`, `(- 1)`, `(+ 2 3)`, `(- 5 5)`.
fn eval_const_int(arena: &TermArena, term: TermId) -> Option<BigInt> {
    match arena.term(term).clone() {
        Term::IntConst(n) => Some(n),
        Term::Neg(a) => Some(eval_const_int(arena, a)?.negate()),
        Term::Abs(a) => Some(eval_const_int(arena, a)?.abs()),
        Term::Add(args) => {
            let mut acc = BigInt::ZERO;
            for a in args {
                acc = acc.add_ref(&eval_const_int(arena, a)?);
            }
            Some(acc)
        }
        Term::Sub(args) if !args.is_empty() => {
            let mut acc = eval_const_int(arena, args[0])?;
            for a in &args[1..] {
                acc = acc.sub_ref(&eval_const_int(arena, *a)?);
            }
            Some(acc)
        }
        Term::Mul(args) => {
            let mut acc = BigInt::ONE;
            for a in args {
                acc = acc.mul_ref(&eval_const_int(arena, a)?);
            }
            Some(acc)
        }
        _ => None,
    }
}

/// Persistent incremental CDCL(T) engine backing [`crate::native::NativeSession`].
///
/// Reuses base-scope learned clauses, EUF congruence structure, LIA tableau rows, and array/ADT
/// lemmas across `push`/`pop`/`check-sat` calls via MiniSat-style assumption activation literals,
/// falling back transparently to multi-round MBQI / nonlinear refinement when needed.
pub(crate) struct IncrementalEngine {
    sat: CdclT,
    theory: CombinedTheory,
    /// Activation literal per active `push` scope (`scope_acts[k - 1]` guards scope `k`).
    scope_acts: Vec<Lit>,
    /// Index up to which `NativeSession::assertions` have already been encoded into `sat`.
    encoded_len: usize,
    /// Ground constants `var -> const_term` collected solely from permanent scope-0 equalities.
    base_consts: FxHashMap<String, TermId>,
    /// Provable finite boolean array supports collected solely from permanent scope-0 assertions.
    known_supports: FxHashMap<TermId, Vec<TermId>>,
    /// Already-emitted 1D bounded-int domain splits `(term, lo, hi)`.
    emitted_bounded_keys: FxHashSet<(TermId, i64, i64)>,
    /// Already-emitted finite-support select axioms (`select_term`).
    emitted_support_selects: FxHashSet<TermId>,
}

/// Enumerates all ground terms of a small finite non-recursive datatype / `Bool` sort up to
/// `limit` inhabitants (e.g. `Jug = {j1, j2}`, `RM = {r1, r2, r3}`, `Message = Prepared(RM) | Commit | Abort`).
fn enum_finite_domain_terms(
    arena: &mut TermArena,
    sort: SortId,
    limit: usize,
) -> Option<Vec<TermId>> {
    match arena.sort(sort).clone() {
        Sort::Bool if limit >= 2 => Some(vec![arena.false_term, arena.true_term]),
        Sort::Datatype(dt_name) => {
            let ctors = arena.datatypes.get(&dt_name)?.ctors.clone();
            let mut out = Vec::new();
            for ctor in ctors {
                if ctor.fields.is_empty() {
                    let t = arena
                        .intern_term(Term::App { func: ctor.name, args: Vec::new(), sort }, sort);
                    out.push(t);
                    if out.len() > limit {
                        return None;
                    }
                } else {
                    let mut fdoms = Vec::with_capacity(ctor.fields.len());
                    let mut prod = 1usize;
                    for (_, fs) in &ctor.fields {
                        if *fs == sort {
                            return None; // recursive datatype
                        }
                        let fd = enum_finite_domain_terms(arena, *fs, limit)?;
                        prod = prod.saturating_mul(fd.len());
                        if prod == 0 || out.len().saturating_add(prod) > limit {
                            return None;
                        }
                        fdoms.push(fd);
                    }
                    let mut combos: Vec<Vec<TermId>> = vec![Vec::new()];
                    for fd in fdoms {
                        let mut next = Vec::with_capacity(combos.len() * fd.len());
                        for c in &combos {
                            for &v in &fd {
                                let mut nc = c.clone();
                                nc.push(v);
                                next.push(nc);
                            }
                        }
                        combos = next;
                    }
                    for args in combos {
                        let t = arena
                            .intern_term(Term::App { func: ctor.name.clone(), args, sort }, sort);
                        out.push(t);
                    }
                }
            }
            if out.is_empty() || out.len() > limit { None } else { Some(out) }
        }
        _ => None,
    }
}

fn term_has_seq_or_str(arena: &TermArena, t: TermId) -> bool {
    let mut stack = vec![t];
    let mut seen = FxHashSet::default();
    while let Some(cur) = stack.pop() {
        if !seen.insert(cur) {
            continue;
        }
        if matches!(arena.sort(arena.term_sort(cur)), Sort::Seq(_) | Sort::String) {
            return true;
        }
        match arena.term(cur) {
            Term::StrConst(_)
            | Term::SeqEmpty(_)
            | Term::SeqUnit(_, _)
            | Term::SeqConcat(_, _)
            | Term::SeqLen(_)
            | Term::SeqNth(_, _)
            | Term::SeqExtract(_, _, _)
            | Term::StrFromCode(_)
            | Term::StrToCode(_)
            | Term::StrPrefixOf(_, _)
            | Term::StrSuffixOf(_, _)
            | Term::StrContains(_, _)
            | Term::StrLt(_, _)
            | Term::StrLe(_, _)
            | Term::StrInCharRanges { .. } => return true,
            Term::Not(a)
            | Term::Neg(a)
            | Term::Abs(a)
            | Term::ToReal(a)
            | Term::ToInt(a)
            | Term::IsInt(a)
            | Term::Tester { arg: a, .. }
            | Term::ConstArray { value: a, .. } => stack.push(*a),
            Term::Xor(a, b)
            | Term::Implies(a, b)
            | Term::Eq(a, b)
            | Term::Lt(a, b)
            | Term::Le(a, b)
            | Term::Gt(a, b)
            | Term::Ge(a, b)
            | Term::RealDiv(a, b)
            | Term::IntDiv(a, b)
            | Term::IntMod(a, b)
            | Term::Select(a, b) => {
                stack.push(*a);
                stack.push(*b);
            }
            Term::Ite(a, b, c) | Term::Store(a, b, c) => {
                stack.push(*a);
                stack.push(*b);
                stack.push(*c);
            }
            Term::And(args)
            | Term::Or(args)
            | Term::Distinct(args)
            | Term::Add(args)
            | Term::Sub(args)
            | Term::Mul(args)
            | Term::App { args, .. }
            | Term::MapArray { args, .. } => stack.extend(args),
            Term::Forall { body, .. } | Term::Exists { body, .. } | Term::Lambda { body, .. } => {
                stack.push(*body)
            }
            _ => {}
        }
    }
    false
}

impl IncrementalEngine {
    pub(crate) fn new() -> Self {
        Self::with_arena(TermArena::new())
    }

    pub(crate) fn with_arena(arena: TermArena) -> Self {
        let mut sat = CdclT::new();
        sat.set_materialize_proof(false);
        let theory = CombinedTheory::new(arena, &mut sat, ResourceBudget::default());
        Self {
            sat,
            theory,
            scope_acts: Vec::new(),
            encoded_len: 0,
            base_consts: FxHashMap::default(),
            known_supports: FxHashMap::default(),
            emitted_bounded_keys: FxHashSet::default(),
            emitted_support_selects: FxHashSet::default(),
        }
    }

    pub(crate) fn arena(&self) -> &TermArena {
        &self.theory.arena
    }

    pub(crate) fn arena_mut(&mut self) -> &mut TermArena {
        &mut self.theory.arena
    }

    pub(crate) fn push(&mut self) {
        let act = Lit::pos(self.sat.fresh_var());
        self.scope_acts.push(act);
    }

    pub(crate) fn pop(&mut self, new_assertions_len: usize) {
        self.sat.reset_to_root(&mut self.theory);
        if let Some(act) = self.scope_acts.pop() {
            // Permanently deactivate the popped scope so its guarded clauses become satisfied
            // and can be collected by `reduce_db`, while all pure base-scope clauses survive!
            self.sat.add_clause(vec![act.not()]);
        }
        self.encoded_len = self.encoded_len.min(new_assertions_len);
    }

    pub(crate) fn export_glue_clauses(&self, max_lbd: u16, max_len: usize) -> Vec<Vec<Lit>> {
        self.sat.export_glue_clauses(max_lbd, max_len)
    }

    pub(crate) fn check_sat(
        &mut self,
        assertions: &[TermId],
        assertion_scopes: &[usize],
        budget: ResourceBudget,
    ) -> NativeSolveResult {
        // Queries using sequences/strings or uneliminable quantifiers need the full multi-round
        self.sat.set_budget(budget.clone());
        self.theory.budget = budget.clone();
        self.sat.reset_to_root(&mut self.theory);

        // 1. Collect newly added permanent scope-0 constant bindings and finite array supports.
        let mut pending_encoded: Vec<(usize, TermId)> = Vec::new();
        if self.encoded_len < assertions.len() {
            let mut new_base_eqs: Vec<(TermId, TermId)> = Vec::new();
            let mut new_base_terms: Vec<TermId> = Vec::new();
            for i in self.encoded_len..assertions.len() {
                if assertion_scopes[i] == 0 {
                    let t = assertions[i];
                    new_base_terms.push(t);
                    if let Term::Eq(a, b) = *self.theory.arena.term(t) {
                        new_base_eqs.push((a, b));
                    }
                }
            }
            if !new_base_eqs.is_empty() {
                let mut changed = true;
                while changed {
                    changed = false;
                    for &(a, b) in &new_base_eqs {
                        let resolve =
                            |t: TermId, map: &FxHashMap<String, TermId>, arena: &TermArena| {
                                if let Term::Var { name, .. } = arena.term(t) {
                                    return map.get(name.as_str()).copied();
                                }
                                if is_ground_const_term(arena, t, 0) {
                                    return Some(t);
                                }
                                None
                            };
                        if let Term::Var { name, .. } = self.theory.arena.term(a)
                            && !self.base_consts.contains_key(name.as_str())
                            && let Some(ct) = resolve(b, &self.base_consts, &self.theory.arena)
                        {
                            self.base_consts.insert(name.clone(), ct);
                            changed = true;
                        } else if let Term::Var { name, .. } = self.theory.arena.term(b)
                            && !self.base_consts.contains_key(name.as_str())
                            && let Some(ct) = resolve(a, &self.base_consts, &self.theory.arena)
                        {
                            self.base_consts.insert(name.clone(), ct);
                            changed = true;
                        }
                    }
                }
            }
            if !new_base_terms.is_empty() {
                let sub_terms: Vec<TermId> = if self.base_consts.is_empty() {
                    new_base_terms
                } else {
                    new_base_terms
                        .into_iter()
                        .map(|t| substitute(&mut self.theory.arena, t, &self.base_consts))
                        .collect()
                };
                let added_supports = collect_known_array_supports(&self.theory.arena, &sub_terms);
                for (k, v) in added_supports {
                    self.known_supports.entry(k).or_insert(v);
                }
            }

            // Pre-simplify new assertions and verify none retain uneliminated quantifiers/lambdas.
            for i in self.encoded_len..assertions.len() {
                let raw = assertions[i];
                let scope = assertion_scopes[i];
                let eff = if self.base_consts.is_empty() {
                    raw
                } else {
                    let is_def = matches!(
                        *self.theory.arena.term(raw),
                        Term::Eq(a, b)
                            if matches!(self.theory.arena.term(a), Term::Var { name, .. } if self.base_consts.contains_key(name.as_str()))
                                || matches!(self.theory.arena.term(b), Term::Var { name, .. } if self.base_consts.contains_key(name.as_str()))
                    );
                    if is_def {
                        raw
                    } else {
                        substitute(&mut self.theory.arena, raw, &self.base_consts)
                    }
                };
                let simp = simplify_inner_quants_der_with_supports(
                    &mut self.theory.arena,
                    eff,
                    &self.known_supports,
                    0,
                );
                if term_has_quantifier(&self.theory.arena, simp) {
                    // Defer to full `solve_assertions` (with ctor_fields + MBQI) without
                    // encoding uneliminated quantifiers into the incremental CDCL state.
                    return solve_assertions(&mut self.theory.arena, assertions, budget);
                }
                pending_encoded.push((scope, simp));
            }

            // 2. Incrementally encode all newly simplified quantifier-free assertions.
            let mut sink = InitSink(&mut self.sat);
            for (scope, simp) in pending_encoded {
                let lit = self.theory.encode_bool(simp, &mut sink);
                if scope == 0 {
                    sink.add_clause(vec![lit], TheoryLemmaKind::Axiom);
                } else {
                    let act = self.scope_acts[scope - 1];
                    sink.add_clause(vec![act.not(), lit], TheoryLemmaKind::Axiom);
                }
            }
            self.encoded_len = assertions.len();
            self.theory
                .emit_bounded_int_domains_incremental(&mut self.emitted_bounded_keys, &mut sink);
            self.theory.emit_finite_support_selects_incremental(
                &self.known_supports,
                &mut self.emitted_support_selects,
                &mut sink,
            );
        }

        // 3. Solve under active scope assumptions (reusing all base-scope learned clauses!),
        //    with in-place incremental `Seq`/String refinement so sequence axioms never discard
        //    learned clauses or force a cold restart across refinement rounds or BMC depths!
        for _seq_round in 0..32 {
            if budget.is_exhausted(0) {
                return NativeSolveResult::Unknown("timeout".into());
            }
            #[cfg(not(target_arch = "wasm32"))]
            let t_solve = std::time::Instant::now();
            let solve_res = self.sat.solve_with_assumptions(&self.scope_acts, &mut self.theory);
            #[cfg(not(target_arch = "wasm32"))]
            if std::env::var_os("SPOCK_SMT_PROFILE").is_some() {
                let solve_ms = t_solve.elapsed().as_secs_f64() * 1000.0;
                if solve_ms >= 20.0 {
                    let tag = match &solve_res {
                        CdclResult::Sat(_) => "SAT",
                        CdclResult::Unsat(_) => "UNSAT",
                        CdclResult::Unknown(_) => "UNK",
                    };
                    eprintln!(
                        "[PROF-INC] {tag:5} scopes={} solve={solve_ms:7.1}ms rup={:6.1}ms vars={:5} cls={:6} confl={:6} prop={:8} thlem={:5} red={}",
                        self.scope_acts.len(),
                        self.sat.stat_rup_us as f64 / 1000.0,
                        self.sat.num_vars(),
                        self.sat.num_clauses(),
                        self.sat.stat_conflicts,
                        self.sat.stat_propagations,
                        self.sat.num_theory_lemmas(),
                        self.sat.stat_reductions,
                    );
                }
            }

            match solve_res {
                CdclResult::Unsat(proof) => return NativeSolveResult::Unsat(proof),
                CdclResult::Unknown(reason) => return NativeSolveResult::Unknown(reason),
                CdclResult::Sat(sat_model) => {
                    let has_active_quants = self.theory.quant.universals.iter().any(|q| {
                        let v =
                            sat_model.get(q.active_lit.var() as usize).copied().unwrap_or(false);
                        if q.active_lit.is_neg() { !v } else { v }
                    });
                    if has_active_quants
                        || self.theory.unsupported_reason.is_some()
                        || !self.theory.nonlin_muls.is_empty()
                    {
                        return solve_assertions(&mut self.theory.arena, assertions, budget);
                    }
                    let bv_vals = if self.theory.bv.has_bv_terms() {
                        self.theory.bv.extract_model(&sat_model)
                    } else {
                        FxHashMap::default()
                    };
                    let mut model = Model::build(
                        &self.theory.arena,
                        &sat_model,
                        &self.theory.term_to_lit,
                        &self.theory.euf,
                        &self.theory.lia,
                        &self.theory.arrays,
                        &self.theory.adt,
                        &bv_vals,
                        false,
                    );
                    if !bv_vals.is_empty() {
                        model.apply_bv_values(&self.theory.arena, &bv_vals);
                    }
                    if self.theory.refine_extensional_keys(&model, &mut self.sat) {
                        continue;
                    }
                    if !self.theory.div_mod_pairs.is_empty() {
                        let arith_lemmas = self.theory.refine_arith_from_model(&model);
                        if !arith_lemmas.is_empty() {
                            self.sat.reset_to_root(&mut self.theory);
                            let mut sink = InitSink(&mut self.sat);
                            for lemma in arith_lemmas {
                                let lit = self.theory.encode_bool(lemma, &mut sink);
                                sink.add_clause(vec![lit], TheoryLemmaKind::Axiom);
                            }
                            continue;
                        }
                    }
                    if self.theory.seq.has_seq_terms() {
                        let (seq_lemmas, seq_hit_cap) = self.theory.seq.refine_from_model(
                            &mut self.theory.arena,
                            &self.theory.euf,
                            &model,
                        );
                        if !seq_lemmas.is_empty() {
                            self.sat.reset_to_root(&mut self.theory);
                            let mut sink = InitSink(&mut self.sat);
                            for lemma in seq_lemmas {
                                let lit = self.theory.encode_bool(lemma, &mut sink);
                                sink.add_clause(vec![lit], TheoryLemmaKind::Axiom);
                            }
                            continue;
                        }
                        if seq_hit_cap {
                            return NativeSolveResult::Unknown(
                                "sequence length exceeds model refinement cap".into(),
                            );
                        }
                    }
                    if model.verify_assertions_skip_quants(&self.theory.arena, assertions).is_ok() {
                        return NativeSolveResult::Sat(model);
                    }
                    // Fall back to full multi-round MBQI / nonlinear solver.
                    return solve_assertions(&mut self.theory.arena, assertions, budget);
                }
            }
        }
        solve_assertions(&mut self.theory.arena, assertions, budget)
    }
}
