//! Translation of `spock_ir::Program` into typed SMT-LIB2 declarations, predicates, and
//! branch transitions (RFD0009).

use crate::source::Source;

use rustc_hash::{FxHashMap, FxHashSet};
use spock_ir::{
    ActionId, BinOp, Builtin, ConstId, Domain, Expr, ExprKind, FnId, LocalId, PathStep, Pattern,
    Program, Span, Step, Temporal, Ty, Type, TypeDefKind, TypeId, UnOp,
};

/// An encoding error (unsupported construct or invalid model for SMT).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EncodeError {
    pub message: String,
    pub span: Option<Span>,
}

impl EncodeError {
    pub fn new(message: impl Into<String>, span: Option<Span>) -> Self {
        EncodeError { message: message.into(), span }
    }
}

/// A Skolem constant or function `(declare-const name ret)` / `(declare-fun name (args) ret)`.
#[derive(Debug, Clone)]
pub struct Skolem {
    pub name: String,
    pub args: Vec<String>,
    pub ret: String,
}

impl Skolem {
    pub fn constant(name: String, sort: String) -> Self {
        Skolem { name, args: Vec::new(), ret: sort }
    }

    pub fn declare(&self, out: &mut Source) {
        self.declare_as(&self.name, out);
    }

    pub fn declare_as(&self, renamed: &str, out: &mut Source) {
        if self.args.is_empty() {
            writeln!(out, "(declare-const {renamed} {})", self.ret);
        } else {
            writeln!(out, "(declare-fun {renamed} ({}) {})", self.args.join(" "), self.ret);
        }
    }
}

/// A well-definedness obligation emitted for a partial operation (`div`, `rem`, `slice`, etc.).
#[derive(Debug, Clone)]
pub struct EvalCheck {
    pub reason: String,
    pub smt: String,
    /// Optional stronger (quantifier-short-circuit-free) form `forall x in D. wd(x)`. If `Unsat`
    /// under negation, `smt` holds immediately without invoking nested short-circuit quantifiers.
    pub simple_smt: Option<String>,
    /// Source span of the partial operation expression, when available.
    pub span: Option<Span>,
    /// True when this check sits inside an `any`/`all`/`choose` whose binder type has no SMT
    /// iteration order matching `spock_engine` (e.g. `Set<Set<T>>` or abstract sort). A counter-
    /// example degrades to `Unknown` ("evaluation order") instead of a definite evaluation error.
    pub uncertain_order: bool,
    /// When this check is map-key presence on a top-level (1D or 2D) `State` map field
    /// (`self.f[k]` or `self.f[k1][k2]` with keys provably within the declared key types), records
    /// the corresponding totality predicate (`dom_f<fi>` / `dom2_f<fi>`) so `prove` can discharge
    /// it statically whenever that predicate is proved inductively total.
    pub map_dom_fn: Option<String>,
}

/// One symbolic transition branch of an action (a leaf of `Step::Any` / `Step::If` / `Step::Match`).
#[derive(Debug, Clone)]
pub struct Branch {
    /// The innermost action reached through tail calls on `self` (matches `spock_engine`).
    pub action: ActionId,
    /// Action arguments: `(name, ty, smt_expr)` for decoding counterexamples.
    pub args: Vec<(String, Ty, String)>,
    /// Fresh Skolem constants/functions introduced along this branch.
    pub skolems: Vec<Skolem>,
    /// Additional axioms (e.g. from `choose`, `min`, `max`, `len`) required by this branch.
    pub axioms: Vec<String>,
    /// True if this branch used an unbounded `choose` (must not be existentially quantified in
    /// `enabled(...)`, which would turn deterministic `choose` into angelic choice).
    pub has_unbounded_choose: bool,
    /// Witness-existence obligations for every `choose` evaluated along this branch. Each formula
    /// must hold whenever `guard` holds; otherwise the branch hits `choose found no element`.
    pub choose_defined: Vec<String>,
    /// Evaluation well-definedness obligations collected along this branch, each already guarded
    /// by the prior step guards active when that expression was evaluated.
    pub eval_checks: Vec<EvalCheck>,
    /// Conjunction of all path guards (`require`, domain membership, pattern matches).
    pub guard: String,
    /// SMT expression for the resulting state.
    pub next: String,
    /// Direct per-field SMT expressions for the resulting `State` struct when `next` is a
    /// `State { ... }` literal, `Self { ..base, ... }` update, or state local — avoids emitting
    /// `(mk_T_... ...)` constructor terms in state equalities (faster and avoids Z3 5.4.1's
    /// wrong-`unsat` bug and `(T_f0 (mk_T ...))` array-lambda reduction issue).
    pub next_fields: Option<Vec<String>>,
}

/// A named safety predicate on a state or step.
#[derive(Debug, Clone)]
pub struct NamedPred {
    pub name: String,
    /// SMT Bool formula over `s` (for state predicates) or `s` and `s_next` (for step predicates).
    pub smt: String,
    /// Auxiliary constants/functions and axioms required by the predicate.
    pub skolems: Vec<Skolem>,
    pub axioms: Vec<String>,
    /// Witness-existence obligations for `choose` expressions evaluated in this predicate.
    pub choose_defined: Vec<String>,
    /// Evaluation well-definedness obligations for partial operations in this predicate, already
    /// guarded by short-circuiting `if`/`match`/`&&`/`||`/`==>`/`any`/`all`/`choose`.
    pub eval_checks: Vec<EvalCheck>,
}

/// A well-definedness or type-range obligation on a bound constant that must be verified before
/// assumptions or proofs run (exit 150 on failure, matching `spock check`).
#[derive(Debug, Clone)]
pub struct ConstCheck {
    pub name: String,
    pub message: String,
    pub smt: String,
    pub span: Span,
    /// Byte length of `Encoded::preamble` immediately after this constant's definition, before any
    /// subsequent constants are asserted (so a later constant cannot mask an earlier violation).
    pub preamble_end: usize,
    /// True when the check sits inside an unordered short-circuiting quantifier/choose.
    pub uncertain_order: bool,
}

/// Maximum finite product-domain cardinality for quantifier-free belief-set BMC of `exists_var`.
pub const MAX_EXISTS_VAR_DOMAIN: usize = 32;

/// Encoding mode distinguishing bounded symbolic checking (`check_symbolic`) from unbounded
/// inductive proving (`prove`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum EncodeMode {
    Symbolic,
    Prove,
}

/// A safety-fragment `guarantees(F, G)` temporal property, decomposed into canonical
/// `SafetySpec(Init, Inv, Step)` components for both `F` (environment) and `G` (system).
///
/// By `safetySpec_with_inv_iff` and `safety_guarantees_iff_monitor` in `TemporalOps.lean`:
/// - `env_init(s_cur) = InitE(s_cur) /\ InvE(s_cur)`
/// - `env_inv(s_cur) = InvE(s_cur)`
/// - `env_step(s_cur, s_next) = StepE(s_cur, s_next) /\ InvE(s_next)`
/// - `sys_init(s_cur) = InitM(s_cur) /\ InvM(s_cur)`
/// - `sys_inv(s_cur) = InvM(s_cur)`
/// - `sys_step(s_cur, s_next) = StepM(s_cur, s_next) /\ InvM(s_next)`
#[derive(Debug, Clone)]
pub struct GuaranteesProp {
    pub name: String,
    pub span: Span,
    pub env_init: NamedPred,
    pub env_inv: NamedPred,
    pub env_step: NamedPred,
    pub sys_init: NamedPred,
    pub sys_inv: NamedPred,
    pub sys_step: NamedPred,
}

/// One universally-quantified temporal (or outer rigid) variable binder inside `ForallVarProp`.
#[derive(Debug, Clone)]
pub struct ForallVarBinder {
    pub name: String,
    /// If `true`, this is an outer rigid `all` binder (same value across `pre` and `post`).
    pub rigid: bool,
    /// Placeholder SMT identifier for the variable at `s_cur` (e.g. `"__fv_pre_0"`).
    pub pre_var: String,
    /// Placeholder SMT identifier for the variable at `s_next` (equals `pre_var` when `rigid`).
    pub post_var: String,
    pub sort: String,
    /// Domain + TypeOK constraint with placeholder `"__fv"` for the variable name.
    pub domain_pred: String,
    pub skolems: Vec<Skolem>,
    pub axioms: Vec<String>,
    pub choose_defined: Vec<String>,
    pub eval_checks: Vec<EvalCheck>,
}

/// A safety-fragment `forall_var x_1: T_1, ... { F }` temporal property.
///
/// Predicates use `s_cur` / `s_next` for visible states and each binder's `pre_var` / `post_var`
/// for the hidden variable values at current and next steps.
#[derive(Debug, Clone)]
pub struct ForallVarProp {
    pub name: String,
    pub span: Span,
    pub binders: Vec<ForallVarBinder>,
    /// Initial-state safety predicates over `(s_cur, pre_vars)` (excludes `inv_preds`).
    pub init_preds: Vec<NamedPred>,
    /// State invariants `always(Inv(s, x))` over `(s_cur, pre_vars)`.
    pub inv_preds: Vec<NamedPred>,
    /// Step predicates `always(Step(s, s', x, x'))` over `(s_cur, s_next, pre_vars, post_vars)`.
    pub step_preds: Vec<NamedPred>,
}

/// One concrete tuple element in the finite Cartesian product domain of an `ExistsVarProp`.
#[derive(Debug, Clone)]
pub struct ExistsVarElem {
    /// Concrete SMT expressions for each hidden binder `0..m`.
    pub vals: Vec<String>,
    /// Constant domain membership guard (usually `"true"`).
    pub guard: String,
}

/// A finite-domain safety-fragment `exists_var x_1: T_1, ... { F }` temporal property,
/// encoded for exact quantifier-free belief-set propagation in `check_symbolic` (BMC).
///
/// Always refused in unbounded `prove` (returns clean `EncodeError`).
#[derive(Debug, Clone)]
pub struct ExistsVarProp {
    pub name: String,
    pub span: Span,
    /// Placeholder variable names and SMT sorts for each hidden binder `(pre_var, post_var, sort)`.
    pub binders: Vec<(String, String, String)>,
    /// Concrete enumerated product elements `0..K` (`K <= MAX_EXISTS_VAR_DOMAIN`).
    pub elems: Vec<ExistsVarElem>,
    /// Extra skolems/axioms from evaluating constant `Domain::Set(...)` elements, if any.
    pub dom_skolems: Vec<Skolem>,
    pub dom_axioms: Vec<String>,
    /// `Init(s_cur, pre) /\ Inv(s_cur, pre)`. If `init_fn` is `Some(f)`, it is defined in
    /// `preamble` as `(define-fun f ((s_cur State) (pre_0 T0) ...) Bool ...)`.
    pub init_pred: NamedPred,
    pub init_fn: Option<String>,
    /// `Step(s_cur, s_next, pre, post) /\ Inv(s_next, post)`. If `step_fn` is `Some(f)`, it is
    /// defined in `preamble` as
    /// `(define-fun f ((s_cur State) (s_next State) (pre_0 T0) ... (post_0 T0) ...) Bool ...)`.
    pub step_pred: NamedPred,
    pub step_fn: Option<String>,
}

/// A compiled SMT-LIB2 representation of a `Program`, ready for `prove` or `check_symbolic`.
pub struct Encoded<'p> {
    pub program: &'p Program,
    /// Preamble declaring sorts, datatypes, helper functions, constants, and `TypeOK`.
    pub preamble: String,
    /// The `State` struct's type, which every action reads and writes.
    pub state_ty: Ty,
    /// SMT sort of the `State` struct.
    pub state_sort: String,
    /// Constant integer values known statically (used for small finite `.len()`).
    pub const_ints: FxHashMap<ConstId, i64>,
    /// Well-definedness and type-range checks on bound constants.
    pub const_checks: Vec<ConstCheck>,
    /// Assumptions as SMT Bool formulas: `(name, smt)`.
    pub assumptions: Vec<(String, String)>,
    /// `TypeOK` formula on a state variable `s` (`typeok_state s`).
    pub state_typeok: bool,
    /// Per-field `TypeOK` predicates for `State` fields that have `Range` constraints:
    /// `(field_index, field_name, typeok_fn_name)`.
    pub state_field_typeoks: Vec<(usize, String, String)>,
    /// Candidate total-map domain invariants for `State` fields of type `Map<K, V>`:
    /// `(field_index, field_name, smt_fn_name)` where `(smt_fn_name s)` asserts totality.
    pub total_map_candidates: Vec<(usize, String, String)>,
    /// Initial-state branches (taking no `self` parameter).
    pub init_branches: Vec<Branch>,
    /// Next-state branches parameterized over state variable `s_cur`.
    pub next_branches: Vec<Branch>,
    /// Model invariants (and `always(state)` safety parts of `properties`).
    pub invariants: Vec<NamedPred>,
    /// Whole predicates declared in `model.inductive` that are not already in `model.invariants`,
    /// checked as reachable state invariants by `--symbolic`.
    pub inductive_invariants: Vec<NamedPred>,
    /// Initial-state safety parts of `properties`.
    pub initial_props: Vec<NamedPred>,
    /// Step properties (and `always(step)` safety parts of `properties`).
    pub step_properties: Vec<NamedPred>,
    /// Safety-fragment `guarantees(F, G)` temporal properties (RFD0027).
    pub guarantees_props: Vec<GuaranteesProp>,
    /// Safety-fragment `forall_var` temporal properties (RFD0027).
    pub forall_var_props: Vec<ForallVarProp>,
    /// Finite-domain safety-fragment `exists_var` temporal properties (RFD0027; BMC only).
    pub exists_var_props: Vec<ExistsVarProp>,
    /// Inductive invariant conjuncts (when `model.inductive` is set, or split from `invariants`).
    pub inductive: Vec<NamedPred>,
    /// State constraints (`constraints = [...]`), enforced during `--symbolic` exploration.
    pub constraints: Vec<NamedPred>,
    /// Step constraints (`step_constraints = [...]`), enforced during `--symbolic` exploration.
    pub step_constraints: Vec<NamedPred>,
    /// Canonical representative `Ty` for each `Ty` after erasing `Range { .. }` to `Int`, so
    /// structurally identical SMT sorts share one `Tup_*` / `Opt_*` datatype.
    pub canonical_tys: Vec<Ty>,
    /// Indices of `TypeDefKind::Abstract` types (`(declare-sort T_{id} 0)` in `preamble`).
    pub abstract_sorts: Vec<usize>,
}

impl Encoded<'_> {
    pub(crate) fn sort(&self, ty: spock_ir::Ty) -> String {
        match &self.program.tys[ty.index()] {
            spock_ir::Type::BitVec(bv) => format!("(_ BitVec {})", bv.width.bits()),
            spock_ir::Type::Bool => "Bool".to_owned(),
            spock_ir::Type::Int
            | spock_ir::Type::Nat
            | spock_ir::Type::Range { .. }
            | spock_ir::Type::Char => "Int".to_owned(),
            spock_ir::Type::String => "String".to_owned(),
            spock_ir::Type::Float(ft) => smt_float_sort(*ft).to_owned(),
            spock_ir::Type::Rational => "Real".to_owned(),
            spock_ir::Type::Def(id) => format!("T_{}", id.0),
            spock_ir::Type::Tuple(_) => format!("Tup_{}", self.canonical_tys[ty.index()].0),
            spock_ir::Type::Set(elem) => format!("(Array {} Bool)", self.sort(*elem)),
            spock_ir::Type::Map(k, v) => {
                format!("(Array {} Opt_{})", self.sort(*k), self.canonical_tys[v.index()].0)
            }
            spock_ir::Type::Seq(elem) => format!("(Seq {})", self.sort(*elem)),
        }
    }

    /// Emits `var == next` for a `State` transition, using direct per-field equalities when
    /// available (no `mk_T_...` constructor term at all) to avoid Z3 5.4.1's wrong-`unsat` bug
    /// on disjunctive constructor equalities over arrays of abstract sorts.
    pub(crate) fn branch_state_eq(
        &self,
        var: &str,
        next: &str,
        next_fields: Option<&[String]>,
    ) -> String {
        let id = self.program.state;
        if !self.abstract_sorts.is_empty()
            && let Some(fields) = next_fields
            && !fields.is_empty()
            && !fields.iter().any(|f| f.contains("(lambda "))
        {
            let eqs: Vec<String> = fields
                .iter()
                .enumerate()
                .map(|(i, f)| format!("(= (T_{}_f{i} {var}) {f})", id.0))
                .collect();
            return smt_and(&eqs);
        }
        format!("(= {var} {next})")
    }

    /// True when the model leaves any type or constant abstract (unbound).
    pub(crate) fn has_abstract_model(&self) -> bool {
        !self.abstract_sorts.is_empty() || self.program.consts.iter().any(|c| c.value.is_none())
    }

    /// Computes a sound Herbrand-style finite cardinality bound `Some(B)` for cross-checking Z3
    /// `unsat` answers on abstract-sort queries (`declare-sort T_i 0`), or `None` when no finite
    /// small-model bound exists (e.g., functions/maps/sequences returning `T_i`, or `forall`-over-
    /// `exists` quantifier alternations).
    ///
    /// Parses the SMT-LIB2 commands directly rather than scanning raw text:
    /// - Counts every `T_i` position inside every `declare-const` / nullary `declare-fun`
    ///   recursively through structs (`State`), tuples, options, and variants.
    /// - Marks any non-nullary `declare-fun` returning `T_i`, any `(Array _ V)` where `V`
    ///   contains `T_i`, and any recursive/sequence type containing `T_i` as unbounded (`None`).
    /// - Walks assertions with polarity to count every existential binder (positive `exists`,
    ///   negated `forall`) and array disequality, marking any `forall-exists` alternation as
    ///   unbounded (`None`).
    pub(crate) fn abstract_crosscheck_bound(&self, smt: &str) -> Option<usize> {
        let sexps = parse_all_sexps(smt)?;
        let mut max_bound = 2usize;
        for &id in &self.abstract_sorts {
            let b = compute_sort_herbrand_bound(self.program, id, &sexps)?;
            max_bound = max_bound.max(b);
        }
        Some(max_bound)
    }

    /// Replaces every `(declare-sort T_{id} 0)` in `smt` with a concrete `card`-element datatype
    /// `(declare-datatypes ((T_{id} 0)) (((T_{id}_a0)...)))` for small-model soundness
    /// cross-checking of `unsat` results on abstract sorts.
    pub(crate) fn instantiate_abstract(&self, smt: &str, card: usize) -> String {
        let mut out = smt.to_owned();
        for &id in &self.abstract_sorts {
            let needle = format!("(declare-sort T_{id} 0)");
            let mut ctors = Source::default();
            for a in 0..card {
                write!(ctors, "(T_{id}_a{a})");
            }
            let repl = format!("(declare-datatypes ((T_{id} 0)) (({ctors})))");
            out = out.replace(&needle, &repl);
        }
        out
    }
}

/// Encodes `program` into typed SMT-LIB2 targeting `solver` (for symbolic checking).
///
/// When targeting `cvc5`, avoids Z3-only extensions (`(_ map ...)` and `(lambda ...)`) by
/// emitting standard SMT-LIB2 Skolem arrays with pointwise `forall` axioms.
pub fn encode_for(program: &Program, solver: crate::Solver) -> Result<Encoded<'_>, EncodeError> {
    encode_for_mode(program, solver, EncodeMode::Symbolic)
}

/// Encodes `program` into typed SMT-LIB2 targeting `solver` in the specified `mode`.
pub(crate) fn encode_for_mode(
    program: &Program,
    solver: crate::Solver,
    mode: EncodeMode,
) -> Result<Encoded<'_>, EncodeError> {
    probability_eligibility(program)?;
    let enc = Encoder::new(program, matches!(solver, crate::Solver::Cvc5), mode);
    enc.run()
}

const RANDOM_UNSUPPORTED: &str =
    "SMT does not support random models or qualitative probability properties";

pub(crate) fn probability_eligibility(program: &Program) -> Result<(), EncodeError> {
    let reason = match program.probability_model() {
        Ok(false) => return Ok(()),
        Ok(true) => RANDOM_UNSUPPORTED.to_owned(),
        Err(message) => message,
    };
    let message = if program.model.properties.is_empty() {
        reason
    } else {
        let names = program.model.properties.iter().map(|p| p.name.as_str()).collect::<Vec<_>>();
        format!("{reason}; unchecked properties: {}", names.join(", "))
    };
    Err(EncodeError::new(message, Some(program.model.span)))
}

struct Encoder<'p> {
    p: &'p Program,
    standard_smt: bool,
    mode: EncodeMode,
    preamble: Source,
    const_ints: FxHashMap<ConstId, i64>,
    canonical_tys: Vec<Ty>,
    opt_tys: FxHashSet<Ty>,
    tuple_tys: FxHashSet<Ty>,
    needs_typeok: FxHashMap<Ty, bool>,
    fn_defined: FxHashSet<FnId>,
    const_checks: Vec<ConstCheck>,
    fresh_id: u32,
}

#[derive(Debug, Clone, Copy)]
enum SetBinOp {
    Union,
    Intersect,
    Diff,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum DtNode {
    Def(TypeId),
    Tuple(Ty),
    Opt(Ty),
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum ErasedTy {
    Bool,
    Int,
    String,
    BitVec(spock_ir::bitvec::IntWidth),
    Float(spock_ir::float::FloatType),
    Rational,
    Def(TypeId),
    Set(Box<ErasedTy>),
    Map(Box<ErasedTy>, Box<ErasedTy>),
    Seq(Box<ErasedTy>),
    Tuple(Vec<ErasedTy>),
}

fn erase_ty(p: &Program, ty: Ty) -> ErasedTy {
    match &p.tys[ty.index()] {
        Type::BitVec(bv) => ErasedTy::BitVec(bv.width),
        Type::Bool => ErasedTy::Bool,
        Type::Int | Type::Nat | Type::Range { .. } | Type::Char => ErasedTy::Int,
        Type::String => ErasedTy::String,
        Type::Float(ft) => ErasedTy::Float(*ft),
        Type::Rational => ErasedTy::Rational,
        Type::Def(id) => ErasedTy::Def(*id),
        Type::Set(e) => ErasedTy::Set(Box::new(erase_ty(p, *e))),
        Type::Map(k, v) => ErasedTy::Map(Box::new(erase_ty(p, *k)), Box::new(erase_ty(p, *v))),
        Type::Seq(e) => ErasedTy::Seq(Box::new(erase_ty(p, *e))),
        Type::Tuple(es) => ErasedTy::Tuple(es.iter().map(|&e| erase_ty(p, e)).collect()),
    }
}

fn compute_canonical_tys(p: &Program) -> Vec<Ty> {
    let mut seen: FxHashMap<ErasedTy, Ty> = FxHashMap::default();
    let mut out = Vec::with_capacity(p.tys.len());
    for i in 0..p.tys.len() {
        let ty = Ty(i as u32);
        let key = erase_ty(p, ty);
        let canon = *seen.entry(key).or_insert(ty);
        out.push(canon);
    }
    out
}

impl<'p> Encoder<'p> {
    fn new(p: &'p Program, standard_smt: bool, mode: EncodeMode) -> Self {
        let canonical_tys = compute_canonical_tys(p);
        Encoder {
            p,
            standard_smt,
            mode,
            preamble: Source::default(),
            const_ints: FxHashMap::default(),
            canonical_tys,
            opt_tys: FxHashSet::default(),
            tuple_tys: FxHashSet::default(),
            needs_typeok: FxHashMap::default(),
            fn_defined: FxHashSet::default(),
            const_checks: Vec::new(),
            fresh_id: 0,
        }
    }

    fn canon(&self, ty: Ty) -> Ty {
        self.canonical_tys[ty.index()]
    }

    fn fresh(&mut self, prefix: &str) -> String {
        let id = self.fresh_id;
        self.fresh_id += 1;
        format!("__{prefix}_{id}")
    }

    fn run(mut self) -> Result<Encoded<'p>, EncodeError> {
        if self.p.tys.iter().any(|t| matches!(t, Type::Float(spock_ir::float::FloatType::F8))) {
            return Err(EncodeError::new(
                "SMT does not support f8 (OCP E4M3FN) yet; use f16, f32, or f64",
                None,
            ));
        }
        self.preamble.push_str("(set-logic ALL)\n");
        // Helper for Rust-semantics truncating division & remainder (toward zero).
        self.preamble.push_str(
            "(define-fun spock_div ((a Int) (b Int)) Int\n\
               (ite (>= a 0) (div a b)\n\
                 (ite (= (mod a b) 0) (div a b)\n\
                   (+ (div a b) (ite (> b 0) 1 (- 1))))))\n\
             (define-fun spock_rem ((a Int) (b Int)) Int\n\
               (- a (* b (spock_div a b))))\n",
        );

        // Collect all canonical Option wrappers (for Map values) and Tuple types used anywhere.
        for i in 0..self.p.tys.len() {
            match self.p.tys[i] {
                Type::Map(_, v) => {
                    self.opt_tys.insert(self.canon(v));
                }
                Type::Tuple(_) => {
                    self.tuple_tys.insert(self.canon(Ty(i as u32)));
                }
                _ => {}
            }
        }

        // Emit atom sorts / enums first, then topologically sorted datatypes.
        self.emit_atom_types()?;
        self.emit_datatypes()?;

        // Compute static constant integers and TypeOK flags before emitting constants so
        // constant comprehensions like `{ n for n: Node }` see `typeok_*`.
        self.eval_const_ints();
        self.compute_needs_typeok();

        // Declare all constant symbols, emit TypeOK predicates referencing range bounds,
        // then assert each constant's defining value.
        self.declare_consts();
        self.emit_typeok_fns()?;
        self.define_consts()?;

        // Emit non-recursive pure functions that don't require extra Skolem axioms.
        self.emit_functions()?;

        let state_ty = self.state_ty()?;
        let state_sort = self.sort(state_ty);
        let state_typeok = self.ty_needs_typeok(state_ty);

        // Emit candidate total-map domain predicates on `State` fields.
        let total_map_candidates = self.emit_total_map_candidates(&state_sort);

        // Encode assumptions.
        let mut assumptions = Vec::new();
        for &fid in &self.p.model.assumptions {
            let f = &self.p.fns[fid.index()];
            let mut ctx = ExprCtx::new(&mut self, &f.locals, FxHashMap::default());
            let smt = ctx.expr(&f.body)?;
            let skolems = ctx.skolems;
            let axioms = ctx.axioms;
            let eval_checks = ctx.eval_checks;
            let choose_defined = ctx.choose_defined;
            for sk in &skolems {
                sk.declare(&mut self.preamble);
            }
            for ax in axioms {
                writeln!(self.preamble, "(assert {ax})");
            }
            let preamble_end = self.preamble.len();
            for ev in eval_checks {
                self.const_checks.push(ConstCheck {
                    name: f.name.clone(),
                    message: format!("evaluating {}: {}", f.name, ev.reason),
                    smt: ev.smt,
                    span: ev.span.unwrap_or(f.span),
                    preamble_end,
                    uncertain_order: ev.uncertain_order,
                });
            }
            for smt_cd in choose_defined {
                self.const_checks.push(ConstCheck {
                    name: f.name.clone(),
                    message: format!(
                        "evaluating {}: choose found no element for which its condition holds",
                        f.name
                    ),
                    smt: smt_cd,
                    span: f.span,
                    preamble_end,
                    uncertain_order: false,
                });
            }
            assumptions.push((f.name.clone(), smt));
        }

        // Expand `init` and `next` into symbolic branch transitions.
        let init_branches = self.expand_action(self.p.model.init, &[], "init")?;
        let next_branches = self.expand_action(self.p.model.next, &["s_cur".to_owned()], "step")?;

        // Encode invariants, step properties, and safety parts of temporal properties.
        let mut invariants = Vec::new();
        for &fid in &self.p.model.invariants {
            let f = &self.p.fns[fid.index()];
            invariants.push(self.encode_state_pred(&f.name, fid, "s_cur")?);
        }
        let mut inductive_invariants = Vec::new();
        for &fid in &self.p.model.inductive {
            if !self.p.model.invariants.contains(&fid) {
                let f = &self.p.fns[fid.index()];
                inductive_invariants.push(self.encode_state_pred(&f.name, fid, "s_cur")?);
            }
        }
        let mut step_properties = Vec::new();
        for &fid in &self.p.model.step_properties {
            let f = &self.p.fns[fid.index()];
            step_properties.push(self.encode_step_pred(&f.name, fid, "s_cur", "s_next")?);
        }
        let mut initial_props = Vec::new();
        let mut guarantees_props = Vec::new();
        let mut forall_var_props = Vec::new();
        let mut exists_var_props = Vec::new();
        self.extract_temporal_safety(
            &state_sort,
            &mut initial_props,
            &mut invariants,
            &mut step_properties,
            &mut guarantees_props,
            &mut forall_var_props,
            &mut exists_var_props,
        )?;

        // Encode constraints and step_constraints for `--symbolic`.
        let mut constraints = Vec::new();
        for &fid in &self.p.model.constraints {
            let f = &self.p.fns[fid.index()];
            constraints.push(self.encode_state_pred(&f.name, fid, "s_cur")?);
        }
        let mut step_constraints = Vec::new();
        for &fid in &self.p.model.step_constraints {
            let f = &self.p.fns[fid.index()];
            step_constraints.push(self.encode_step_pred(&f.name, fid, "s_cur", "s_next")?);
        }

        // Inductive conjuncts: prefer `model.inductive` when specified, otherwise fall back to
        // `model.invariants` (splitting top-level `&&` of each predicate for fine-grained CTIs).
        let mut inductive = Vec::new();
        let ind_fns = if self.p.model.inductive.is_empty() {
            &self.p.model.invariants
        } else {
            &self.p.model.inductive
        };
        for &fid in ind_fns {
            self.split_inductive_fn(fid, &mut inductive)?;
        }

        let mut state_field_typeoks = Vec::new();
        if let TypeDefKind::Struct(fields) = &self.p.types[self.p.state.index()].kind {
            for (fi, f) in fields.iter().enumerate() {
                if self.ty_needs_typeok(f.ty) {
                    state_field_typeoks.push((fi, f.name.clone(), format!("typeok_{}", f.ty.0)));
                }
            }
        }

        let abstract_sorts: Vec<usize> = self
            .p
            .types
            .iter()
            .enumerate()
            .filter_map(|(i, def)| matches!(def.kind, TypeDefKind::Abstract).then_some(i))
            .collect();

        Ok(Encoded {
            program: self.p,
            preamble: self.preamble.into_string(),
            state_ty,
            state_sort,
            const_ints: self.const_ints,
            const_checks: self.const_checks,
            assumptions,
            state_typeok,
            state_field_typeoks,
            total_map_candidates,
            init_branches,
            next_branches,
            invariants,
            inductive_invariants,
            initial_props,
            step_properties,
            guarantees_props,
            forall_var_props,
            exists_var_props,
            inductive,
            constraints,
            step_constraints,
            canonical_tys: self.canonical_tys,
            abstract_sorts,
        })
    }

    fn state_ty(&self) -> Result<Ty, EncodeError> {
        self.p
            .tys
            .iter()
            .position(|t| *t == Type::Def(self.p.state))
            .map(|i| Ty(i as u32))
            .ok_or_else(|| {
                EncodeError::new("the model's state type is never used", Some(self.p.model.span))
            })
    }

    pub(crate) fn sort(&self, ty: Ty) -> String {
        match &self.p.tys[ty.index()] {
            Type::BitVec(bv) => format!("(_ BitVec {})", bv.width.bits()),
            Type::Bool => "Bool".to_owned(),
            Type::Int | Type::Nat | Type::Range { .. } | Type::Char => "Int".to_owned(),
            Type::String => "String".to_owned(),
            Type::Float(ft) => smt_float_sort(*ft).to_owned(),
            Type::Rational => "Real".to_owned(),
            Type::Def(id) => format!("T_{}", id.0),
            Type::Set(elem) => format!("(Array {} Bool)", self.sort(*elem)),
            Type::Map(k, v) => format!("(Array {} Opt_{})", self.sort(*k), self.canon(*v).0),
            Type::Seq(elem) => format!("(Seq {})", self.sort(*elem)),
            Type::Tuple(_) => format!("Tup_{}", self.canon(ty).0),
        }
    }

    fn emit_atom_types(&mut self) -> Result<(), EncodeError> {
        for (i, def) in self.p.types.iter().enumerate() {
            match &def.kind {
                TypeDefKind::Atoms(names) => {
                    if names.is_empty() {
                        return Err(EncodeError::new(
                            format!("atom type `{}` has no atoms", def.name),
                            Some(def.span),
                        ));
                    }
                    write!(self.preamble, "(declare-datatypes ((T_{i} 0)) ((");
                    for a in 0..names.len() {
                        write!(self.preamble, "(T_{i}_a{a})");
                    }
                    writeln!(self.preamble, ")))\n");
                }
                TypeDefKind::Abstract => {
                    writeln!(self.preamble, "(declare-sort T_{i} 0)\n");
                }
                TypeDefKind::Struct(_) | TypeDefKind::Variant(_) => {}
            }
        }
        Ok(())
    }

    fn emit_datatypes(&mut self) -> Result<(), EncodeError> {
        let mut nodes = Vec::new();
        for (i, def) in self.p.types.iter().enumerate() {
            if matches!(def.kind, TypeDefKind::Struct(_) | TypeDefKind::Variant(_)) {
                nodes.push(DtNode::Def(TypeId(i as u32)));
            }
        }
        let mut tuple_list: Vec<Ty> = self.tuple_tys.iter().copied().collect();
        tuple_list.sort();
        for ty in tuple_list {
            nodes.push(DtNode::Tuple(ty));
        }
        let mut opt_list: Vec<Ty> = self.opt_tys.iter().copied().collect();
        opt_list.sort();
        for ty in opt_list {
            nodes.push(DtNode::Opt(ty));
        }
        if nodes.is_empty() {
            return Ok(());
        }

        // Tarjan SCC in reverse topological order (dependencies emitted first).
        let deps = |node: DtNode| -> Vec<DtNode> {
            let mut out = Vec::new();
            let mut add_ty = |ty: Ty| self.collect_dt_deps(ty, &mut out);
            match node {
                DtNode::Def(id) => match &self.p.types[id.index()].kind {
                    TypeDefKind::Struct(fields) => {
                        for f in fields {
                            add_ty(f.ty);
                        }
                    }
                    TypeDefKind::Variant(ctors) => {
                        for c in ctors {
                            for f in &c.fields {
                                add_ty(f.ty);
                            }
                        }
                    }
                    TypeDefKind::Atoms(_) | TypeDefKind::Abstract => {}
                },
                DtNode::Tuple(ty) => {
                    if let Type::Tuple(elems) = &self.p.tys[ty.index()] {
                        for &e in elems {
                            add_ty(e);
                        }
                    }
                }
                DtNode::Opt(v) => add_ty(v),
            }
            out
        };

        let mut index = 0u32;
        let mut indices: FxHashMap<DtNode, u32> = FxHashMap::default();
        let mut lowlink: FxHashMap<DtNode, u32> = FxHashMap::default();
        let mut on_stack: FxHashSet<DtNode> = FxHashSet::default();
        let mut stack = Vec::new();
        let mut sccs: Vec<Vec<DtNode>> = Vec::new();

        #[allow(clippy::too_many_arguments)]
        fn strongconnect(
            v: DtNode,
            deps: &dyn Fn(DtNode) -> Vec<DtNode>,
            index: &mut u32,
            indices: &mut FxHashMap<DtNode, u32>,
            lowlink: &mut FxHashMap<DtNode, u32>,
            on_stack: &mut FxHashSet<DtNode>,
            stack: &mut Vec<DtNode>,
            sccs: &mut Vec<Vec<DtNode>>,
        ) {
            let v_index = *index;
            let mut lowest = v_index;
            indices.insert(v, v_index);
            *index += 1;
            stack.push(v);
            on_stack.insert(v);
            for w in deps(v) {
                if !indices.contains_key(&w) {
                    strongconnect(w, deps, index, indices, lowlink, on_stack, stack, sccs);
                    lowest = lowest.min(lowlink[&w]);
                } else if on_stack.contains(&w) {
                    lowest = lowest.min(indices[&w]);
                }
            }
            lowlink.insert(v, lowest);
            if lowest == v_index {
                let mut scc = Vec::new();
                while let Some(w) = stack.pop() {
                    on_stack.remove(&w);
                    scc.push(w);
                    if w == v {
                        break;
                    }
                }
                sccs.push(scc);
            }
        }

        for &n in &nodes {
            if !indices.contains_key(&n) {
                strongconnect(
                    n,
                    &deps,
                    &mut index,
                    &mut indices,
                    &mut lowlink,
                    &mut on_stack,
                    &mut stack,
                    &mut sccs,
                );
            }
        }

        for scc in sccs {
            write!(self.preamble, "(declare-datatypes (");
            for &n in &scc {
                match n {
                    DtNode::Def(id) => write!(self.preamble, "(T_{} 0)", id.0),
                    DtNode::Tuple(ty) => write!(self.preamble, "(Tup_{} 0)", ty.0),
                    DtNode::Opt(v) => write!(self.preamble, "(Opt_{} 0)", v.0),
                }
            }
            write!(self.preamble, ") (");
            for &n in &scc {
                match n {
                    DtNode::Def(id) => match &self.p.types[id.index()].kind {
                        TypeDefKind::Struct(fields) => {
                            if fields.is_empty() {
                                write!(self.preamble, "((mk_T_{}))", id.0);
                            } else {
                                write!(self.preamble, "((mk_T_{}", id.0);
                                for (fi, f) in fields.iter().enumerate() {
                                    write!(
                                        self.preamble,
                                        " (T_{}_f{fi} {})",
                                        id.0,
                                        self.sort(f.ty)
                                    );
                                }
                                write!(self.preamble, "))");
                            }
                        }
                        TypeDefKind::Variant(ctors) => {
                            write!(self.preamble, "(");
                            for (ci, c) in ctors.iter().enumerate() {
                                if c.fields.is_empty() {
                                    write!(self.preamble, "(T_{}_c{ci})", id.0);
                                } else {
                                    write!(self.preamble, "(T_{}_c{ci}", id.0);
                                    for (fi, f) in c.fields.iter().enumerate() {
                                        write!(
                                            self.preamble,
                                            " (T_{}_c{ci}_f{fi} {})",
                                            id.0,
                                            self.sort(f.ty)
                                        );
                                    }
                                    write!(self.preamble, ")");
                                }
                            }
                            write!(self.preamble, ")");
                        }
                        TypeDefKind::Atoms(_) | TypeDefKind::Abstract => {}
                    },
                    DtNode::Tuple(ty) => {
                        let Type::Tuple(elems) = &self.p.tys[ty.index()] else { unreachable!() };
                        if elems.is_empty() {
                            write!(self.preamble, "((mk_Tup_{}))", ty.0);
                        } else {
                            write!(self.preamble, "((mk_Tup_{}", ty.0);
                            for (i, &e) in elems.iter().enumerate() {
                                write!(self.preamble, " (tup_{}_{i} {})", ty.0, self.sort(e));
                            }
                            write!(self.preamble, "))");
                        }
                    }
                    DtNode::Opt(v) => {
                        let vs = self.sort(v);
                        write!(
                            self.preamble,
                            "((OptNone_{0}) (OptSome_{0} (opt_val_{0} {vs})))",
                            v.0
                        );
                    }
                }
            }
            writeln!(self.preamble, "))");
        }
        Ok(())
    }

    fn collect_dt_deps(&self, ty: Ty, out: &mut Vec<DtNode>) {
        match &self.p.tys[ty.index()] {
            Type::BitVec(_) => {}
            Type::Bool
            | Type::Int
            | Type::Nat
            | Type::Range { .. }
            | Type::Float(_)
            | Type::Rational
            | Type::Char
            | Type::String => {}
            Type::Def(id) => {
                if matches!(
                    self.p.types[id.index()].kind,
                    TypeDefKind::Struct(_) | TypeDefKind::Variant(_)
                ) {
                    out.push(DtNode::Def(*id));
                }
            }
            Type::Set(e) | Type::Seq(e) => self.collect_dt_deps(*e, out),
            Type::Map(k, v) => {
                self.collect_dt_deps(*k, out);
                out.push(DtNode::Opt(self.canon(*v)));
            }
            Type::Tuple(_) => out.push(DtNode::Tuple(self.canon(ty))),
        }
    }

    fn eval_const_ints(&mut self) {
        for (i, c) in self.p.consts.iter().enumerate() {
            if let Some(value) = &c.value
                && let Some(n) = self.eval_int_expr(value)
            {
                self.const_ints.insert(ConstId(i as u32), n);
            }
        }
    }

    fn eval_int_expr(&self, e: &Expr) -> Option<i64> {
        match &e.kind {
            ExprKind::Int(n) => Some(*n),
            ExprKind::Const(id) => self.const_ints.get(id).copied(),
            ExprKind::Unary(UnOp::Neg, inner) => self.eval_int_expr(inner)?.checked_neg(),
            ExprKind::Binary(op, a, b) => {
                let (a, b) = (self.eval_int_expr(a)?, self.eval_int_expr(b)?);
                match op {
                    BinOp::Add => a.checked_add(b),
                    BinOp::Sub => a.checked_sub(b),
                    BinOp::Mul => a.checked_mul(b),
                    BinOp::Div if b != 0 => a.checked_div(b),
                    BinOp::Rem if b != 0 => a.checked_rem(b),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn declare_consts(&mut self) {
        for i in 0..self.p.consts.len() {
            let sort = self.sort(self.p.consts[i].ty);
            writeln!(self.preamble, "(declare-const c_{i} {sort})");
        }
    }

    fn define_consts(&mut self) -> Result<(), EncodeError> {
        for i in 0..self.p.consts.len() {
            let c = &self.p.consts[i];
            if let Some(value) = &c.value {
                let mut ctx = ExprCtx::new(self, &c.locals, FxHashMap::default());
                ctx.eval_mode = if expr_uses_unbound_const(ctx.enc.p, value) {
                    EvalCheckMode::ConstAbstract
                } else {
                    EvalCheckMode::ConstConcrete
                };
                let val = ctx.expr(value)?;
                let skolems = ctx.skolems;
                let axioms = ctx.axioms;
                let choose_defined = ctx.choose_defined;
                let eval_checks = ctx.eval_checks;
                for sk in &skolems {
                    sk.declare(&mut self.preamble);
                }
                for ax in axioms {
                    writeln!(self.preamble, "(assert {ax})");
                }
                writeln!(self.preamble, "(assert (= c_{i} {val}))");
                let preamble_end = self.preamble.len();
                for ev in eval_checks {
                    self.const_checks.push(ConstCheck {
                        name: c.name.clone(),
                        message: format!("evaluating the constant {}: {}", c.name, ev.reason),
                        smt: ev.smt,
                        span: c.span,
                        preamble_end,
                        uncertain_order: ev.uncertain_order,
                    });
                }
                for smt in choose_defined {
                    self.const_checks.push(ConstCheck {
                        name: c.name.clone(),
                        message: format!(
                            "evaluating the constant {}: choose found no element for which its condition holds",
                            c.name
                        ),
                        smt,
                        span: c.span,
                        preamble_end,
                        uncertain_order: false,
                    });
                }
                if self.ty_needs_typeok(c.ty) {
                    self.const_checks.push(ConstCheck {
                        name: c.name.clone(),
                        message: format!("the constant {} is outside its type", c.name),
                        smt: format!("(typeok_{} c_{i})", c.ty.0),
                        span: c.span,
                        preamble_end,
                        uncertain_order: false,
                    });
                }
            } else if self.ty_needs_typeok(c.ty) {
                writeln!(self.preamble, "(assert (typeok_{} c_{i}))", c.ty.0);
            }
        }
        Ok(())
    }

    fn compute_needs_typeok(&mut self) {
        // Fixpoint over all Ty so recursive types terminate cleanly.
        let n = self.p.tys.len();
        let mut flags = vec![false; n];
        loop {
            let mut changed = false;
            for i in 0..n {
                if flags[i] {
                    continue;
                }
                let need = match &self.p.tys[i] {
                    Type::Bool | Type::Int | Type::BitVec(_) | Type::Float(_) | Type::Rational => {
                        false
                    }
                    // A `Nat` has no upper bound here: only `0 <= x` (RFD0018).
                    // A `Char` is a Unicode scalar value (`0..=0x10FFFF` excluding surrogates).
                    // A `String` must exclude UTF-16 surrogate code points (`0xD800..=0xDFFF`)
                    // which SMT-LIB 2.6 string theory otherwise admits.
                    Type::Range { .. } | Type::Nat | Type::Char | Type::String => true,
                    Type::Set(e) | Type::Seq(e) => flags[e.index()],
                    Type::Map(k, v) => flags[k.index()] || flags[v.index()],
                    Type::Tuple(es) => es.iter().any(|e| flags[e.index()]),
                    Type::Def(id) => match &self.p.types[id.index()].kind {
                        TypeDefKind::Atoms(_) | TypeDefKind::Abstract => false,
                        TypeDefKind::Struct(fields) => fields.iter().any(|f| flags[f.ty.index()]),
                        TypeDefKind::Variant(ctors) => {
                            ctors.iter().any(|c| c.fields.iter().any(|f| flags[f.ty.index()]))
                        }
                    },
                };
                if need {
                    flags[i] = true;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        for (i, need) in flags.into_iter().enumerate() {
            self.needs_typeok.insert(Ty(i as u32), need);
        }
    }

    pub(crate) fn ty_needs_typeok(&self, ty: Ty) -> bool {
        self.needs_typeok.get(&ty).copied().unwrap_or(false)
    }

    fn emit_typeok_fns(&mut self) -> Result<(), EncodeError> {
        // Emit non-recursive TypeOK predicates in order; recursive TypeOK uses `define-fun-rec`.
        let n = self.p.tys.len();
        let mut emitted = vec![false; n];
        let mut visiting = vec![false; n];
        for i in 0..n {
            if self.ty_needs_typeok(Ty(i as u32)) {
                self.emit_typeok_ty(Ty(i as u32), &mut emitted, &mut visiting)?;
            }
        }
        Ok(())
    }

    fn emit_typeok_ty(
        &mut self,
        ty: Ty,
        emitted: &mut [bool],
        visiting: &mut [bool],
    ) -> Result<(), EncodeError> {
        if emitted[ty.index()] || !self.ty_needs_typeok(ty) {
            return Ok(());
        }
        if visiting[ty.index()] {
            return Err(EncodeError::new(
                "recursive types with range bounds are not supported in SMT yet",
                None,
            ));
        }
        visiting[ty.index()] = true;
        // Emit dependencies first.
        match &self.p.tys[ty.index()] {
            Type::Set(e) | Type::Seq(e) => self.emit_typeok_ty(*e, emitted, visiting)?,
            Type::Map(k, v) => {
                self.emit_typeok_ty(*k, emitted, visiting)?;
                self.emit_typeok_ty(*v, emitted, visiting)?;
            }
            Type::Tuple(es) => {
                for &e in es {
                    self.emit_typeok_ty(e, emitted, visiting)?;
                }
            }
            Type::Def(id) => match &self.p.types[id.index()].kind {
                TypeDefKind::Struct(fields) => {
                    for f in fields {
                        self.emit_typeok_ty(f.ty, emitted, visiting)?;
                    }
                }
                TypeDefKind::Variant(ctors) => {
                    for c in ctors {
                        for f in &c.fields {
                            self.emit_typeok_ty(f.ty, emitted, visiting)?;
                        }
                    }
                }
                TypeDefKind::Atoms(_) | TypeDefKind::Abstract => {}
            },
            Type::BitVec(_) => {}
            Type::Float(spock_ir::float::FloatType::F8) => {
                return Err(EncodeError::new(
                    "SMT does not support f8 (OCP E4M3FN) yet; use f16, f32, or f64",
                    None,
                ));
            }
            Type::Float(_) | Type::Rational => {}
            Type::Bool | Type::Int | Type::Nat | Type::Range { .. } | Type::Char | Type::String => {
            }
        }
        let sort = self.sort(ty);
        let body = self.typeok_expr(ty, "x");
        writeln!(self.preamble, "(define-fun typeok_{} ((x {sort})) Bool {body})", ty.0);
        visiting[ty.index()] = false;
        emitted[ty.index()] = true;
        Ok(())
    }

    fn typeok_expr(&self, ty: Ty, var: &str) -> String {
        match &self.p.tys[ty.index()] {
            Type::BitVec(_) => "true".to_owned(),
            Type::Bool | Type::Int | Type::Float(_) | Type::Rational => "true".to_owned(),
            Type::Nat => format!("(<= 0 {var})"),
            Type::Char => format!(
                "(and (<= 0 {var}) (<= {var} 1114111) (not (and (<= 55296 {var}) (<= {var} 57343))))"
            ),
            Type::String => format!(
                "(str.in_re {var} (re.* (re.union (re.range \"\\u{{0}}\" \"\\u{{d7ff}}\") (re.range \"\\u{{e000}}\" \"\\u{{2ffff}}\"))))"
            ),
            Type::Range { lo, hi } => format!("(and (<= c_{} {var}) (<= {var} c_{}))", lo.0, hi.0),
            Type::Set(e) => {
                if !self.ty_needs_typeok(*e) {
                    "true".to_owned()
                } else if !self.standard_smt
                    && let Some(elems) = self.domain_type_elements(*e, 16)
                {
                    // Exact quantifier-free finite-support encoding for Z3: `x` equals the
                    // array built from `const false` by preserving only its entries on `elems`.
                    // Skipped for cvc5 because `--arrays-exp` rejects write-chains connecting
                    // two different constant arrays.
                    let sort = self.sort(ty);
                    let mut acc = format!("((as const {sort}) false)");
                    for el in elems {
                        acc = format!("(store {acc} {el} (select {var} {el}))");
                    }
                    format!("(= {var} {acc})")
                } else {
                    let es = self.sort(*e);
                    format!("(forall ((__e {es})) (=> (select {var} __e) (typeok_{} __e)))", e.0)
                }
            }
            Type::Seq(e) => {
                if !self.ty_needs_typeok(*e) {
                    "true".to_owned()
                } else {
                    format!(
                        "(forall ((__i Int)) (=> (and (<= 0 __i) (< __i (seq.len {var}))) \
                         (typeok_{} (seq.nth {var} __i))))",
                        e.0
                    )
                }
            }
            Type::Map(k, v) => {
                let cv = self.canon(*v).0;
                let k_need = self.ty_needs_typeok(*k);
                let v_need = self.ty_needs_typeok(*v);
                if !k_need && !v_need {
                    return "true".to_owned();
                }
                let mut clauses = Vec::new();
                let finite_keys = self.domain_type_elements(*k, 16);
                if k_need {
                    if !self.standard_smt
                        && let Some(keys) = &finite_keys
                    {
                        let sort = self.sort(ty);
                        let mut acc = format!("((as const {sort}) OptNone_{cv})");
                        for key in keys {
                            acc = format!("(store {acc} {key} (select {var} {key}))");
                        }
                        clauses.push(format!("(= {var} {acc})"));
                    } else {
                        let ks = self.sort(*k);
                        clauses.push(format!(
                            "(forall ((__k {ks})) (=> ((_ is OptSome_{cv}) (select {var} __k)) (typeok_{} __k)))",
                            k.0
                        ));
                    }
                }
                if v_need {
                    if let Some(keys) = &finite_keys {
                        for key in keys {
                            clauses.push(format!(
                                "(=> ((_ is OptSome_{cv}) (select {var} {key})) (typeok_{} (opt_val_{cv} (select {var} {key}))))",
                                v.0
                            ));
                        }
                    } else {
                        let ks = self.sort(*k);
                        clauses.push(format!(
                            "(forall ((__k {ks})) (=> ((_ is OptSome_{cv}) (select {var} __k)) (typeok_{} (opt_val_{cv} (select {var} __k)))))",
                            v.0
                        ));
                    }
                }
                smt_and(&clauses)
            }
            Type::Tuple(es) => {
                let ct = self.canon(ty).0;
                let mut parts = Vec::new();
                for (i, &e) in es.iter().enumerate() {
                    if self.ty_needs_typeok(e) {
                        parts.push(format!("(typeok_{} (tup_{ct}_{i} {var}))", e.0));
                    }
                }
                smt_and(&parts)
            }
            Type::Def(id) => match &self.p.types[id.index()].kind {
                TypeDefKind::Atoms(_) | TypeDefKind::Abstract => "true".to_owned(),
                TypeDefKind::Struct(fields) => {
                    let mut parts = Vec::new();
                    for (fi, f) in fields.iter().enumerate() {
                        if self.ty_needs_typeok(f.ty) {
                            parts.push(format!("(typeok_{} (T_{}_f{fi} {var}))", f.ty.0, id.0));
                        }
                    }
                    smt_and(&parts)
                }
                TypeDefKind::Variant(ctors) => {
                    let mut parts = Vec::new();
                    for (ci, c) in ctors.iter().enumerate() {
                        let mut fparts = Vec::new();
                        for (fi, f) in c.fields.iter().enumerate() {
                            if self.ty_needs_typeok(f.ty) {
                                fparts.push(format!(
                                    "(typeok_{} (T_{}_c{ci}_f{fi} {var}))",
                                    f.ty.0, id.0
                                ));
                            }
                        }
                        if !fparts.is_empty() {
                            let rhs = smt_and(&fparts);
                            parts.push(format!("(=> ((_ is T_{}_c{ci}) {var}) {rhs})", id.0));
                        }
                    }
                    smt_and(&parts)
                }
            },
        }
    }

    fn emit_total_map_candidates(&mut self, state_sort: &str) -> Vec<(usize, String, String)> {
        let mut out = Vec::new();
        let TypeDefKind::Struct(fields) = &self.p.types[self.p.state.index()].kind else {
            return out;
        };
        for (fi, field) in fields.iter().enumerate() {
            if let Type::Map(k, v) = &self.p.tys[field.ty.index()] {
                let fn_name = format!("dom_f{fi}");
                let accessor = format!("(T_{}_f{fi} s)", self.p.state.0);
                let cv = self.canon(*v).0;
                let body = if !self.standard_smt
                    && let Some(keys) = self.domain_type_elements(*k, 16)
                {
                    let mut clauses = Vec::with_capacity(keys.len() + 1);
                    if self.ty_needs_typeok(*k) {
                        let sort = self.sort(field.ty);
                        let mut acc = format!("((as const {sort}) OptNone_{cv})");
                        for key in &keys {
                            acc = format!("(store {acc} {key} (select {accessor} {key}))");
                        }
                        clauses.push(format!("(= {accessor} {acc})"));
                    }
                    for key in &keys {
                        clauses.push(format!("((_ is OptSome_{cv}) (select {accessor} {key}))"));
                    }
                    smt_and(&clauses)
                } else {
                    let ks = self.sort(*k);
                    let in_k = if self.ty_needs_typeok(*k) {
                        format!("(typeok_{} __k)", k.0)
                    } else {
                        "true".to_owned()
                    };
                    format!(
                        "(forall ((__k {ks})) (= ((_ is OptSome_{cv}) (select {accessor} __k)) {in_k}))"
                    )
                };
                writeln!(self.preamble, "(define-fun {fn_name} ((s {state_sort})) Bool {body})");
                out.push((fi, field.name.clone(), fn_name));

                if let Type::Map(k2, v2) = &self.p.tys[v.index()] {
                    let fn2_name = format!("dom2_f{fi}");
                    let cv2 = self.canon(*v2).0;
                    let inner_body = if !self.standard_smt
                        && let Some(keys1) = self.domain_type_elements(*k, 16)
                        && let Some(keys2) = self.domain_type_elements(*k2, 16)
                        && keys1.len().saturating_mul(keys2.len()) <= 32
                    {
                        let mut clauses = Vec::with_capacity(keys1.len() * (keys2.len() + 1) + 1);
                        clauses.push(format!("(dom_f{fi} s)"));
                        let inner_sort = self.sort(*v);
                        for k1 in &keys1 {
                            let inner_acc = format!("(opt_val_{cv} (select {accessor} {k1}))");
                            if self.ty_needs_typeok(*k2) {
                                let mut acc = format!("((as const {inner_sort}) OptNone_{cv2})");
                                for key2 in &keys2 {
                                    acc =
                                        format!("(store {acc} {key2} (select {inner_acc} {key2}))");
                                }
                                clauses.push(format!("(= {inner_acc} {acc})"));
                            }
                            for key2 in &keys2 {
                                clauses.push(format!(
                                    "((_ is OptSome_{cv2}) (select {inner_acc} {key2}))"
                                ));
                            }
                        }
                        smt_and(&clauses)
                    } else {
                        let ks1 = self.sort(*k);
                        let ks2 = self.sort(*k2);
                        let in_k1 = if self.ty_needs_typeok(*k) {
                            format!("(typeok_{} __k1)", k.0)
                        } else {
                            "true".to_owned()
                        };
                        let in_k2 = if self.ty_needs_typeok(*k2) {
                            format!("(typeok_{} __k2)", k2.0)
                        } else {
                            "true".to_owned()
                        };
                        let inner_acc = format!("(opt_val_{cv} (select {accessor} __k1))");
                        let quant = format!(
                            "(forall ((__k1 {ks1}) (__k2 {ks2})) \
                             (=> {in_k1} (= ((_ is OptSome_{cv2}) (select {inner_acc} __k2)) {in_k2})))"
                        );
                        format!("(and (dom_f{fi} s) {quant})")
                    };
                    writeln!(
                        self.preamble,
                        "(define-fun {fn2_name} ((s {state_sort})) Bool {inner_body})"
                    );
                    out.push((fi, field.name.clone(), fn2_name));
                }
            }
        }
        out
    }

    fn emit_functions(&mut self) -> Result<(), EncodeError> {
        // Emit non-recursive functions that don't require extra Skolem axioms as `define-fun`,
        // in topological call order.
        let n = self.p.fns.len();
        let mut visited = vec![false; n];
        for i in 0..n {
            self.try_emit_fn(FnId(i as u32), &mut visited)?;
        }
        Ok(())
    }

    fn try_emit_fn(&mut self, fid: FnId, visited: &mut [bool]) -> Result<(), EncodeError> {
        if visited[fid.index()] {
            return Ok(());
        }
        visited[fid.index()] = true;
        let f = &self.p.fns[fid.index()];
        // An uninhabited defunctionalized `__apply_N` (whose only ctor is `__Empty`) has a
        // placeholder self-call for exhaustiveness. Emit it as an uninterpreted function so
        // unreachable arms (e.g. `Option<fn(...)>` always `None`) do not abort SMT proving.
        if f.recursive && is_uninhabited_apply_fn(self.p, f) {
            let param_sorts: Vec<String> =
                (0..f.params).map(|i| self.sort(f.locals[i as usize].ty)).collect();
            let ret_sort = self.sort(f.ret);
            writeln!(
                self.preamble,
                "(declare-fun fn_{} ({}) {ret_sort})",
                fid.0,
                param_sorts.join(" ")
            );
            self.fn_defined.insert(fid);
            return Ok(());
        }
        if f.recursive || expr_needs_skolem(&f.body) {
            return Ok(());
        }
        // Emit callees first.
        let mut callees = Vec::new();
        collect_callees(&f.body, &mut callees);
        for callee in callees {
            self.try_emit_fn(callee, visited)?;
        }
        let mut env = FxHashMap::default();
        let mut params = Source::default();
        for i in 0..f.params {
            let pname = format!("p_{i}");
            let psort = self.sort(f.locals[i as usize].ty);
            write!(params, "({pname} {psort}) ");
            env.insert(LocalId(i), pname);
        }
        let ret_sort = self.sort(f.ret);
        let mut ctx = ExprCtx::new(self, &f.locals, env);
        let body = match ctx.expr(&f.body) {
            Ok(b)
                if ctx.skolems.is_empty()
                    && ctx.axioms.is_empty()
                    && ctx.choose_defined.is_empty()
                    && ctx.eval_checks.is_empty() =>
            {
                b
            }
            _ => return Ok(()),
        };
        writeln!(self.preamble, "(define-fun fn_{} ({params}) {ret_sort} {body})", fid.0);
        self.fn_defined.insert(fid);
        Ok(())
    }

    fn encode_state_pred(
        &mut self,
        name: &str,
        fid: FnId,
        state_var: &str,
    ) -> Result<NamedPred, EncodeError> {
        if self.fn_defined.contains(&fid) {
            return Ok(NamedPred {
                name: name.to_owned(),
                smt: format!("(fn_{} {state_var})", fid.0),
                skolems: Vec::new(),
                axioms: Vec::new(),
                choose_defined: Vec::new(),
                eval_checks: Vec::new(),
            });
        }
        let f = &self.p.fns[fid.index()];
        let mut env = FxHashMap::default();
        env.insert(LocalId(0), state_var.to_owned());
        let mut tok = FxHashSet::default();
        tok.insert(LocalId(0));
        let mut ctx = ExprCtx::with_typeok(self, &f.locals, env, &tok, &FxHashMap::default());
        let smt = ctx.expr(&f.body)?;
        Ok(NamedPred {
            name: name.to_owned(),
            smt,
            skolems: ctx.skolems,
            axioms: ctx.axioms,
            choose_defined: ctx.choose_defined,
            eval_checks: ctx.eval_checks,
        })
    }

    fn encode_step_pred(
        &mut self,
        name: &str,
        fid: FnId,
        cur_var: &str,
        next_var: &str,
    ) -> Result<NamedPred, EncodeError> {
        if self.fn_defined.contains(&fid) {
            return Ok(NamedPred {
                name: name.to_owned(),
                smt: format!("(fn_{} {cur_var} {next_var})", fid.0),
                skolems: Vec::new(),
                axioms: Vec::new(),
                choose_defined: Vec::new(),
                eval_checks: Vec::new(),
            });
        }
        let f = &self.p.fns[fid.index()];
        let mut env = FxHashMap::default();
        env.insert(LocalId(0), cur_var.to_owned());
        env.insert(LocalId(1), next_var.to_owned());
        let mut tok = FxHashSet::default();
        tok.insert(LocalId(0));
        tok.insert(LocalId(1));
        let mut ctx = ExprCtx::with_typeok(self, &f.locals, env, &tok, &FxHashMap::default());
        let smt = ctx.expr(&f.body)?;
        Ok(NamedPred {
            name: name.to_owned(),
            smt,
            skolems: ctx.skolems,
            axioms: ctx.axioms,
            choose_defined: ctx.choose_defined,
            eval_checks: ctx.eval_checks,
        })
    }

    fn split_inductive_fn(
        &mut self,
        fid: FnId,
        out: &mut Vec<NamedPred>,
    ) -> Result<(), EncodeError> {
        let f = &self.p.fns[fid.index()];
        let mut parts = Vec::new();
        collect_conjuncts(&f.body, &mut parts);
        if parts.len() <= 1 {
            out.push(self.encode_state_pred(&f.name, fid, "s_cur")?);
            return Ok(());
        }
        let mut prior_conjuncts: Vec<String> = Vec::new();
        for (idx, part) in parts.into_iter().enumerate() {
            let mut env = FxHashMap::default();
            env.insert(LocalId(0), "s_cur".to_owned());
            let mut tok = FxHashSet::default();
            tok.insert(LocalId(0));
            let mut ctx = ExprCtx::with_typeok(self, &f.locals, env, &tok, &FxHashMap::default());
            for prev in &prior_conjuncts {
                ctx.scope.push(ScopeFrame::Guard(prev.clone()));
            }
            let smt = ctx.expr(part)?;
            if ctx.skolems.is_empty() {
                prior_conjuncts.push(smt.clone());
            }
            out.push(NamedPred {
                name: format!("{}#{}", f.name, idx + 1),
                smt,
                skolems: ctx.skolems,
                axioms: ctx.axioms,
                choose_defined: ctx.choose_defined,
                eval_checks: ctx.eval_checks,
            });
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn extract_temporal_safety(
        &mut self,
        state_sort: &str,
        initial: &mut Vec<NamedPred>,
        invariants: &mut Vec<NamedPred>,
        step_properties: &mut Vec<NamedPred>,
        guarantees_props: &mut Vec<GuaranteesProp>,
        forall_var_props: &mut Vec<ForallVarProp>,
        exists_var_props: &mut Vec<ExistsVarProp>,
    ) -> Result<(), EncodeError> {
        for prop in &self.p.model.properties {
            let mut stack = vec![(&prop.formula, Vec::<(LocalId, &Domain)>::new())];
            while let Some((t, binders)) = stack.pop() {
                match t {
                    Temporal::And(xs) => {
                        for x in xs.iter().rev() {
                            stack.push((x, binders.clone()));
                        }
                    }
                    Temporal::All(local, dom, inner) => {
                        let mut b = binders;
                        b.push((*local, dom));
                        stack.push((inner, b));
                    }
                    Temporal::State(fid, args) => {
                        let pred = self.encode_temporal_part(
                            &prop.name,
                            &prop.locals,
                            &binders,
                            *fid,
                            args,
                            "s_cur",
                            None,
                            false,
                        )?;
                        initial.push(pred);
                    }
                    Temporal::Always(inner) => match inner.as_ref() {
                        Temporal::State(fid, args) => {
                            let pred = self.encode_temporal_part(
                                &prop.name,
                                &prop.locals,
                                &binders,
                                *fid,
                                args,
                                "s_cur",
                                None,
                                false,
                            )?;
                            invariants.push(pred);
                        }
                        Temporal::Step(fid, args) => {
                            let pred = self.encode_temporal_part(
                                &prop.name,
                                &prop.locals,
                                &binders,
                                *fid,
                                args,
                                "s_cur",
                                Some("s_next"),
                                false,
                            )?;
                            step_properties.push(pred);
                        }
                        other if contains_extended_temporal(other) => {
                            return Err(EncodeError::new(
                                format!(
                                    "property {}: `guarantees`, `exists_var`, and `forall_var` cannot appear inside `always(...)` in SMT",
                                    prop.name
                                ),
                                Some(prop.span),
                            ));
                        }
                        _ => {}
                    },
                    // `!eventually(state)` is equivalent to `always(!state)` (pure safety).
                    Temporal::Not(inner) => {
                        if let Temporal::Eventually(ev_inner) = inner.as_ref()
                            && let Temporal::State(fid, args) = ev_inner.as_ref()
                        {
                            let pred = self.encode_temporal_part(
                                &prop.name,
                                &prop.locals,
                                &binders,
                                *fid,
                                args,
                                "s_cur",
                                None,
                                true,
                            )?;
                            invariants.push(pred);
                        } else if contains_extended_temporal(inner) {
                            return Err(EncodeError::new(
                                format!(
                                    "property {}: negated `guarantees`, `exists_var`, or `forall_var` is not supported in SMT",
                                    prop.name
                                ),
                                Some(prop.span),
                            ));
                        }
                    }
                    Temporal::Guarantees(lhs, rhs) => {
                        self.encode_guarantees_prop(prop, &binders, lhs, rhs, guarantees_props)?;
                    }
                    Temporal::ForallVar { .. } => {
                        let fv = self.encode_forall_var_prop(prop, &binders, t)?;
                        forall_var_props.push(fv);
                    }
                    Temporal::ExistsVar { .. } => {
                        if self.mode == EncodeMode::Prove {
                            return Err(EncodeError::new(
                                format!(
                                    "property {}: unbounded inductive proof (`prove`) does not support `exists_var`; use bounded symbolic checking (`check --symbolic`) or explicit model checking (`check`)",
                                    prop.name
                                ),
                                Some(prop.span),
                            ));
                        }
                        self.encode_exists_var_prop(
                            state_sort,
                            prop,
                            &binders,
                            t,
                            exists_var_props,
                        )?;
                    }
                    other if contains_extended_temporal(other) => {
                        return Err(EncodeError::new(
                            format!(
                                "property {}: `guarantees`, `exists_var`, and `forall_var` are only supported at top level (or under conjunction / `all`) in SMT",
                                prop.name
                            ),
                            Some(prop.span),
                        ));
                    }
                    _ => {}
                }
            }
        }
        Ok(())
    }

    fn encode_guarantees_prop(
        &mut self,
        prop: &'p spock_ir::Property,
        outer_binders: &[(LocalId, &Domain)],
        lhs: &'p Temporal,
        rhs: &'p Temporal,
        out: &mut Vec<GuaranteesProp>,
    ) -> Result<(), EncodeError> {
        if outer_binders.is_empty() {
            let env = self.decompose_safety_temporal(
                prop,
                lhs,
                &[],
                &FxHashMap::default(),
                &[],
                "`guarantees` assumption",
            )?;
            let sys = self.decompose_safety_temporal(
                prop,
                rhs,
                &[],
                &FxHashMap::default(),
                &[],
                "`guarantees` conclusion",
            )?;
            out.push(build_guarantees_prop(&prop.name, prop.span, env, sys));
            return Ok(());
        }

        // Expand finite outer rigid `all` binders into concrete `GuaranteesProp` instances.
        let prod = self.enumerate_rigid_binders(
            prop,
            outer_binders,
            MAX_EXISTS_VAR_DOMAIN,
            "`guarantees` under `all`",
        )?;
        for (ti, elem) in prod.elems.into_iter().enumerate() {
            let mut fixed = FxHashMap::default();
            for (&(lid, _), val) in outer_binders.iter().zip(elem.vals.iter()) {
                fixed.insert(lid, val.clone());
            }
            let env = self.decompose_safety_temporal(
                prop,
                lhs,
                &[],
                &fixed,
                &[],
                "`guarantees` assumption",
            )?;
            let sys = self.decompose_safety_temporal(
                prop,
                rhs,
                &[],
                &fixed,
                &[],
                "`guarantees` conclusion",
            )?;
            let mut g = build_guarantees_prop(&prop.name, prop.span, env, sys);
            if elem.guard != "true" {
                g.env_init.smt = smt_and(&[elem.guard.clone(), g.env_init.smt]);
                g.sys_init.smt = format!("(=> {} {})", elem.guard, g.sys_init.smt);
                g.sys_step.smt = format!("(=> {} {})", elem.guard, g.sys_step.smt);
            }
            if !prod.skolems.is_empty() || !prod.axioms.is_empty() {
                let tag = format!("_gr{ti}");
                for sk in &prod.skolems {
                    let mut sk_clone = sk.clone();
                    sk_clone.name = format!("{}{tag}", sk.name);
                    g.env_init.skolems.push(sk_clone.clone());
                    g.sys_init.skolems.push(sk_clone.clone());
                    g.sys_step.skolems.push(sk_clone);
                }
                for ax in &prod.axioms {
                    let mut a = ax.clone();
                    for sk in &prod.skolems {
                        a = crate::prove::replace_ident(&a, &sk.name, &format!("{}{tag}", sk.name));
                    }
                    g.env_init.axioms.push(a.clone());
                    g.sys_init.axioms.push(a.clone());
                    g.sys_step.axioms.push(a);
                }
                for sk in &prod.skolems {
                    let new_n = format!("{}{tag}", sk.name);
                    g.env_init.smt = crate::prove::replace_ident(&g.env_init.smt, &sk.name, &new_n);
                    g.env_inv.smt = crate::prove::replace_ident(&g.env_inv.smt, &sk.name, &new_n);
                    g.env_step.smt = crate::prove::replace_ident(&g.env_step.smt, &sk.name, &new_n);
                    g.sys_init.smt = crate::prove::replace_ident(&g.sys_init.smt, &sk.name, &new_n);
                    g.sys_inv.smt = crate::prove::replace_ident(&g.sys_inv.smt, &sk.name, &new_n);
                    g.sys_step.smt = crate::prove::replace_ident(&g.sys_step.smt, &sk.name, &new_n);
                }
            }
            out.push(g);
        }
        Ok(())
    }

    fn encode_forall_var_prop(
        &mut self,
        prop: &'p spock_ir::Property,
        outer_binders: &[(LocalId, &'p Domain)],
        mut cur: &'p Temporal,
    ) -> Result<ForallVarProp, EncodeError> {
        let mut binders = Vec::new();
        let mut tvars: Vec<TemporalVarSlot<'p>> = Vec::new();

        // Include outer rigid `all` binders as constant universal variables (`post_var == pre_var`).
        for &(lid, dom) in outer_binders {
            let idx = binders.len();
            let loc = &prop.locals[lid.index()];
            let pre_var = format!("__fv_r_{idx}");
            let sort = self.sort(loc.ty);
            let dom_pred = self.encode_domain_pred(&prop.locals, lid, dom, "__fv")?;
            binders.push(ForallVarBinder {
                name: loc.name.clone(),
                rigid: true,
                pre_var: pre_var.clone(),
                post_var: pre_var.clone(),
                sort,
                domain_pred: dom_pred.smt,
                skolems: dom_pred.skolems,
                axioms: dom_pred.axioms,
                choose_defined: dom_pred.choose_defined,
                eval_checks: dom_pred.eval_checks,
            });
            tvars.push(TemporalVarSlot { pre: lid, post: None, pre_var, post_var: None, dom });
        }

        // Peel consecutive `Temporal::ForallVar` binders.
        while let Temporal::ForallVar { pre, post, domain, body } = cur {
            let idx = binders.len();
            let loc = &prop.locals[pre.index()];
            let pre_var = format!("__fv_pre_{idx}");
            let post_var = format!("__fv_post_{idx}");
            let sort = self.sort(loc.ty);
            let dom_pred = self.encode_domain_pred(&prop.locals, *pre, domain, "__fv")?;
            binders.push(ForallVarBinder {
                name: loc.name.clone(),
                rigid: false,
                pre_var: pre_var.clone(),
                post_var: post_var.clone(),
                sort,
                domain_pred: dom_pred.smt,
                skolems: dom_pred.skolems,
                axioms: dom_pred.axioms,
                choose_defined: dom_pred.choose_defined,
                eval_checks: dom_pred.eval_checks,
            });
            tvars.push(TemporalVarSlot {
                pre: *pre,
                post: Some(*post),
                pre_var,
                post_var: Some(post_var),
                dom: domain,
            });
            cur = body.as_ref();
        }

        let parts = self.decompose_safety_temporal(
            prop,
            cur,
            &[],
            &FxHashMap::default(),
            &tvars,
            "`forall_var` body",
        )?;

        Ok(ForallVarProp {
            name: prop.name.clone(),
            span: prop.span,
            binders,
            init_preds: parts.init_preds,
            inv_preds: parts.inv_preds,
            step_preds: parts.step_preds,
        })
    }

    fn encode_exists_var_prop(
        &mut self,
        state_sort: &str,
        prop: &'p spock_ir::Property,
        outer_binders: &[(LocalId, &Domain)],
        mut cur: &'p Temporal,
        out: &mut Vec<ExistsVarProp>,
    ) -> Result<(), EncodeError> {
        // Peel consecutive `Temporal::ExistsVar` binders.
        let mut ev_raw: Vec<(LocalId, LocalId, &'p Domain)> = Vec::new();
        while let Temporal::ExistsVar { pre, post, domain, body } = cur {
            ev_raw.push((*pre, *post, domain));
            cur = body.as_ref();
        }

        // Enumerate the finite Cartesian product of the `exists_var` binder domains.
        let ev_prod = self.enumerate_exists_var_binders(prop, &ev_raw, MAX_EXISTS_VAR_DOMAIN)?;

        let mut binders_meta = Vec::with_capacity(ev_raw.len());
        let mut tvars = Vec::with_capacity(ev_raw.len());
        for (idx, &(pre, post, dom)) in ev_raw.iter().enumerate() {
            let loc = &prop.locals[pre.index()];
            let pre_var = format!("__ev_pre_{idx}");
            let post_var = format!("__ev_post_{idx}");
            let sort = self.sort(loc.ty);
            binders_meta.push((pre_var.clone(), post_var.clone(), sort));
            tvars.push(TemporalVarSlot {
                pre,
                post: Some(post),
                pre_var,
                post_var: Some(post_var),
                dom,
            });
        }

        let rigid_instances: Vec<RigidInstance> = if outer_binders.is_empty() {
            vec![RigidInstance {
                fixed: FxHashMap::default(),
                guard: "true".to_owned(),
                skolems: Vec::new(),
                axioms: Vec::new(),
            }]
        } else {
            let r_prod = self.enumerate_rigid_binders(
                prop,
                outer_binders,
                MAX_EXISTS_VAR_DOMAIN,
                "`exists_var` under `all`",
            )?;
            r_prod
                .elems
                .into_iter()
                .map(|elem| {
                    let mut fixed = FxHashMap::default();
                    for (&(lid, _), val) in outer_binders.iter().zip(elem.vals.iter()) {
                        fixed.insert(lid, val.clone());
                    }
                    RigidInstance {
                        fixed,
                        guard: elem.guard,
                        skolems: r_prod.skolems.clone(),
                        axioms: r_prod.axioms.clone(),
                    }
                })
                .collect()
        };

        for inst in rigid_instances {
            let parts = self.decompose_safety_temporal(
                prop,
                cur,
                &[],
                &inst.fixed,
                &tvars,
                "`exists_var` body",
            )?;

            // Fold `inv_preds` into `init_pred` and `step_pred` (matching `safetySpec_with_inv_iff`).
            let mut init_list = parts.init_preds;
            let inv_next_list: Vec<NamedPred> = parts
                .inv_preds
                .iter()
                .enumerate()
                .map(|(ii, p)| rename_pred_to_next(p, &binders_meta, &format!("_evinv{ii}")))
                .collect();
            init_list.extend(parts.inv_preds);

            let mut step_list = parts.step_preds;
            step_list.extend(inv_next_list);

            let mut init_pred = combine_named_preds(&prop.name, init_list);
            let mut step_pred = combine_named_preds(&prop.name, step_list);
            if inst.guard != "true" {
                init_pred.smt = format!("(=> {} {})", inst.guard, init_pred.smt);
                step_pred.smt = format!("(=> {} {})", inst.guard, step_pred.smt);
            }

            let mut all_dom_skolems = ev_prod.skolems.clone();
            all_dom_skolems.extend(inst.skolems);
            let mut all_dom_axioms = ev_prod.axioms.clone();
            all_dom_axioms.extend(inst.axioms);

            let can_define_init = init_pred.skolems.is_empty()
                && init_pred.axioms.is_empty()
                && all_dom_skolems.is_empty()
                && all_dom_axioms.is_empty();
            let init_fn = if can_define_init {
                let fname = self.fresh("ev_init");
                let mut params = format!("(s_cur {state_sort})");
                for (pre_var, _, sort) in &binders_meta {
                    params.push_str(&format!(" ({pre_var} {sort})"));
                }
                writeln!(self.preamble, "(define-fun {fname} ({params}) Bool {})", init_pred.smt);
                Some(fname)
            } else {
                None
            };

            let can_define_step = step_pred.skolems.is_empty()
                && step_pred.axioms.is_empty()
                && all_dom_skolems.is_empty()
                && all_dom_axioms.is_empty();
            let step_fn = if can_define_step {
                let fname = self.fresh("ev_step");
                let mut params = format!("(s_cur {state_sort}) (s_next {state_sort})");
                for (pre_var, _, sort) in &binders_meta {
                    params.push_str(&format!(" ({pre_var} {sort})"));
                }
                for (_, post_var, sort) in &binders_meta {
                    params.push_str(&format!(" ({post_var} {sort})"));
                }
                writeln!(self.preamble, "(define-fun {fname} ({params}) Bool {})", step_pred.smt);
                Some(fname)
            } else {
                None
            };

            out.push(ExistsVarProp {
                name: prop.name.clone(),
                span: prop.span,
                binders: binders_meta.clone(),
                elems: ev_prod.elems.clone(),
                dom_skolems: all_dom_skolems,
                dom_axioms: all_dom_axioms,
                init_pred,
                init_fn,
                step_pred,
                step_fn,
            });
        }
        Ok(())
    }

    fn encode_domain_pred(
        &mut self,
        locals: &'p [spock_ir::Local],
        lid: LocalId,
        dom: &Domain,
        var_placeholder: &str,
    ) -> Result<EncodedDomainPred, EncodeError> {
        let ty = locals[lid.index()].ty;
        let mut ctx = ExprCtx::new(self, locals, FxHashMap::default());
        let in_dom = ctx.in_domain(var_placeholder, ty, dom)?;
        let mut parts = Vec::new();
        if in_dom != "true" {
            parts.push(in_dom);
        }
        // For `Domain::Set(..)`, also assert `typeok(var)` when `ty` needs `typeok` so
        // `typeok_locals` hypotheses are sound even if the set involves an abstract constant.
        if matches!(dom, Domain::Set(_)) && ctx.enc.ty_needs_typeok(ty) {
            parts.push(format!("(typeok_{} {var_placeholder})", ty.0));
        }
        Ok(EncodedDomainPred {
            smt: smt_and(&parts),
            skolems: ctx.skolems,
            axioms: ctx.axioms,
            choose_defined: ctx.choose_defined,
            eval_checks: ctx.eval_checks,
        })
    }

    fn enumerate_single_domain(
        &mut self,
        locals: &'p [spock_ir::Local],
        ty: Ty,
        dom: &Domain,
        limit: usize,
    ) -> Result<Option<EnumeratedDomain>, EncodeError> {
        match dom {
            Domain::Type(dty) => {
                Ok(self.domain_type_elements(*dty, limit).map(|vals| EnumeratedDomain {
                    elems: vals.into_iter().map(|v| (v, "true".to_owned())).collect(),
                    skolems: Vec::new(),
                    axioms: Vec::new(),
                }))
            }
            Domain::Set(set_expr) => match &set_expr.kind {
                ExprKind::Set(elems) => {
                    if elems.len() > limit {
                        return Ok(None);
                    }
                    let mut ctx = ExprCtx::new(self, locals, FxHashMap::default());
                    let mut out = Vec::with_capacity(elems.len());
                    let needs_tok = ctx.enc.ty_needs_typeok(ty);
                    for el in elems {
                        let smt = ctx.expr(el)?;
                        let guard = if needs_tok && !ctx.expr_is_typeok(el) {
                            format!("(typeok_{} {smt})", ty.0)
                        } else {
                            "true".to_owned()
                        };
                        out.push((smt, guard));
                    }
                    Ok(Some(EnumeratedDomain {
                        elems: out,
                        skolems: ctx.skolems,
                        axioms: ctx.axioms,
                    }))
                }
                ExprKind::Builtin(Builtin::RangeSet, args) => {
                    let (Some(lo), Some(hi)) = (
                        const_int_of(&self.const_ints, &args[0]),
                        const_int_of(&self.const_ints, &args[1]),
                    ) else {
                        return Ok(None);
                    };
                    if lo > hi {
                        return Ok(Some(EnumeratedDomain::empty()));
                    }
                    let Some(count) = hi.checked_sub(lo).and_then(|d| d.checked_add(1)) else {
                        return Ok(None);
                    };
                    if (count as usize) > limit {
                        return Ok(None);
                    }
                    let needs_tok = self.ty_needs_typeok(ty);
                    let out = (lo..=hi)
                        .map(|n| {
                            let s = smt_int(n);
                            let g = if needs_tok {
                                format!("(typeok_{} {s})", ty.0)
                            } else {
                                "true".to_owned()
                            };
                            (s, g)
                        })
                        .collect();
                    Ok(Some(EnumeratedDomain {
                        elems: out,
                        skolems: Vec::new(),
                        axioms: Vec::new(),
                    }))
                }
                ExprKind::Builtin(Builtin::RangeSetExcl, args) => {
                    let (Some(lo), Some(hi)) = (
                        const_int_of(&self.const_ints, &args[0]),
                        const_int_of(&self.const_ints, &args[1]),
                    ) else {
                        return Ok(None);
                    };
                    if lo >= hi {
                        return Ok(Some(EnumeratedDomain::empty()));
                    }
                    let Some(count) = hi.checked_sub(lo) else {
                        return Ok(None);
                    };
                    if (count as usize) > limit {
                        return Ok(None);
                    }
                    let needs_tok = self.ty_needs_typeok(ty);
                    let out = (lo..hi)
                        .map(|n| {
                            let s = smt_int(n);
                            let g = if needs_tok {
                                format!("(typeok_{} {s})", ty.0)
                            } else {
                                "true".to_owned()
                            };
                            (s, g)
                        })
                        .collect();
                    Ok(Some(EnumeratedDomain {
                        elems: out,
                        skolems: Vec::new(),
                        axioms: Vec::new(),
                    }))
                }
                _ => {
                    let Some(vals) = self.domain_type_elements(ty, limit) else {
                        return Ok(None);
                    };
                    let mut ctx = ExprCtx::new(self, locals, FxHashMap::default());
                    let needs_tok = ctx.enc.ty_needs_typeok(ty);
                    let mut out = Vec::with_capacity(vals.len());
                    for v in vals {
                        let mem = ctx.encode_set_member(&v, ty, set_expr)?;
                        let mut parts = Vec::new();
                        if mem != "true" {
                            parts.push(mem);
                        }
                        if needs_tok {
                            parts.push(format!("(typeok_{} {v})", ty.0));
                        }
                        out.push((v, smt_and(&parts)));
                    }
                    Ok(Some(EnumeratedDomain {
                        elems: out,
                        skolems: ctx.skolems,
                        axioms: ctx.axioms,
                    }))
                }
            },
        }
    }

    fn enumerate_exists_var_binders(
        &mut self,
        prop: &'p spock_ir::Property,
        binders: &[(LocalId, LocalId, &'p Domain)],
        limit: usize,
    ) -> Result<EnumeratedProduct, EncodeError> {
        let mut all_skolems = Vec::new();
        let mut all_axioms = Vec::new();
        let mut acc: Vec<ExistsVarElem> =
            vec![ExistsVarElem { vals: Vec::new(), guard: "true".to_owned() }];
        for &(pre, _, dom) in binders {
            let loc = &prop.locals[pre.index()];
            let Some(dom_enum) = self.enumerate_single_domain(&prop.locals, loc.ty, dom, limit)?
            else {
                return Err(EncodeError::new(
                    format!(
                        "property {}: `exists_var` binder `{}` requires a finite enumerable domain of size at most {limit} in SMT",
                        prop.name, loc.name
                    ),
                    Some(prop.span),
                ));
            };
            all_skolems.extend(dom_enum.skolems);
            all_axioms.extend(dom_enum.axioms);
            let Some(new_len) = acc.len().checked_mul(dom_enum.elems.len()) else {
                return Err(EncodeError::new(
                    format!(
                        "property {}: `exists_var` product domain exceeds the SMT belief-set limit ({limit})",
                        prop.name
                    ),
                    Some(prop.span),
                ));
            };
            if new_len > limit {
                return Err(EncodeError::new(
                    format!(
                        "property {}: `exists_var` product domain size ({new_len}) exceeds the SMT belief-set limit ({limit})",
                        prop.name
                    ),
                    Some(prop.span),
                ));
            }
            let mut next = Vec::with_capacity(new_len);
            for row in &acc {
                for (val, g) in &dom_enum.elems {
                    let mut vals = row.vals.clone();
                    vals.push(val.clone());
                    let mut guards = Vec::new();
                    if row.guard != "true" {
                        guards.push(row.guard.clone());
                    }
                    if g != "true" {
                        guards.push(g.clone());
                    }
                    next.push(ExistsVarElem { vals, guard: smt_and(&guards) });
                }
            }
            acc = next;
        }
        Ok(EnumeratedProduct { elems: acc, skolems: all_skolems, axioms: all_axioms })
    }

    fn enumerate_rigid_binders(
        &mut self,
        prop: &'p spock_ir::Property,
        binders: &[(LocalId, &Domain)],
        limit: usize,
        what: &str,
    ) -> Result<EnumeratedProduct, EncodeError> {
        let mut all_skolems = Vec::new();
        let mut all_axioms = Vec::new();
        let mut acc: Vec<ExistsVarElem> =
            vec![ExistsVarElem { vals: Vec::new(), guard: "true".to_owned() }];
        for &(lid, dom) in binders {
            let loc = &prop.locals[lid.index()];
            let Some(dom_enum) = self.enumerate_single_domain(&prop.locals, loc.ty, dom, limit)?
            else {
                return Err(EncodeError::new(
                    format!(
                        "property {}: {what} requires finite enumerable rigid binder `{}` (size <= {limit}) in SMT",
                        prop.name, loc.name
                    ),
                    Some(prop.span),
                ));
            };
            all_skolems.extend(dom_enum.skolems);
            all_axioms.extend(dom_enum.axioms);
            let Some(new_len) = acc.len().checked_mul(dom_enum.elems.len()) else {
                return Err(EncodeError::new(
                    format!(
                        "property {}: {what} product domain exceeds limit ({limit})",
                        prop.name
                    ),
                    Some(prop.span),
                ));
            };
            if new_len > limit {
                return Err(EncodeError::new(
                    format!(
                        "property {}: {what} product domain size ({new_len}) exceeds limit ({limit})",
                        prop.name
                    ),
                    Some(prop.span),
                ));
            }
            let mut next = Vec::with_capacity(new_len);
            for row in &acc {
                for (val, g) in &dom_enum.elems {
                    let mut vals = row.vals.clone();
                    vals.push(val.clone());
                    let mut guards = Vec::new();
                    if row.guard != "true" {
                        guards.push(row.guard.clone());
                    }
                    if g != "true" {
                        guards.push(g.clone());
                    }
                    next.push(ExistsVarElem { vals, guard: smt_and(&guards) });
                }
            }
            acc = next;
        }
        Ok(EnumeratedProduct { elems: acc, skolems: all_skolems, axioms: all_axioms })
    }

    #[allow(clippy::too_many_arguments)]
    fn decompose_safety_temporal(
        &mut self,
        prop: &'p spock_ir::Property,
        formula: &'p Temporal,
        init_binders: &[(LocalId, &'p Domain)],
        fixed_locals: &FxHashMap<LocalId, String>,
        tvars: &[TemporalVarSlot<'p>],
        context: &str,
    ) -> Result<SafetyParts, EncodeError> {
        let mut parts = SafetyParts::default();
        self.decompose_safety_rec(
            prop,
            formula,
            false,
            init_binders,
            fixed_locals,
            tvars,
            context,
            &mut parts,
        )?;
        Ok(parts)
    }

    #[allow(clippy::too_many_arguments)]
    fn decompose_safety_rec(
        &mut self,
        prop: &'p spock_ir::Property,
        t: &'p Temporal,
        in_always: bool,
        binders: &[(LocalId, &'p Domain)],
        fixed_locals: &FxHashMap<LocalId, String>,
        tvars: &[TemporalVarSlot<'p>],
        context: &str,
        out: &mut SafetyParts,
    ) -> Result<(), EncodeError> {
        match t {
            // Under always a maximal step-level expression has a single
            // stutter bracket. Splitting out state conjuncts would also
            // evaluate them on stutters and bypass short-circuit guards.
            Temporal::And(xs) if !in_always || !is_step_level(t) => {
                for x in xs {
                    self.decompose_safety_rec(
                        prop,
                        x,
                        in_always,
                        binders,
                        fixed_locals,
                        tvars,
                        context,
                        out,
                    )?;
                }
                Ok(())
            }
            Temporal::All(lid, dom, inner) => {
                let mut b = binders.to_vec();
                b.push((*lid, dom));
                self.decompose_safety_rec(
                    prop,
                    inner,
                    in_always,
                    &b,
                    fixed_locals,
                    tvars,
                    context,
                    out,
                )
            }
            Temporal::Always(inner) => self.decompose_safety_rec(
                prop,
                inner,
                true,
                binders,
                fixed_locals,
                tvars,
                context,
                out,
            ),
            Temporal::Not(inner) => match inner.as_ref() {
                // `!eventually(X)` is `always(!X)`.
                Temporal::Eventually(ev_inner) => {
                    let negated = Temporal::Not(ev_inner.clone());
                    // Handle `!eventually(State)` / `!eventually(Step)` / pure state or step formula.
                    self.decompose_safety_owned(
                        prop,
                        &negated,
                        true,
                        binders,
                        fixed_locals,
                        tvars,
                        context,
                        out,
                    )
                }
                _ if in_always => {
                    // Under `always`: push De Morgan negation for conjunctions and handle state/step.
                    self.decompose_safety_owned(
                        prop,
                        t,
                        true,
                        binders,
                        fixed_locals,
                        tvars,
                        context,
                        out,
                    )
                }
                _ if is_pure_state_formula(t) => {
                    let pred = self.encode_safety_bool_pred(
                        &prop.name,
                        &prop.locals,
                        binders,
                        fixed_locals,
                        tvars,
                        t,
                        false,
                    )?;
                    out.init_preds.push(pred);
                    Ok(())
                }
                _ => Err(EncodeError::new(
                    format!(
                        "property {}: {context} requires safety specifications (state/step invariants and initial predicates); liveness or negated temporal operators are not supported in SMT",
                        prop.name
                    ),
                    Some(prop.span),
                )),
            },
            _ if !in_always && is_pure_state_formula(t) => {
                let pred = self.encode_safety_bool_pred(
                    &prop.name,
                    &prop.locals,
                    binders,
                    fixed_locals,
                    tvars,
                    t,
                    false,
                )?;
                out.init_preds.push(pred);
                Ok(())
            }
            _ if in_always && is_pure_state_formula(t) => {
                let pred = self.encode_safety_bool_pred(
                    &prop.name,
                    &prop.locals,
                    binders,
                    fixed_locals,
                    tvars,
                    t,
                    false,
                )?;
                out.inv_preds.push(pred);
                Ok(())
            }
            _ if in_always && is_pure_step_formula(t) => {
                let pred = self.encode_safety_bool_pred(
                    &prop.name,
                    &prop.locals,
                    binders,
                    fixed_locals,
                    tvars,
                    t,
                    true,
                )?;
                out.step_preds.push(pred);
                Ok(())
            }
            _ => Err(EncodeError::new(
                format!(
                    "property {}: {context} requires safety specifications (state/step invariants and initial predicates); liveness or nested temporal combinators are not supported in SMT",
                    prop.name
                ),
                Some(prop.span),
            )),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn decompose_safety_owned(
        &mut self,
        prop: &'p spock_ir::Property,
        t: &Temporal,
        in_always: bool,
        binders: &[(LocalId, &'p Domain)],
        fixed_locals: &FxHashMap<LocalId, String>,
        tvars: &[TemporalVarSlot<'p>],
        context: &str,
        out: &mut SafetyParts,
    ) -> Result<(), EncodeError> {
        if in_always {
            // De Morgan must preserve the same step bracket under !eventually.
            if let Temporal::Not(inner) = t
                && !is_step_level(t)
            {
                match inner.as_ref() {
                    Temporal::Not(inner2) => {
                        return self.decompose_safety_owned(
                            prop,
                            inner2,
                            true,
                            binders,
                            fixed_locals,
                            tvars,
                            context,
                            out,
                        );
                    }
                    Temporal::Or(xs) => {
                        for x in xs {
                            let nx = Temporal::Not(Box::new(x.clone()));
                            self.decompose_safety_owned(
                                prop,
                                &nx,
                                true,
                                binders,
                                fixed_locals,
                                tvars,
                                context,
                                out,
                            )?;
                        }
                        return Ok(());
                    }
                    Temporal::Implies(a, b) => {
                        self.decompose_safety_owned(
                            prop,
                            a,
                            true,
                            binders,
                            fixed_locals,
                            tvars,
                            context,
                            out,
                        )?;
                        let nb = Temporal::Not(b.clone());
                        return self.decompose_safety_owned(
                            prop,
                            &nb,
                            true,
                            binders,
                            fixed_locals,
                            tvars,
                            context,
                            out,
                        );
                    }
                    _ => {}
                }
            }
            if is_pure_state_formula(t) {
                let pred = self.encode_safety_bool_pred(
                    &prop.name,
                    &prop.locals,
                    binders,
                    fixed_locals,
                    tvars,
                    t,
                    false,
                )?;
                out.inv_preds.push(pred);
                return Ok(());
            }
            if is_pure_step_formula(t) {
                let pred = self.encode_safety_bool_pred(
                    &prop.name,
                    &prop.locals,
                    binders,
                    fixed_locals,
                    tvars,
                    t,
                    true,
                )?;
                out.step_preds.push(pred);
                return Ok(());
            }
        }
        Err(EncodeError::new(
            format!(
                "property {}: {context} requires safety specifications (state/step invariants and initial predicates); liveness or nested temporal combinators are not supported in SMT",
                prop.name
            ),
            Some(prop.span),
        ))
    }

    #[allow(clippy::too_many_arguments)]
    fn encode_safety_bool_pred(
        &mut self,
        name: &str,
        locals: &'p [spock_ir::Local],
        binders: &[(LocalId, &'p Domain)],
        fixed_locals: &FxHashMap<LocalId, String>,
        tvars: &[TemporalVarSlot<'p>],
        formula: &Temporal,
        allow_step: bool,
    ) -> Result<NamedPred, EncodeError> {
        let mut ctx = ExprCtx::new(self, locals, FxHashMap::default());
        for (&lid, val) in fixed_locals {
            ctx.env.insert(lid, val.clone());
            ctx.typeok_locals.insert(lid);
        }
        for tv in tvars {
            let dom_tok = ctx.domain_binds_typeok(tv.pre, tv.dom);
            let dom_bounds = ctx.domain_int_bounds(tv.dom);
            ctx.env.insert(tv.pre, tv.pre_var.clone());
            if dom_tok || ctx.enc.ty_needs_typeok(locals[tv.pre.index()].ty) {
                ctx.typeok_locals.insert(tv.pre);
            }
            if let Some(b) = dom_bounds {
                ctx.local_bounds.insert(tv.pre, b);
            }
            if let (Some(post_lid), Some(post_var)) = (tv.post, &tv.post_var) {
                ctx.env.insert(post_lid, post_var.clone());
                if dom_tok || ctx.enc.ty_needs_typeok(locals[post_lid.index()].ty) {
                    ctx.typeok_locals.insert(post_lid);
                }
                if let Some(b) = dom_bounds {
                    ctx.local_bounds.insert(post_lid, b);
                }
            }
        }

        let mut binder_sorts = Vec::new();
        let mut dom_conds = Vec::new();
        for &(lid, dom) in binders {
            let bname = ctx.enc.fresh("qb");
            let bty = locals[lid.index()].ty;
            let bsort = ctx.enc.sort(bty);
            let dom_tok = ctx.domain_binds_typeok(lid, dom);
            let dom_bounds = ctx.domain_int_bounds(dom);
            ctx.scope.push(ScopeFrame::Bound(bname.clone(), bsort.clone()));
            let cond = ctx.in_domain(&bname, bty, dom)?;
            if cond != "true" {
                dom_conds.push(cond.clone());
                ctx.scope.push(ScopeFrame::Guard(cond));
            }
            ctx.env.insert(lid, bname.clone());
            if dom_tok {
                ctx.typeok_locals.insert(lid);
            }
            if let Some(b) = dom_bounds {
                ctx.local_bounds.insert(lid, b);
            }
            binder_sorts.push((bname, bsort));
        }

        let inner = encode_temporal_bool_in_ctx(&mut ctx, formula, allow_step)?;
        let smt = if binder_sorts.is_empty() {
            inner
        } else {
            let decls = binder_sorts
                .iter()
                .map(|(n, s)| format!("({n} {s})"))
                .collect::<Vec<_>>()
                .join(" ");
            let body = if dom_conds.is_empty() {
                inner
            } else {
                format!("(=> {} {inner})", smt_and(&dom_conds))
            };
            format!("(forall ({decls}) {body})")
        };
        Ok(NamedPred {
            name: name.to_owned(),
            smt,
            skolems: ctx.skolems,
            axioms: ctx.axioms,
            choose_defined: ctx.choose_defined,
            eval_checks: ctx.eval_checks,
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn encode_temporal_part(
        &mut self,
        name: &str,
        locals: &'p [spock_ir::Local],
        binders: &[(LocalId, &Domain)],
        fid: FnId,
        args: &[Expr],
        cur_var: &str,
        next_var: Option<&str>,
        negate: bool,
    ) -> Result<NamedPred, EncodeError> {
        let mut ctx = ExprCtx::new(self, locals, FxHashMap::default());
        let mut binder_sorts = Vec::new();
        let mut dom_conds = Vec::new();
        for &(lid, dom) in binders {
            let bname = ctx.enc.fresh("qb");
            let bty = locals[lid.index()].ty;
            let bsort = ctx.enc.sort(bty);
            let dom_tok = ctx.domain_binds_typeok(lid, dom);
            let dom_bounds = ctx.domain_int_bounds(dom);
            ctx.scope.push(ScopeFrame::Bound(bname.clone(), bsort.clone()));
            let cond = ctx.in_domain(&bname, bty, dom)?;
            if cond != "true" {
                dom_conds.push(cond.clone());
                ctx.scope.push(ScopeFrame::Guard(cond));
            }
            ctx.env.insert(lid, bname.clone());
            if dom_tok {
                ctx.typeok_locals.insert(lid);
            }
            if let Some(b) = dom_bounds {
                ctx.local_bounds.insert(lid, b);
            }
            binder_sorts.push((bname, bsort));
        }
        let mut call_args = vec![cur_var.to_owned()];
        let mut arg_tok = vec![true];
        let mut arg_origins =
            vec![(cur_var == "s_cur" || cur_var == "s_next").then_some(ValOrigin::StateParam)];
        let mut arg_bounds = vec![None];
        if let Some(nv) = next_var {
            call_args.push(nv.to_owned());
            arg_tok.push(true);
            arg_origins.push((nv == "s_cur" || nv == "s_next").then_some(ValOrigin::StateParam));
            arg_bounds.push(None);
        }
        for a in args {
            let p_idx = arg_tok.len();
            let param_ty = ctx.enc.p.fns[fid.index()].locals[p_idx].ty;
            arg_tok.push(ctx.expr_within_ty(a, param_ty));
            arg_origins.push(ctx.val_origin(a));
            arg_bounds.push(ctx.expr_int_bounds(a));
            call_args.push(ctx.expr(a)?);
        }
        let raw_call = ctx.call_fn(fid, call_args, &arg_tok, &arg_origins, &arg_bounds)?;
        let call = if negate { format!("(not {raw_call})") } else { raw_call };
        let smt = if binder_sorts.is_empty() {
            call
        } else {
            let decls = binder_sorts
                .iter()
                .map(|(n, s)| format!("({n} {s})"))
                .collect::<Vec<_>>()
                .join(" ");
            let body = if dom_conds.is_empty() {
                call
            } else {
                format!("(=> {} {call})", smt_and(&dom_conds))
            };
            format!("(forall ({decls}) {body})")
        };
        Ok(NamedPred {
            name: name.to_owned(),
            smt,
            skolems: ctx.skolems,
            axioms: ctx.axioms,
            choose_defined: ctx.choose_defined,
            eval_checks: ctx.eval_checks,
        })
    }

    fn expand_action(
        &mut self,
        action: ActionId,
        arg_exprs: &[String],
        prefix: &str,
    ) -> Result<Vec<Branch>, EncodeError> {
        let act = &self.p.actions[action.index()];
        let mut env = FxHashMap::default();
        let mut args_meta = Vec::new();
        let mut typeok_locals = FxHashSet::default();
        for (i, expr) in arg_exprs.iter().enumerate() {
            env.insert(LocalId(i as u32), expr.clone());
            if expr == "s_cur" || expr == "s_next" {
                typeok_locals.insert(LocalId(i as u32));
            }
            // Skip `self` (param 0) when recording step arguments if action takes `self`.
            if i > 0 {
                let loc = &act.locals[i];
                args_meta.push((loc.name.clone(), loc.ty, expr.clone()));
            }
        }
        let mut out = Vec::new();
        let mut state = StepState {
            action,
            args: args_meta,
            skolems: Vec::new(),
            axioms: Vec::new(),
            has_unbounded_choose: false,
            choose_defined: Vec::new(),
            eval_checks: Vec::new(),
            guards: Vec::new(),
            typeok_locals,
            local_bounds: FxHashMap::default(),
            for_enabled: false,
        };
        self.expand_step(action, &act.body, &env, &mut state, prefix, &mut out)?;
        Ok(out)
    }

    fn expand_action_for_enabled(
        &mut self,
        action: ActionId,
        arg_exprs: &[String],
        prefix: &str,
    ) -> Result<Vec<Branch>, EncodeError> {
        let act = &self.p.actions[action.index()];
        let mut env = FxHashMap::default();
        let mut args_meta = Vec::new();
        let mut typeok_locals = FxHashSet::default();
        for (i, expr) in arg_exprs.iter().enumerate() {
            env.insert(LocalId(i as u32), expr.clone());
            if expr == "s_cur" || expr == "s_next" {
                typeok_locals.insert(LocalId(i as u32));
            }
            if i > 0 {
                let loc = &act.locals[i];
                args_meta.push((loc.name.clone(), loc.ty, expr.clone()));
            }
        }
        let mut out = Vec::new();
        let mut state = StepState {
            action,
            args: args_meta,
            skolems: Vec::new(),
            axioms: Vec::new(),
            has_unbounded_choose: false,
            choose_defined: Vec::new(),
            eval_checks: Vec::new(),
            guards: Vec::new(),
            typeok_locals,
            local_bounds: FxHashMap::default(),
            for_enabled: true,
        };
        self.expand_step(action, &act.body, &env, &mut state, prefix, &mut out)?;
        Ok(out)
    }

    fn expand_step(
        &mut self,
        cur_action: ActionId,
        step: &Step,
        env: &FxHashMap<LocalId, String>,
        st: &mut StepState,
        prefix: &str,
        out: &mut Vec<Branch>,
    ) -> Result<(), EncodeError> {
        let locals = &self.p.actions[cur_action.index()].locals;
        // Pre-commit `enabled()` slicing: under `enabled()`, once a step is proved total and
        // pure (cannot fail or invoke choose), it is guaranteed to yield a successor without
        // encoding the post-commit trait effects or successor state expression.
        if st.for_enabled
            && self.p.step_is_total(step)
            && !step_may_eval_error_or_choose(self.p, step)
        {
            out.push(Branch {
                action: st.action,
                args: st.args.clone(),
                skolems: st.skolems.clone(),
                axioms: st.axioms.clone(),
                has_unbounded_choose: st.has_unbounded_choose,
                choose_defined: st.choose_defined.clone(),
                eval_checks: st.eval_checks.clone(),
                guard: smt_and(&st.guards),
                next: "true".to_owned(),
                next_fields: None,
            });
            return Ok(());
        }
        // Commit-rule totality folding: on concrete models, a deterministic-total `If`/`Match`
        // step tree (no `Stop`, `OneOf`, `Any`, `Bind`) folds into a single `Expr` (`ite`/`match`)
        // on one `Branch` instead of multiplying symbolic branches across every arm.
        if !st.for_enabled
            && !self.p.types.iter().any(|t| matches!(t.kind, TypeDefKind::Abstract))
            && matches!(step, Step::If { .. } | Step::Match { .. })
            && self.p.step_is_det_total(step)
            && let Some(folded_expr) = det_step_to_expr(step)
        {
            return self.expand_step(cur_action, &Step::Yield(folded_expr), env, st, prefix, out);
        }
        match step {
            Step::Random { outcome, .. } => {
                Err(EncodeError::new(RANDOM_UNSUPPORTED, Some(outcome.span)))
            }
            Step::Stop => Ok(()),
            Step::Yield(expr) => {
                let mut ctx = ExprCtx::with_typeok(
                    self,
                    locals,
                    env.clone(),
                    &st.typeok_locals,
                    &st.local_bounds,
                );
                let (next, next_fields) = ctx.encode_yield_state(expr)?;
                let mut skolems = st.skolems.clone();
                skolems.extend(ctx.skolems);
                let mut axioms = st.axioms.clone();
                axioms.extend(ctx.axioms);
                let mut choose_defined = st.choose_defined.clone();
                guard_choose_defined(&st.guards, ctx.choose_defined, &mut choose_defined);
                let mut eval_checks = st.eval_checks.clone();
                guard_eval_checks(&st.guards, ctx.eval_checks, &mut eval_checks);
                out.push(Branch {
                    action: st.action,
                    args: st.args.clone(),
                    skolems,
                    axioms,
                    has_unbounded_choose: st.has_unbounded_choose || ctx.has_unbounded_choose,
                    choose_defined,
                    eval_checks,
                    guard: smt_and(&st.guards),
                    next,
                    next_fields,
                });
                Ok(())
            }
            Step::Let { local, value, then } => {
                let mut ctx = ExprCtx::with_typeok(
                    self,
                    locals,
                    env.clone(),
                    &st.typeok_locals,
                    &st.local_bounds,
                );
                let val_typeok = ctx.expr_within_ty(value, locals[local.index()].ty);
                let val_bounds = ctx.expr_int_bounds(value);
                let val = ctx.expr(value)?;
                let skolems = ctx.skolems;
                let axioms = ctx.axioms;
                let has_uc = ctx.has_unbounded_choose;
                let ch_def = ctx.choose_defined;
                let ev_chk = ctx.eval_checks;
                let vname = self.fresh(&format!("{prefix}_let"));
                let vsort = self.sort(value.ty);
                let mut next_st = st.clone();
                next_st.skolems.extend(skolems);
                next_st.axioms.extend(axioms);
                next_st.has_unbounded_choose |= has_uc;
                guard_choose_defined(&st.guards, ch_def, &mut next_st.choose_defined);
                guard_eval_checks(&st.guards, ev_chk, &mut next_st.eval_checks);
                next_st.skolems.push(Skolem::constant(vname.clone(), vsort));
                next_st.guards.push(format!("(= {vname} {val})"));
                if val_typeok {
                    next_st.typeok_locals.insert(*local);
                }
                if let Some(b) = val_bounds {
                    next_st.local_bounds.insert(*local, b);
                } else {
                    next_st.local_bounds.remove(local);
                }
                let mut next_env = env.clone();
                next_env.insert(*local, vname);
                self.expand_step(cur_action, then, &next_env, &mut next_st, prefix, out)
            }
            Step::OneOf { local, domain, then } => {
                let lty = locals[local.index()].ty;
                let vname = self.fresh(&format!("{prefix}_ch"));
                let vsort = self.sort(lty);
                let mut ctx = ExprCtx::with_typeok(
                    self,
                    locals,
                    env.clone(),
                    &st.typeok_locals,
                    &st.local_bounds,
                );
                let dom_typeok = ctx.domain_binds_typeok(*local, domain);
                let dom_bounds = ctx.domain_int_bounds(domain);
                ctx.scope.push(ScopeFrame::Bound(vname.clone(), vsort.clone()));
                let cond = ctx.in_domain(&vname, lty, domain)?;
                ctx.scope.pop();
                let mut next_st = st.clone();
                next_st.skolems.extend(ctx.skolems);
                next_st.axioms.extend(ctx.axioms);
                next_st.has_unbounded_choose |= ctx.has_unbounded_choose;
                guard_choose_defined(&st.guards, ctx.choose_defined, &mut next_st.choose_defined);
                guard_eval_checks(&st.guards, ctx.eval_checks, &mut next_st.eval_checks);
                next_st.skolems.push(Skolem::constant(vname.clone(), vsort));
                if cond != "true" {
                    next_st.guards.push(cond);
                }
                if dom_typeok {
                    next_st.typeok_locals.insert(*local);
                }
                if let Some(b) = dom_bounds {
                    next_st.local_bounds.insert(*local, b);
                } else {
                    next_st.local_bounds.remove(local);
                }
                let mut next_env = env.clone();
                next_env.insert(*local, vname);
                self.expand_step(cur_action, then, &next_env, &mut next_st, prefix, out)
            }
            Step::Any(branches) => {
                for b in branches {
                    let mut sub = st.clone();
                    self.expand_step(cur_action, b, env, &mut sub, prefix, out)?;
                }
                Ok(())
            }
            Step::If { cond, then, otherwise } => {
                let mut ctx = ExprCtx::with_typeok(
                    self,
                    locals,
                    env.clone(),
                    &st.typeok_locals,
                    &st.local_bounds,
                );
                let c = ctx.expr(cond)?;
                let mut base = st.clone();
                base.skolems.extend(ctx.skolems);
                base.axioms.extend(ctx.axioms);
                base.has_unbounded_choose |= ctx.has_unbounded_choose;
                guard_choose_defined(&st.guards, ctx.choose_defined, &mut base.choose_defined);
                guard_eval_checks(&st.guards, ctx.eval_checks, &mut base.eval_checks);
                if !matches!(then.as_ref(), Step::Stop) {
                    let mut t_st = base.clone();
                    t_st.guards.push(c.clone());
                    self.expand_step(cur_action, then, env, &mut t_st, prefix, out)?;
                }
                if !matches!(otherwise.as_ref(), Step::Stop) {
                    let mut e_st = base;
                    e_st.guards.push(format!("(not {c})"));
                    self.expand_step(cur_action, otherwise, env, &mut e_st, prefix, out)?;
                }
                Ok(())
            }
            Step::Match { scrutinee, arms } => {
                let mut ctx = ExprCtx::with_typeok(
                    self,
                    locals,
                    env.clone(),
                    &st.typeok_locals,
                    &st.local_bounds,
                );
                let scr = ctx.expr(scrutinee)?;
                let skolems = ctx.skolems;
                let axioms = ctx.axioms;
                let has_uc = ctx.has_unbounded_choose;
                let ch_def = ctx.choose_defined;
                let ev_chk = ctx.eval_checks;
                let sname = self.fresh(&format!("{prefix}_scr"));
                let ssort = self.sort(scrutinee.ty);
                let mut base = st.clone();
                base.skolems.extend(skolems);
                base.axioms.extend(axioms);
                base.has_unbounded_choose |= has_uc;
                guard_choose_defined(&st.guards, ch_def, &mut base.choose_defined);
                guard_eval_checks(&st.guards, ev_chk, &mut base.eval_checks);
                base.skolems.push(Skolem::constant(sname.clone(), ssort));
                base.guards.push(format!("(= {sname} {scr})"));

                let mut prior_missed = Vec::new();
                for (pat, body) in arms {
                    let mut arm_env = env.clone();
                    let cond = self.pattern_match(pat, &sname, scrutinee.ty, &mut arm_env)?;
                    if !matches!(body, Step::Stop) {
                        let mut arm_st = base.clone();
                        for prev in &prior_missed {
                            arm_st.guards.push(format!("(not {prev})"));
                        }
                        if cond != "true" {
                            arm_st.guards.push(cond.clone());
                        }
                        self.expand_step(cur_action, body, &arm_env, &mut arm_st, prefix, out)?;
                    }
                    if cond == "true" {
                        break;
                    }
                    prior_missed.push(cond);
                }
                Ok(())
            }
            Step::Bind { local, action, args, then } => {
                let mut ctx = ExprCtx::with_typeok(
                    self,
                    locals,
                    env.clone(),
                    &st.typeok_locals,
                    &st.local_bounds,
                );
                let mut evaluated = Vec::with_capacity(args.len());
                let mut callee_typeok = FxHashSet::default();
                let mut callee_bounds = FxHashMap::default();
                for (i, a) in args.iter().enumerate() {
                    let param_ty = ctx.enc.p.actions[action.index()].locals[i].ty;
                    if ctx.expr_within_ty(a, param_ty) {
                        callee_typeok.insert(LocalId(i as u32));
                    }
                    if let Some(b) = ctx.expr_int_bounds(a) {
                        callee_bounds.insert(LocalId(i as u32), b);
                    }
                    evaluated.push(ctx.expr(a)?);
                }
                let mut base = st.clone();
                base.skolems.extend(ctx.skolems);
                base.axioms.extend(ctx.axioms);
                base.has_unbounded_choose |= ctx.has_unbounded_choose;
                guard_choose_defined(&st.guards, ctx.choose_defined, &mut base.choose_defined);
                guard_eval_checks(&st.guards, ctx.eval_checks, &mut base.eval_checks);

                let callee = &self.p.actions[action.index()];
                let mut callee_env = FxHashMap::default();
                let mut callee_args = Vec::new();
                for (i, val) in evaluated.iter().enumerate() {
                    callee_env.insert(LocalId(i as u32), val.clone());
                    if i > 0 {
                        let loc = &callee.locals[i];
                        callee_args.push((loc.name.clone(), loc.ty, val.clone()));
                    }
                }
                let is_tail_yield = matches!(
                    then.as_ref(),
                    Step::Yield(Expr { kind: ExprKind::Local(l), .. }) if *l == *local
                );
                if is_tail_yield {
                    base.action = *action;
                    base.args = callee_args;
                    base.typeok_locals = callee_typeok;
                    base.local_bounds = callee_bounds;
                    return self.expand_step(
                        *action,
                        &callee.body,
                        &callee_env,
                        &mut base,
                        prefix,
                        out,
                    );
                }
                // Non-tail bind: expand callee branches, then continue with `then`.
                let mut mid_branches = Vec::new();
                let mut sub_st = StepState {
                    action: *action,
                    args: callee_args,
                    skolems: Vec::new(),
                    axioms: Vec::new(),
                    has_unbounded_choose: false,
                    choose_defined: Vec::new(),
                    eval_checks: Vec::new(),
                    guards: Vec::new(),
                    typeok_locals: callee_typeok,
                    local_bounds: callee_bounds,
                    for_enabled: false,
                };
                self.expand_step(
                    *action,
                    &callee.body,
                    &callee_env,
                    &mut sub_st,
                    prefix,
                    &mut mid_branches,
                )?;
                for mb in mid_branches {
                    let mut cont_st = base.clone();
                    cont_st.skolems.extend(mb.skolems);
                    cont_st.axioms.extend(mb.axioms);
                    cont_st.has_unbounded_choose |= mb.has_unbounded_choose;
                    guard_choose_defined(
                        &base.guards,
                        mb.choose_defined,
                        &mut cont_st.choose_defined,
                    );
                    guard_eval_checks(&base.guards, mb.eval_checks, &mut cont_st.eval_checks);
                    if mb.guard != "true" {
                        cont_st.guards.push(mb.guard);
                    }
                    let mut cont_env = env.clone();
                    cont_env.insert(*local, mb.next);
                    self.expand_step(cur_action, then, &cont_env, &mut cont_st, prefix, out)?;
                }
                Ok(())
            }
        }
    }

    fn pattern_match(
        &self,
        pat: &Pattern,
        scr: &str,
        ty: Ty,
        bindings: &mut FxHashMap<LocalId, String>,
    ) -> Result<String, EncodeError> {
        Ok(match pat {
            Pattern::Wild => "true".to_owned(),
            Pattern::Bind(id) => {
                bindings.insert(*id, scr.to_owned());
                "true".to_owned()
            }
            Pattern::Bool(b) => format!("(= {scr} {b})"),
            Pattern::BitVec(bv) => format!("(= {scr} {})", smt_bitvec(*bv)),
            Pattern::Int(n) => format!("(= {scr} {})", smt_int(*n)),
            Pattern::Char(c) => format!("(= {scr} {})", *c as u32),
            Pattern::Str(s) => format!("(= {scr} {})", smt_string_checked(s, None)?),
            Pattern::Float(v) => {
                if v.ty == spock_ir::float::FloatType::F8 {
                    return Err(EncodeError::new(
                        "SMT does not support f8 (OCP E4M3FN) yet; use f16, f32, or f64",
                        None,
                    ));
                }
                format!("(= {scr} {})", smt_float(*v))
            }
            Pattern::Rational(r) => format!("(= {scr} {})", smt_rational(*r)),
            Pattern::Atom(tid, a) => format!("(= {scr} T_{}_a{a})", tid.0),
            Pattern::Ctor(tid, ci, pats) => {
                let mut conds = vec![format!("((_ is T_{}_c{ci}) {scr})", tid.0)];
                let TypeDefKind::Variant(ctors) = &self.p.types[tid.index()].kind else {
                    unreachable!()
                };
                let fields = &ctors[*ci as usize].fields;
                for (fi, (p, f)) in pats.iter().zip(fields.iter()).enumerate() {
                    let access = format!("(T_{}_c{ci}_f{fi} {scr})", tid.0);
                    let c = self.pattern_match(p, &access, f.ty, bindings)?;
                    if c != "true" {
                        conds.push(c);
                    }
                }
                smt_and(&conds)
            }
            Pattern::Struct(tid, pats) => {
                let TypeDefKind::Struct(fields) = &self.p.types[tid.index()].kind else {
                    unreachable!()
                };
                let mut conds = Vec::new();
                for (fi, (p, f)) in pats.iter().zip(fields.iter()).enumerate() {
                    let access = format!("(T_{}_f{fi} {scr})", tid.0);
                    let c = self.pattern_match(p, &access, f.ty, bindings)?;
                    if c != "true" {
                        conds.push(c);
                    }
                }
                smt_and(&conds)
            }
            Pattern::Tuple(pats) => {
                let Type::Tuple(elems) = &self.p.tys[ty.index()] else { unreachable!() };
                let ct = self.canon(ty).0;
                let mut conds = Vec::new();
                for (i, (p, &et)) in pats.iter().zip(elems.iter()).enumerate() {
                    let access = format!("(tup_{ct}_{i} {scr})");
                    let c = self.pattern_match(p, &access, et, bindings)?;
                    if c != "true" {
                        conds.push(c);
                    }
                }
                smt_and(&conds)
            }
            Pattern::Or(pats) => {
                // Collect conditions for each alternative; bindings use ITE if any.
                let mut alts = Vec::new();
                let mut alt_bindings: Vec<(String, FxHashMap<LocalId, String>)> = Vec::new();
                for p in pats {
                    let mut b = FxHashMap::default();
                    let c = self.pattern_match(p, scr, ty, &mut b)?;
                    alts.push(c.clone());
                    alt_bindings.push((c, b));
                }
                if let Some(((_, last), earlier)) = alt_bindings.split_last() {
                    // Every alternative binds the same names.
                    for (&lid, last) in last {
                        let acc = earlier.iter().rev().fold(last.clone(), |acc, (c, b)| {
                            format!("(ite {c} {} {acc})", b[&lid])
                        });
                        bindings.insert(lid, acc);
                    }
                }
                smt_or(&alts)
            }
        })
    }

    /// Enumerates all values of `ty` ONLY when they cover the entire SMT sort (i.e. NO `Range`
    /// anywhere inside). Safe for extensional set/map operations (`==`, `<=`, `.len()`,
    /// `.subsets()`), where intermediate values may contain integers outside a `Range` bound.
    pub(crate) fn exact_sort_elements(&self, ty: Ty, limit: usize) -> Option<Vec<String>> {
        self.enumerate_elements(ty, limit, false)
    }

    /// Enumerates all values of `ty` including finite `Range { lo, hi }` intervals. Safe ONLY
    /// where spock's semantics explicitly iterate over `Domain::Type(ty)` (`SetOf`, `MapOf`), or
    /// when guarded by `(forall x. x in s => typeok(x))`.
    pub(crate) fn domain_type_elements(&self, ty: Ty, limit: usize) -> Option<Vec<String>> {
        self.enumerate_elements(ty, limit, true)
    }

    fn enumerate_elements(&self, ty: Ty, limit: usize, allow_range: bool) -> Option<Vec<String>> {
        match &self.p.tys[ty.index()] {
            Type::Bool => Some(vec!["false".to_owned(), "true".to_owned()]),
            Type::Int
            | Type::Nat
            | Type::BitVec(_)
            | Type::Float(_)
            | Type::Rational
            | Type::Seq(_)
            | Type::Char
            | Type::String => None,
            Type::Range { lo, hi } => {
                if !allow_range {
                    return None;
                }
                let (&lo, &hi) = (self.const_ints.get(lo)?, self.const_ints.get(hi)?);
                if lo > hi {
                    return Some(Vec::new());
                }
                let count = hi.checked_sub(lo)?.checked_add(1)?;
                if count as usize > limit {
                    return None;
                }
                Some((lo..=hi).map(smt_int).collect())
            }
            Type::Def(id) => match &self.p.types[id.index()].kind {
                TypeDefKind::Atoms(names) => {
                    if names.len() > limit {
                        return None;
                    }
                    Some((0..names.len()).map(|a| format!("T_{}_a{a}", id.0)).collect())
                }
                TypeDefKind::Abstract => None,
                TypeDefKind::Struct(fields) => {
                    let mut acc = vec![Vec::new()];
                    for f in fields {
                        let elems = self.enumerate_elements(f.ty, limit, allow_range)?;
                        if acc.len().saturating_mul(elems.len()) > limit {
                            return None;
                        }
                        let mut next = Vec::with_capacity(acc.len() * elems.len());
                        for prefix in &acc {
                            for e in &elems {
                                let mut row = prefix.clone();
                                row.push(e.clone());
                                next.push(row);
                            }
                        }
                        acc = next;
                    }
                    Some(
                        acc.into_iter()
                            .map(|row| {
                                if row.is_empty() {
                                    format!("mk_T_{}", id.0)
                                } else {
                                    format!("(mk_T_{} {})", id.0, row.join(" "))
                                }
                            })
                            .collect(),
                    )
                }
                TypeDefKind::Variant(ctors) => {
                    let mut out = Vec::new();
                    for (ci, c) in ctors.iter().enumerate() {
                        let mut acc = vec![Vec::new()];
                        for f in &c.fields {
                            let elems = self.enumerate_elements(f.ty, limit, allow_range)?;
                            if acc.len().saturating_mul(elems.len()) > limit {
                                return None;
                            }
                            let mut next = Vec::with_capacity(acc.len() * elems.len());
                            for prefix in &acc {
                                for e in &elems {
                                    let mut row = prefix.clone();
                                    row.push(e.clone());
                                    next.push(row);
                                }
                            }
                            acc = next;
                        }
                        for row in acc {
                            if out.len() >= limit {
                                return None;
                            }
                            if row.is_empty() {
                                out.push(format!("T_{}_c{ci}", id.0));
                            } else {
                                out.push(format!("(T_{}_c{ci} {})", id.0, row.join(" ")));
                            }
                        }
                    }
                    Some(out)
                }
            },
            Type::Tuple(es) => {
                let ct = self.canon(ty).0;
                let mut acc = vec![Vec::new()];
                for &et in es {
                    let elems = self.enumerate_elements(et, limit, allow_range)?;
                    if acc.len().saturating_mul(elems.len()) > limit {
                        return None;
                    }
                    let mut next = Vec::with_capacity(acc.len() * elems.len());
                    for prefix in &acc {
                        for e in &elems {
                            let mut row = prefix.clone();
                            row.push(e.clone());
                            next.push(row);
                        }
                    }
                    acc = next;
                }
                Some(
                    acc.into_iter()
                        .map(|row| {
                            if row.is_empty() {
                                format!("mk_Tup_{ct}")
                            } else {
                                format!("(mk_Tup_{ct} {})", row.join(" "))
                            }
                        })
                        .collect(),
                )
            }
            Type::Set(et) => {
                // RFD0001 order: shorter sets first, then element-by-element in canonical order.
                let elems = self.enumerate_elements(*et, 6, allow_range)?;
                let total = 1usize.checked_shl(elems.len() as u32)?;
                if total > limit {
                    return None;
                }
                let sort = self.sort(ty);
                let empty = format!("((as const {sort}) false)");
                let mut out = Vec::with_capacity(total);
                for size in 0..=elems.len() {
                    let mut idxs = Vec::with_capacity(size);
                    emit_combinations(&elems, size, 0, &mut idxs, &empty, &mut out);
                }
                Some(out)
            }
            Type::Map(kt, vt) => {
                // RFD0001 order: shorter maps first, then lexicographically by sorted `(k, v)`.
                let keys = self.enumerate_elements(*kt, 4, allow_range)?;
                let vals = self.enumerate_elements(*vt, 8, allow_range)?;
                let base = vals.len().checked_add(1)?;
                let mut total = 1usize;
                for _ in 0..keys.len() {
                    total = total.checked_mul(base)?;
                    if total > limit {
                        return None;
                    }
                }
                let cv = self.canon(*vt).0;
                let sort = self.sort(ty);
                let empty = format!("((as const {sort}) OptNone_{cv})");
                let mut out = Vec::with_capacity(total);
                for size in 0..=keys.len() {
                    let mut chosen = Vec::with_capacity(size);
                    emit_map_entries(&keys, &vals, cv, size, 0, &mut chosen, &empty, &mut out);
                }
                Some(out)
            }
        }
    }

    /// Strict RFD0001 `<` relation between two SMT terms of type `ty`, used to pick the least
    /// element of a finite set literal `choose x in {e1, ..., ek} { P(x) }`.
    fn smt_value_lt(&self, ty: Ty, a: &str, b: &str) -> Option<String> {
        match &self.p.tys[ty.index()] {
            Type::BitVec(bv) => Some(format!(
                "({} {a} {b})",
                if bv.signedness == spock_ir::bitvec::Signedness::Signed {
                    "bvslt"
                } else {
                    "bvult"
                }
            )),
            Type::Bool => Some(format!("(and (not {a}) {b})")),
            Type::Int | Type::Nat | Type::Range { .. } | Type::Char => Some(format!("(< {a} {b})")),
            Type::String => Some(format!("(str.< {a} {b})")),
            Type::Float(_) => Some(format!(
                "(or (and (not (fp.isNaN {a})) (fp.isNaN {b})) (fp.lt {a} {b}) (and (fp.isZero {a}) (fp.isZero {b}) (fp.isNegative {a}) (fp.isPositive {b})))"
            )),
            Type::Rational => Some(format!("(< {a} {b})")),
            Type::Tuple(es) => {
                let ct = self.canon(ty).0;
                let fields: Vec<(Ty, String, String)> = es
                    .iter()
                    .enumerate()
                    .map(|(i, &et)| {
                        (et, format!("(tup_{ct}_{i} {a})"), format!("(tup_{ct}_{i} {b})"))
                    })
                    .collect();
                self.smt_lex_lt(&fields)
            }
            Type::Def(id) => match &self.p.types[id.index()].kind {
                TypeDefKind::Abstract => None,
                TypeDefKind::Atoms(names) => {
                    let rank = |v: &str| {
                        let mut acc = (names.len().saturating_sub(1)).to_string();
                        for idx in (0..names.len().saturating_sub(1)).rev() {
                            acc = format!("(ite (= {v} T_{}_a{idx}) {idx} {acc})", id.0);
                        }
                        acc
                    };
                    Some(format!("(< {} {})", rank(a), rank(b)))
                }
                TypeDefKind::Struct(fields) => {
                    let items: Vec<(Ty, String, String)> = fields
                        .iter()
                        .enumerate()
                        .map(|(i, f)| {
                            (
                                f.ty,
                                format!("(T_{}_f{i} {a})", id.0),
                                format!("(T_{}_f{i} {b})", id.0),
                            )
                        })
                        .collect();
                    self.smt_lex_lt(&items)
                }
                TypeDefKind::Variant(ctors) => {
                    let tag = |v: &str| {
                        let mut acc = (ctors.len().saturating_sub(1)).to_string();
                        for ci in (0..ctors.len().saturating_sub(1)).rev() {
                            acc = format!("(ite ((_ is T_{}_c{ci}) {v}) {ci} {acc})", id.0);
                        }
                        acc
                    };
                    let ta = tag(a);
                    let tb = tag(b);
                    let mut disj = vec![format!("(< {ta} {tb})")];
                    for (ci, c) in ctors.iter().enumerate() {
                        if c.fields.is_empty() {
                            continue;
                        }
                        let items: Vec<(Ty, String, String)> = c
                            .fields
                            .iter()
                            .enumerate()
                            .map(|(fi, f)| {
                                (
                                    f.ty,
                                    format!("(T_{}_c{ci}_f{fi} {a})", id.0),
                                    format!("(T_{}_c{ci}_f{fi} {b})", id.0),
                                )
                            })
                            .collect();
                        let inner_lt = self.smt_lex_lt(&items)?;
                        disj.push(format!(
                            "(and ((_ is T_{}_c{ci}) {a}) ((_ is T_{}_c{ci}) {b}) {inner_lt})",
                            id.0, id.0
                        ));
                    }
                    Some(smt_or(&disj))
                }
            },
            Type::Set(_) | Type::Map(_, _) | Type::Seq(_) => None,
        }
    }

    fn smt_lex_lt(&self, fields: &[(Ty, String, String)]) -> Option<String> {
        let mut disj = Vec::with_capacity(fields.len());
        let mut eq_prefix = Vec::new();
        for (ty, fa, fb) in fields {
            let lt = self.smt_value_lt(*ty, fa, fb)?;
            let mut conj = eq_prefix.clone();
            conj.push(lt);
            disj.push(smt_and(&conj));
            eq_prefix.push(format!("(= {fa} {fb})"));
        }
        Some(smt_or(&disj))
    }
}

fn emit_combinations(
    elems: &[String],
    remaining: usize,
    start: usize,
    chosen: &mut Vec<usize>,
    empty: &str,
    out: &mut Vec<String>,
) {
    if remaining == 0 {
        let mut acc = empty.to_owned();
        for &idx in chosen.iter() {
            acc = format!("(store {acc} {} true)", elems[idx]);
        }
        out.push(acc);
        return;
    }
    for i in start..=elems.len().saturating_sub(remaining) {
        chosen.push(i);
        emit_combinations(elems, remaining - 1, i + 1, chosen, empty, out);
        chosen.pop();
    }
}

/// Emits all `remaining`-entry maps in exact RFD0001 canonical order: lexicographically by
/// sorted `(key, value)` pairs (so `{0 -> false, 2 -> false}` precedes `{0 -> true, 1 -> false}`).
#[allow(clippy::too_many_arguments)]
fn emit_map_entries(
    keys: &[String],
    vals: &[String],
    cv: u32,
    remaining: usize,
    start_key: usize,
    chosen: &mut Vec<(usize, usize)>,
    empty: &str,
    out: &mut Vec<String>,
) {
    if remaining == 0 {
        let mut acc = empty.to_owned();
        for &(ki, vi) in chosen.iter() {
            acc = format!("(store {acc} {} (OptSome_{cv} {}))", keys[ki], vals[vi]);
        }
        out.push(acc);
        return;
    }
    for ki in start_key..=keys.len().saturating_sub(remaining) {
        for vi in 0..vals.len() {
            chosen.push((ki, vi));
            emit_map_entries(keys, vals, cv, remaining - 1, ki + 1, chosen, empty, out);
            chosen.pop();
        }
    }
}

#[derive(Clone)]
struct StepState {
    action: ActionId,
    args: Vec<(String, Ty, String)>,
    skolems: Vec<Skolem>,
    axioms: Vec<String>,
    has_unbounded_choose: bool,
    choose_defined: Vec<String>,
    eval_checks: Vec<EvalCheck>,
    guards: Vec<String>,
    typeok_locals: FxHashSet<LocalId>,
    local_bounds: FxHashMap<LocalId, (i64, i64)>,
    for_enabled: bool,
}

/// Converts a deterministic-total `Step` tree (`Yield`/`Let`/`If`/`Match`/`Any([one])`) into an
/// equivalent pure `Expr` so `encode.rs` emits one merged `Branch` instead of splitting arms.
fn det_step_to_expr(step: &Step) -> Option<Expr> {
    match step {
        Step::Yield(e) => Some(e.clone()),
        Step::Let { local, value, then } => {
            let body = det_step_to_expr(then)?;
            let ty = body.ty;
            let span = body.span;
            Some(Expr {
                kind: ExprKind::Let {
                    local: *local,
                    value: Box::new(value.clone()),
                    body: Box::new(body),
                },
                ty,
                span,
            })
        }
        Step::If { cond, then, otherwise } => {
            let t = det_step_to_expr(then)?;
            let o = det_step_to_expr(otherwise)?;
            let ty = t.ty;
            let span = cond.span;
            Some(Expr {
                kind: ExprKind::If {
                    cond: Box::new(cond.clone()),
                    then: Box::new(t),
                    otherwise: Box::new(o),
                },
                ty,
                span,
            })
        }
        Step::Match { scrutinee, arms } => {
            let mut earms = Vec::with_capacity(arms.len());
            let mut ty = None;
            for (pat, arm) in arms {
                let e = det_step_to_expr(arm)?;
                ty.get_or_insert(e.ty);
                earms.push((pat.clone(), e));
            }
            let ty = ty?;
            Some(Expr {
                kind: ExprKind::Match { scrutinee: Box::new(scrutinee.clone()), arms: earms },
                ty,
                span: scrutinee.span,
            })
        }
        Step::Any(bs) if bs.len() == 1 => det_step_to_expr(&bs[0]),
        _ => None,
    }
}

/// Conservative check that `step` (or any action it binds) may raise an evaluation error or invoke
/// `choose`/`enabled`, which must not be elided when slicing total continuations under `enabled()`.
fn step_may_eval_error_or_choose(p: &Program, step: &Step) -> bool {
    let expr_risky = |e: &Expr| -> bool {
        let mut risky = expr_may_eval_error(p, e, EvalCheckMode::ConstConcrete);
        if !risky {
            e.visit(&mut |n| {
                if matches!(n.kind, ExprKind::Choose { .. } | ExprKind::Enabled(..)) {
                    risky = true;
                }
            });
        }
        risky
    };
    let mut todo = vec![step];
    let mut seen = FxHashSet::default();
    while let Some(s) = todo.pop() {
        match s {
            Step::Yield(e) => {
                if expr_risky(e) {
                    return true;
                }
            }
            Step::Stop => {}
            Step::Let { value, then, .. } => {
                if expr_risky(value) {
                    return true;
                }
                todo.push(then);
            }
            Step::OneOf { domain, then, .. } => {
                if let Domain::Set(e) = domain
                    && expr_risky(e)
                {
                    return true;
                }
                todo.push(then);
            }
            Step::Random { .. } => return true,
            Step::Any(bs) => todo.extend(bs.iter()),
            Step::If { cond, then, otherwise } => {
                if expr_risky(cond) {
                    return true;
                }
                todo.push(then);
                todo.push(otherwise);
            }
            Step::Match { scrutinee, arms } => {
                if expr_risky(scrutinee) {
                    return true;
                }
                for (_, b) in arms {
                    todo.push(b);
                }
            }
            Step::Bind { action, args, then, .. } => {
                if args.iter().any(expr_risky) {
                    return true;
                }
                if seen.insert(*action) {
                    todo.push(&p.actions[action.index()].body);
                }
                todo.push(then);
            }
        }
    }
    false
}

fn guard_choose_defined(prior_guards: &[String], checks: Vec<String>, out: &mut Vec<String>) {
    let g = smt_and(prior_guards);
    for cd in checks {
        out.push(if g == "true" { cd } else { format!("(=> {g} {cd})") });
    }
}

fn guard_eval_checks(prior_guards: &[String], checks: Vec<EvalCheck>, out: &mut Vec<EvalCheck>) {
    let g = smt_and(prior_guards);
    for ev in checks {
        let smt = if g == "true" { ev.smt } else { format!("(=> {g} {})", ev.smt) };
        let simple_smt =
            ev.simple_smt.map(|s| if g == "true" { s } else { format!("(=> {g} {s})") });
        out.push(EvalCheck {
            reason: ev.reason,
            smt,
            simple_smt,
            span: ev.span,
            uncertain_order: ev.uncertain_order,
            map_dom_fn: ev.map_dom_fn,
        });
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum EvalCheckMode {
    /// Disabled (used for shadow short-circuit copies inside `any`/`all`).
    None,
    /// Partial operations for invariants/actions (`div`/`rem` by zero, `MIN / -1`, `MIN % -1`,
    /// duplicate map keys, slice/seq-index/seq-update bounds, empty `head`/`tail`/`min`/`max`).
    PartialOps,
    /// Constant definitions using abstract constants (`PartialOps` + map key presence).
    ConstAbstract,
    /// Concrete constant definitions (`ConstAbstract` + 64-bit signed `Add`/`Sub`/`Mul`/`Neg`
    /// overflow).
    ConstConcrete,
}

#[derive(Clone)]
enum ScopeFrame {
    Bound(String, String),
    Let(String, String),
    Guard(String),
    ShortCircuitGuard(String),
}

/// Abstract provenance of an expression for sound static map-key totality discharge.
#[derive(Clone)]
enum ValOrigin {
    /// The verified `State` parameter (`s_cur` or `s_next`).
    StateParam,
    /// Top-level field `fi` of the verified `State` parameter (`s_cur.<fi>` or `s_next.<fi>`).
    StateField(u32),
    /// Inner map obtained by indexing top-level 2D `State` map field `fi` with an in-range key.
    StateField2D(u32),
    /// A struct value whose fields carry known origins (e.g. `as_lock(self)`).
    StructFields(Vec<Option<ValOrigin>>),
    /// A map comprehension `{ k -> v for k: Type(dty) }` total on `dty`.
    TotalMapOnType(Ty),
}

struct ExprCtx<'a, 'p> {
    enc: &'a mut Encoder<'p>,
    locals: &'p [spock_ir::Local],
    env: FxHashMap<LocalId, String>,
    scope: Vec<ScopeFrame>,
    skolems: Vec<Skolem>,
    axioms: Vec<String>,
    has_unbounded_choose: bool,
    choose_defined: Vec<String>,
    eval_mode: EvalCheckMode,
    eval_checks: Vec<EvalCheck>,
    cur_span: Option<Span>,
    in_unordered_short_circuit: bool,
    typeok_locals: FxHashSet<LocalId>,
    local_bounds: FxHashMap<LocalId, (i64, i64)>,
    origins: FxHashMap<LocalId, ValOrigin>,
}

fn initial_state_origins(
    p: &Program,
    locals: &[spock_ir::Local],
    env: &FxHashMap<LocalId, String>,
) -> FxHashMap<LocalId, ValOrigin> {
    let mut origins = FxHashMap::default();
    for (&lid, name) in env {
        if (name == "s_cur" || name == "s_next")
            && matches!(p.tys[locals[lid.index()].ty.index()], Type::Def(tid) if tid == p.state)
        {
            origins.insert(lid, ValOrigin::StateParam);
        }
    }
    origins
}

impl<'a, 'p> ExprCtx<'a, 'p> {
    fn new(
        enc: &'a mut Encoder<'p>,
        locals: &'p [spock_ir::Local],
        env: FxHashMap<LocalId, String>,
    ) -> Self {
        let origins = initial_state_origins(enc.p, locals, &env);
        ExprCtx {
            enc,
            locals,
            env,
            scope: Vec::new(),
            skolems: Vec::new(),
            axioms: Vec::new(),
            has_unbounded_choose: false,
            choose_defined: Vec::new(),
            eval_mode: EvalCheckMode::PartialOps,
            eval_checks: Vec::new(),
            cur_span: None,
            in_unordered_short_circuit: false,
            typeok_locals: FxHashSet::default(),
            local_bounds: FxHashMap::default(),
            origins,
        }
    }

    fn with_typeok(
        enc: &'a mut Encoder<'p>,
        locals: &'p [spock_ir::Local],
        env: FxHashMap<LocalId, String>,
        typeok_locals: &FxHashSet<LocalId>,
        local_bounds: &FxHashMap<LocalId, (i64, i64)>,
    ) -> Self {
        let origins = initial_state_origins(enc.p, locals, &env);
        ExprCtx {
            enc,
            locals,
            env,
            scope: Vec::new(),
            skolems: Vec::new(),
            axioms: Vec::new(),
            has_unbounded_choose: false,
            choose_defined: Vec::new(),
            eval_mode: EvalCheckMode::PartialOps,
            eval_checks: Vec::new(),
            cur_span: None,
            in_unordered_short_circuit: false,
            typeok_locals: typeok_locals.clone(),
            local_bounds: local_bounds.clone(),
            origins,
        }
    }

    /// Declares a Skolem constant (or Skolem function over enclosing quantified/lambda binders)
    /// and returns the SMT term referencing it in the current scope.
    fn emit_skolem(&mut self, prefix: &str, ret_sort: String) -> String {
        let name = self.enc.fresh(prefix);
        let mut arg_names = Vec::new();
        let mut arg_sorts = Vec::new();
        for frame in &self.scope {
            if let ScopeFrame::Bound(v, s) = frame {
                arg_names.push(v.as_str());
                arg_sorts.push(s.clone());
            }
        }
        if arg_sorts.is_empty() {
            self.skolems.push(Skolem::constant(name.clone(), ret_sort));
            name
        } else {
            self.skolems.push(Skolem { name: name.clone(), args: arg_sorts, ret: ret_sort });
            format!("({name} {})", arg_names.join(" "))
        }
    }

    /// Records a top-level axiom, closing over any enclosing `let` bindings and quantified/lambda
    /// binders so every referenced SMT variable remains in scope.
    fn emit_axiom(&mut self, mut ax: String) {
        for frame in self.scope.iter().rev() {
            match frame {
                ScopeFrame::Let(v, init) => {
                    ax = format!("(let (({v} {init})) {ax})");
                }
                ScopeFrame::Bound(v, sort) => {
                    ax = format!("(forall (({v} {sort})) {ax})");
                }
                ScopeFrame::Guard(_) | ScopeFrame::ShortCircuitGuard(_) => {}
            }
        }
        self.axioms.push(ax);
    }

    /// Closes `cond` over any enclosing short-circuiting guards (`if`, `match`, `&&`, `||`, `==>`)
    /// and `let`/`forall` scopes.
    fn close_in_scope(&self, cond: String) -> String {
        self.close_in_scope_opts(cond, true)
    }

    fn close_in_scope_opts(&self, mut cond: String, include_sc: bool) -> String {
        for frame in self.scope.iter().rev() {
            match frame {
                ScopeFrame::Let(v, init) => {
                    cond = format!("(let (({v} {init})) {cond})");
                }
                ScopeFrame::Bound(v, sort) => {
                    cond = format!("(forall (({v} {sort})) {cond})");
                }
                ScopeFrame::Guard(g) => {
                    cond = format!("(=> {g} {cond})");
                }
                ScopeFrame::ShortCircuitGuard(g) => {
                    if include_sc {
                        cond = format!("(=> {g} {cond})");
                    }
                }
            }
        }
        cond
    }

    /// Computes the abstract origin of `e` (whether it refers to `s_cur`/`s_next`, a top-level
    /// field of it, a 2D map slice of it, a struct carrying such fields, or a total map
    /// comprehension).
    fn val_origin(&self, e: &Expr) -> Option<ValOrigin> {
        val_origin_in(
            self.enc,
            self.locals,
            &self.typeok_locals,
            &self.local_bounds,
            e,
            &self.origins,
            0,
        )
    }

    /// Returns the declared key type of top-level `State` field `fi` if it is a `Map`.
    fn state_map_field_key_ty(&self, fi: u32) -> Option<Ty> {
        state_map_field_key_ty_in(self.enc.p, fi)
    }

    /// Returns the inner key type of top-level 2D `State` field `fi` (`Map<K1, Map<K2, _>>`).
    fn state_map_field_inner_key_ty(&self, fi: u32) -> Option<Ty> {
        let TypeDefKind::Struct(fields) = &self.enc.p.types[self.enc.p.state.index()].kind else {
            return None;
        };
        let field = fields.get(fi as usize)?;
        let Type::Map(_, vty) = self.enc.p.tys[field.ty.index()] else { return None };
        match self.enc.p.tys[vty.index()] {
            Type::Map(k2, _) => Some(k2),
            _ => None,
        }
    }

    /// Returns true if `e` is guaranteed to denote a value satisfying `typeok(dst)`.
    fn expr_within_ty(&self, e: &Expr, dst: Ty) -> bool {
        expr_within_ty_in(self.enc, self.locals, &self.typeok_locals, &self.local_bounds, e, dst)
    }

    fn expr_int_bounds(&self, e: &Expr) -> Option<(i64, i64)> {
        expr_int_bounds_in(
            self.enc.p,
            &self.enc.const_ints,
            self.locals,
            &self.typeok_locals,
            &self.local_bounds,
            e,
        )
    }

    fn domain_int_bounds(&self, dom: &Domain) -> Option<(i64, i64)> {
        domain_int_bounds_in(
            self.enc.p,
            &self.enc.const_ints,
            self.locals,
            &self.typeok_locals,
            &self.local_bounds,
            dom,
        )
    }

    /// Records a `choose` witness-existence obligation, guarded by enclosing short-circuiting
    /// conditions (`if`, `match`, `&&`, `||`, `==>`) and closed over `let`/`forall` scopes.
    fn emit_choose_defined(&mut self, cond: String) {
        let closed = self.close_in_scope(cond);
        self.choose_defined.push(closed);
    }

    /// Records a well-definedness check for partial operations (division/remainder by zero,
    /// `MIN / -1`, `MIN % -1`, duplicate map keys, slice/index/update bounds, empty
    /// `head`/`tail`/`min`/`max`, map key presence).
    fn emit_eval_check(&mut self, reason: &str, cond: String) {
        self.emit_eval_check_with_dom(reason, cond, None);
    }

    fn emit_eval_check_with_dom(&mut self, reason: &str, cond: String, map_dom_fn: Option<String>) {
        if self.eval_mode != EvalCheckMode::None {
            let has_sc = self.scope.iter().any(|f| matches!(f, ScopeFrame::ShortCircuitGuard(_)));
            let simple_smt = (has_sc || self.in_unordered_short_circuit)
                .then(|| self.close_in_scope_opts(cond.clone(), false));
            let closed = self.close_in_scope_opts(cond, true);
            self.eval_checks.push(EvalCheck {
                reason: reason.to_owned(),
                smt: closed,
                simple_smt,
                span: self.cur_span,
                uncertain_order: self.in_unordered_short_circuit,
                map_dom_fn,
            });
        }
    }

    /// Records a 64-bit signed integer overflow check on `Add`/`Sub`/`Mul`/`Neg` when evaluating
    /// concrete constant definitions.
    fn emit_int_overflow_check(&mut self, cond: String) {
        if self.eval_mode == EvalCheckMode::ConstConcrete {
            let has_sc = self.scope.iter().any(|f| matches!(f, ScopeFrame::ShortCircuitGuard(_)));
            let simple_smt = (has_sc || self.in_unordered_short_circuit)
                .then(|| self.close_in_scope_opts(cond.clone(), false));
            let closed = self.close_in_scope_opts(cond, true);
            self.eval_checks.push(EvalCheck {
                reason: "integer overflow".to_owned(),
                smt: closed,
                simple_smt,
                span: self.cur_span,
                uncertain_order: self.in_unordered_short_circuit,
                map_dom_fn: None,
            });
        }
    }

    /// Builds the short-circuit guard for `any`/`all`/`choose` binders: "no earlier binder tuple
    /// in domain already decided this quantifier" in exact RFD0001 value order (`smt_value_lt`).
    /// Returns `None` if any binder type cannot be ordered in SMT (e.g. `Set<T>` or abstract sort).
    fn quant_short_circuit_guard(
        &mut self,
        exists: bool,
        binders: &[(LocalId, Domain)],
        bnames: &[String],
        btys: &[Ty],
        body: &Expr,
    ) -> Result<Option<String>, EncodeError> {
        if binders.is_empty() {
            return Ok(None);
        }
        let mut y_names = Vec::with_capacity(binders.len());
        let mut y_decls = Vec::with_capacity(binders.len());
        let mut y_dom_conds = Vec::new();
        let mut lt_parts = Vec::with_capacity(binders.len());
        let mut eq_prefix = Vec::with_capacity(binders.len());
        let saved_mode = self.eval_mode;
        let saved_choose_len = self.choose_defined.len();
        let saved_skolem_len = self.skolems.len();
        let saved_axiom_len = self.axioms.len();
        let scope_len = self.scope.len();
        self.eval_mode = EvalCheckMode::None;
        let dom_res = (|| -> Result<bool, EncodeError> {
            for (i, ((_, dom), (&bty, bname))) in
                binders.iter().zip(btys.iter().zip(bnames.iter())).enumerate()
            {
                let y = self.enc.fresh("qs");
                let Some(lt) = self.enc.smt_value_lt(bty, &y, bname) else {
                    return Ok(false);
                };
                let ysort = self.enc.sort(bty);
                self.scope.push(ScopeFrame::Bound(y.clone(), ysort.clone()));
                let yd = self.in_domain(&y, bty, dom)?;
                if yd != "true" {
                    y_dom_conds.push(yd);
                }
                let mut disj_term = eq_prefix.clone();
                disj_term.push(lt);
                lt_parts.push(smt_and(&disj_term));
                if i + 1 < binders.len() {
                    eq_prefix.push(format!("(= {y} {bname})"));
                }
                y_decls.push(format!("({y} {ysort})"));
                y_names.push(y);
            }
            Ok(true)
        })();
        let dom_ok = match dom_res {
            Ok(ok) => ok,
            Err(err) => {
                self.scope.truncate(scope_len);
                self.eval_mode = saved_mode;
                self.choose_defined.truncate(saved_choose_len);
                self.skolems.truncate(saved_skolem_len);
                self.axioms.truncate(saved_axiom_len);
                return Err(err);
            }
        };
        if !dom_ok {
            self.scope.truncate(scope_len);
            self.eval_mode = saved_mode;
            self.choose_defined.truncate(saved_choose_len);
            self.skolems.truncate(saved_skolem_len);
            self.axioms.truncate(saved_axiom_len);
            return Ok(None);
        }
        let lex_lt = smt_or(&lt_parts);
        let mut saved_env = Vec::with_capacity(binders.len());
        for ((lid, _), y) in binders.iter().zip(y_names.iter()) {
            saved_env.push((*lid, self.env.insert(*lid, y.clone())));
        }
        let body_y_res = self.expr(body);
        self.scope.truncate(scope_len);
        for (lid, prev) in saved_env.into_iter().rev() {
            match prev {
                Some(old) => {
                    self.env.insert(lid, old);
                }
                None => {
                    self.env.remove(&lid);
                }
            }
        }
        self.eval_mode = saved_mode;
        self.choose_defined.truncate(saved_choose_len);
        let has_new_skolems = self.skolems.len() > saved_skolem_len;
        if has_new_skolems {
            // If `body` introduced fresh Skolems, bail out safely instead of leaving dangling refs.
            self.skolems.truncate(saved_skolem_len);
            self.axioms.truncate(saved_axiom_len);
            return Ok(None);
        }
        let body_y = body_y_res?;
        let mut premise = y_dom_conds;
        premise.push(lex_lt);
        let not_decided = if exists { format!("(not {body_y})") } else { body_y };
        Ok(Some(format!(
            "(forall ({}) (=> {} {not_decided}))",
            y_decls.join(" "),
            smt_and(&premise),
        )))
    }

    /// Emits evaluation well-definedness checks for `choose local in domain { body }` under
    /// `spock_engine`'s deterministic least-element short-circuiting (`wd(body(x))` only when no
    /// `y < x` in `domain` already satisfies `body(y)`).
    fn emit_choose_body_eval_checks(
        &mut self,
        local: LocalId,
        lty: Ty,
        domain: &Domain,
        body: &Expr,
    ) -> Result<(), EncodeError> {
        if self.eval_mode == EvalCheckMode::None
            || !expr_may_eval_error(self.enc.p, body, self.eval_mode)
        {
            return Ok(());
        }
        let q = self.enc.fresh("chq");
        let qsort = self.enc.sort(lty);
        let dom_tok = self.domain_binds_typeok(local, domain);
        let scope_len = self.scope.len();
        self.scope.push(ScopeFrame::Bound(q.clone(), qsort));
        let saved_mode = self.eval_mode;
        self.eval_mode = EvalCheckMode::None;
        let in_d = self.in_domain(&q, lty, domain);
        self.eval_mode = saved_mode;
        let in_d = match in_d {
            Ok(v) => v,
            Err(err) => {
                self.scope.truncate(scope_len);
                return Err(err);
            }
        };
        if in_d != "true" {
            self.scope.push(ScopeFrame::Guard(in_d));
        }
        let prev_env = self.env.insert(local, q.clone());
        let had_tok = if dom_tok {
            !self.typeok_locals.insert(local)
        } else {
            self.typeok_locals.remove(&local)
        };
        let saved_unordered = self.in_unordered_short_circuit;
        let binders = [(local, domain.clone())];
        let bnames = [q];
        let btys = [lty];
        if let Some(sc_guard) =
            self.quant_short_circuit_guard(true, &binders, &bnames, &btys, body)?
        {
            self.scope.push(ScopeFrame::ShortCircuitGuard(sc_guard));
        } else {
            self.in_unordered_short_circuit = true;
        }
        let saved_skolem_len = self.skolems.len();
        let saved_axiom_len = self.axioms.len();
        let saved_choose_len = self.choose_defined.len();
        let res = self.expr(body);
        self.skolems.truncate(saved_skolem_len);
        self.axioms.truncate(saved_axiom_len);
        self.choose_defined.truncate(saved_choose_len);
        self.in_unordered_short_circuit = saved_unordered;
        self.scope.truncate(scope_len);
        if had_tok {
            self.typeok_locals.insert(local);
        } else {
            self.typeok_locals.remove(&local);
        }
        match prev_env {
            Some(old) => {
                self.env.insert(local, old);
            }
            None => {
                self.env.remove(&local);
            }
        }
        res?;
        Ok(())
    }

    /// Emits an array term representing `var: key_sort -> body: val_sort`.
    /// Uses Z3's `(lambda ...)` extension when targeting Z3, and a standard SMT-LIB2 Skolem
    /// array with a pointwise `forall` axiom when targeting `cvc5`.
    fn emit_array_lambda(
        &mut self,
        key_sort: &str,
        val_sort: &str,
        var: &str,
        body: String,
    ) -> String {
        if !self.enc.standard_smt {
            return format!("(lambda (({var} {key_sort})) {body})");
        }
        let arr_sort = format!("(Array {key_sort} {val_sort})");
        let arr = self.emit_skolem("arr", arr_sort);
        self.emit_axiom(format!(
            "(forall (({var} {key_sort})) (! (= (select {arr} {var}) {body}) :pattern ((select {arr} {var}))))"
        ));
        arr
    }

    /// Emits a pointwise boolean set operation (`|`, `&`, `-`) on two `(Array E Bool)` terms.
    fn emit_set_binop(&mut self, op: SetBinOp, elem_ty: Ty, sa: &str, sb: &str) -> String {
        if !self.enc.standard_smt {
            return match op {
                SetBinOp::Union => format!("((_ map or) {sa} {sb})"),
                SetBinOp::Intersect => format!("((_ map and) {sa} {sb})"),
                SetBinOp::Diff => format!("((_ map and) {sa} ((_ map not) {sb}))"),
            };
        }
        let es = self.enc.sort(elem_ty);
        let x = self.enc.fresh("u");
        let body = match op {
            SetBinOp::Union => format!("(or (select {sa} {x}) (select {sb} {x}))"),
            SetBinOp::Intersect => format!("(and (select {sa} {x}) (select {sb} {x}))"),
            SetBinOp::Diff => format!("(and (select {sa} {x}) (not (select {sb} {x})))"),
        };
        self.emit_array_lambda(&es, "Bool", &x, body)
    }

    /// Conservative check that `e` is provably `TypeOK` for its own static type `e.ty` under
    /// `self.typeok_locals` — never trusting unverified `State`-typed bindings or narrowing
    /// coercions (e.g. `Int -> 0..=2`, `Set<Int> -> Set<0..=2>`).
    fn expr_is_typeok(&self, e: &Expr) -> bool {
        expr_is_typeok_in(self.enc.p, &self.enc.const_ints, self.locals, e, &self.typeok_locals)
    }

    fn domain_binds_typeok(&self, lid: LocalId, dom: &Domain) -> bool {
        domain_binds_typeok_in(
            self.enc.p,
            &self.enc.const_ints,
            self.locals,
            lid,
            dom,
            &self.typeok_locals,
        )
    }

    /// Encodes a `Step::Yield(expr)` as both a full `State` term (for `written_fields` /
    /// `enabled(...)`) and, whenever `expr` is a `State { ... }` struct literal, top-level field
    /// update `Self { ..base, ... }`, or `State`-typed local, direct per-field SMT expressions so
    /// state transitions avoid constructing `(mk_T_... ...)` datatype terms.
    fn encode_yield_state(
        &mut self,
        expr: &Expr,
    ) -> Result<(String, Option<Vec<String>>), EncodeError> {
        let state_id = self.enc.p.state;
        let TypeDefKind::Struct(state_fields) = &self.enc.p.types[state_id.index()].kind else {
            return Ok((self.expr(expr)?, None));
        };
        let nfields = state_fields.len();
        if nfields == 0 {
            return Ok((self.expr(expr)?, None));
        }
        match &expr.kind {
            ExprKind::Struct(tid, field_exprs) if *tid == state_id => {
                let mut fields = Vec::with_capacity(nfields);
                for fe in field_exprs {
                    fields.push(self.expr(fe)?);
                }
                let next = format!("(mk_T_{} {})", state_id.0, fields.join(" "));
                Ok((next, Some(fields)))
            }
            ExprKind::Update { base, updates }
                if matches!(self.enc.p.tys[base.ty.index()], Type::Def(d) if d == state_id)
                    && updates
                        .iter()
                        .all(|(p, _)| matches!(p.first(), Some(PathStep::Field(_)))) =>
            {
                let base_smt = self.expr(base)?;
                let mut fields: Vec<String> =
                    (0..nfields).map(|i| format!("(T_{}_f{i} {base_smt})", state_id.0)).collect();
                let field_tys: Vec<Ty> = state_fields.iter().map(|f| f.ty).collect();
                for (path, val_expr) in updates {
                    let Some(PathStep::Field(fi)) = path.first() else { unreachable!() };
                    let val = self.expr(val_expr)?;
                    let cur = fields[*fi as usize].clone();
                    fields[*fi as usize] =
                        self.apply_update(cur, field_tys[*fi as usize], &path[1..], val)?;
                }
                let next = format!("(mk_T_{} {})", state_id.0, fields.join(" "));
                Ok((next, Some(fields)))
            }
            ExprKind::Local(_) if matches!(self.enc.p.tys[expr.ty.index()], Type::Def(d) if d == state_id) =>
            {
                let base_smt = self.expr(expr)?;
                let fields: Vec<String> =
                    (0..nfields).map(|i| format!("(T_{}_f{i} {base_smt})", state_id.0)).collect();
                Ok((base_smt, Some(fields)))
            }
            _ => Ok((self.expr(expr)?, None)),
        }
    }

    fn expr(&mut self, e: &Expr) -> Result<String, EncodeError> {
        let prev_span = self.cur_span;
        self.cur_span = Some(e.span);
        let res = self.expr_inner(e);
        self.cur_span = prev_span;
        res
    }

    fn expr_inner(&mut self, e: &Expr) -> Result<String, EncodeError> {
        match &e.kind {
            ExprKind::Bool(b) => Ok(b.to_string()),
            ExprKind::BitVec(bv) => Ok(smt_bitvec(*bv)),
            ExprKind::Int(n) => Ok(smt_int(*n)),
            ExprKind::Char(c) => Ok((*c as u32).to_string()),
            ExprKind::Str(s) => smt_string_checked(s, Some(e.span)),
            ExprKind::Float(v) => {
                if v.ty == spock_ir::float::FloatType::F8 {
                    return Err(EncodeError::new(
                        "SMT does not support f8 (OCP E4M3FN) yet; use f16, f32, or f64",
                        Some(e.span),
                    ));
                }
                Ok(smt_float(*v))
            }
            ExprKind::Rational(r) => Ok(smt_rational(*r)),
            ExprKind::Atom(tid, a) => Ok(format!("T_{}_a{a}", tid.0)),
            ExprKind::Const(id) => Ok(format!("c_{}", id.0)),
            ExprKind::Local(id) => Ok(self.env.get(id).cloned().expect("local bound before use")),
            ExprKind::Field(base, fi) => {
                let Type::Def(tid) = self.enc.p.tys[base.ty.index()] else { unreachable!() };
                let b = self.expr(base)?;
                Ok(format!("(T_{}_f{fi} {b})", tid.0))
            }
            ExprKind::Component(base, ci) => {
                let b = self.expr(base)?;
                Ok(format!("(tup_{}_{ci} {b})", self.enc.canon(base.ty).0))
            }
            ExprKind::Index(base, key) => {
                let b = self.expr(base)?;
                let k = self.expr(key)?;
                match &self.enc.p.tys[base.ty.index()] {
                    Type::Map(_, v) => {
                        let cv = self.enc.canon(*v).0;
                        match self.val_origin(base) {
                            Some(ValOrigin::TotalMapOnType(dty))
                                if self.expr_within_ty(key, dty) => {}
                            Some(ValOrigin::StateField(fi))
                                if self
                                    .state_map_field_key_ty(fi)
                                    .is_some_and(|kty| self.expr_within_ty(key, kty)) =>
                            {
                                self.emit_eval_check_with_dom(
                                    "the key isn't in the map",
                                    format!("((_ is OptSome_{cv}) (select {b} {k}))"),
                                    Some(format!("dom_f{fi}")),
                                );
                            }
                            Some(ValOrigin::StateField2D(fi))
                                if self
                                    .state_map_field_inner_key_ty(fi)
                                    .is_some_and(|kty| self.expr_within_ty(key, kty)) =>
                            {
                                self.emit_eval_check_with_dom(
                                    "the key isn't in the map",
                                    format!("((_ is OptSome_{cv}) (select {b} {k}))"),
                                    Some(format!("dom2_f{fi}")),
                                );
                            }
                            _ => {
                                self.emit_eval_check(
                                    "the key isn't in the map",
                                    format!("((_ is OptSome_{cv}) (select {b} {k}))"),
                                );
                            }
                        }
                        Ok(format!("(opt_val_{cv} (select {b} {k}))"))
                    }
                    Type::Seq(_) => {
                        self.emit_eval_check(
                            "index out of range for sequence",
                            format!("(and (<= 0 {k}) (< {k} (seq.len {b})))"),
                        );
                        Ok(format!("(seq.nth {b} {k})"))
                    }
                    _ => unreachable!("index on non-map/seq"),
                }
            }
            ExprKind::Unary(op, inner) => {
                let x = self.expr(inner)?;
                match op {
                    UnOp::Not => Ok(format!("(not {x})")),
                    UnOp::Neg => {
                        self.emit_int_overflow_check(format!(
                            "(not (= {x} (- 9223372036854775808)))"
                        ));
                        Ok(format!("(- {x})"))
                    }
                }
            }
            ExprKind::Binary(BinOp::Union, a, b) => {
                // Lower `s | {e1, ..}` and `{e1, ..} | s` directly to `(store ... true)` chains:
                // standard SMT-LIB2 (works in both Z3 and cvc5), faster than `(_ map or)`, and
                // avoids Z3 5.4.1's incomplete model completion on `(_ map or)`.
                if let ExprKind::Set(elems) = &b.kind {
                    let mut acc = self.expr(a)?;
                    for el in elems {
                        let se = self.expr(el)?;
                        acc = format!("(store {acc} {se} true)");
                    }
                    return Ok(acc);
                }
                if let ExprKind::Set(elems) = &a.kind {
                    let mut acc = self.expr(b)?;
                    for el in elems {
                        let se = self.expr(el)?;
                        acc = format!("(store {acc} {se} true)");
                    }
                    return Ok(acc);
                }
                let sa = self.expr(a)?;
                let sb = self.expr(b)?;
                let Type::Set(et) = self.enc.p.tys[a.ty.index()] else { unreachable!() };
                Ok(self.emit_set_binop(SetBinOp::Union, et, &sa, &sb))
            }
            ExprKind::Binary(BinOp::Diff, a, b) => {
                // Lower `s - {e1, ..}` directly to `(store ... false)` chains.
                if let ExprKind::Set(elems) = &b.kind {
                    let mut acc = self.expr(a)?;
                    for el in elems {
                        let se = self.expr(el)?;
                        acc = format!("(store {acc} {se} false)");
                    }
                    return Ok(acc);
                }
                let sa = self.expr(a)?;
                let sb = self.expr(b)?;
                let Type::Set(et) = self.enc.p.tys[a.ty.index()] else { unreachable!() };
                Ok(self.emit_set_binop(SetBinOp::Diff, et, &sa, &sb))
            }
            ExprKind::Binary(BinOp::In, a, b) => {
                let sa = self.expr(a)?;
                self.encode_set_member(&sa, a.ty, b)
            }
            ExprKind::Binary(BinOp::And, a, b) => {
                let sa = self.expr(a)?;
                self.scope.push(ScopeFrame::Guard(sa.clone()));
                let sb = self.expr(b);
                self.scope.pop();
                Ok(format!("(and {sa} {})", sb?))
            }
            ExprKind::Binary(BinOp::Or, a, b) => {
                let sa = self.expr(a)?;
                self.scope.push(ScopeFrame::Guard(format!("(not {sa})")));
                let sb = self.expr(b);
                self.scope.pop();
                Ok(format!("(or {sa} {})", sb?))
            }
            ExprKind::Binary(BinOp::Implies, a, b) => {
                let sa = self.expr(a)?;
                self.scope.push(ScopeFrame::Guard(sa.clone()));
                let sb = self.expr(b);
                self.scope.pop();
                Ok(format!("(=> {sa} {})", sb?))
            }
            ExprKind::Binary(op, a, b) => {
                // Fast exact emptiness check: `s.is_empty()` lowers to `s.len() == 0`, which works
                // on any `Set<T>` / `Map<K, V>` (including unbounded `Set<Int>`) without `.len()`.
                if let Some(empty_smt) = self.try_encode_len_zero_cmp(*op, a, b)? {
                    return Ok(empty_smt);
                }
                let sa = self.expr(a)?;
                let sb = self.expr(b)?;
                Ok(match op {
                    BinOp::And => format!("(and {sa} {sb})"),
                    BinOp::Or => format!("(or {sa} {sb})"),
                    BinOp::Implies => format!("(=> {sa} {sb})"),
                    BinOp::Eq | BinOp::Ne => {
                        let eq = if let Type::Set(et) = self.enc.p.tys[a.ty.index()]
                            && let Some(elems) =
                                self.enc.exact_sort_elements(et, 16).or_else(|| {
                                    (self.expr_is_typeok(a)
                                        && self.expr_is_typeok(b)
                                        && ty_within(self.enc.p, &self.enc.const_ints, b.ty, a.ty))
                                    .then(|| self.enc.domain_type_elements(et, 16))
                                    .flatten()
                                }) {
                            let conds: Vec<String> = elems
                                .into_iter()
                                .map(|el| format!("(= (select {sa} {el}) (select {sb} {el}))"))
                                .collect();
                            smt_and(&conds)
                        } else {
                            format!("(= {sa} {sb})")
                        };
                        if *op == BinOp::Ne { format!("(not {eq})") } else { eq }
                    }
                    BinOp::Lt => format!("(< {sa} {sb})"),
                    BinOp::Le => format!("(<= {sa} {sb})"),
                    BinOp::Gt => format!("(> {sa} {sb})"),
                    BinOp::Ge => format!("(>= {sa} {sb})"),
                    BinOp::Add => {
                        let res = format!("(+ {sa} {sb})");
                        self.emit_int_overflow_check(format!(
                            "(and (<= (- 9223372036854775808) {res}) (<= {res} 9223372036854775807))"
                        ));
                        res
                    }
                    BinOp::Sub => {
                        let res = format!("(- {sa} {sb})");
                        self.emit_int_overflow_check(format!(
                            "(and (<= (- 9223372036854775808) {res}) (<= {res} 9223372036854775807))"
                        ));
                        res
                    }
                    BinOp::Mul => {
                        let res = format!("(* {sa} {sb})");
                        self.emit_int_overflow_check(format!(
                            "(and (<= (- 9223372036854775808) {res}) (<= {res} 9223372036854775807))"
                        ));
                        res
                    }
                    BinOp::Div => {
                        self.emit_eval_check("division by zero", format!("(not (= {sb} 0))"));
                        self.emit_int_overflow_check(format!(
                            "(not (and (= {sa} (- 9223372036854775808)) (= {sb} (- 1))))"
                        ));
                        format!("(spock_div {sa} {sb})")
                    }
                    BinOp::Rem => {
                        self.emit_eval_check("division by zero", format!("(not (= {sb} 0))"));
                        self.emit_int_overflow_check(format!(
                            "(not (and (= {sa} (- 9223372036854775808)) (= {sb} (- 1))))"
                        ));
                        format!("(spock_rem {sa} {sb})")
                    }
                    BinOp::Union => {
                        let Type::Set(et) = self.enc.p.tys[a.ty.index()] else { unreachable!() };
                        self.emit_set_binop(SetBinOp::Union, et, &sa, &sb)
                    }
                    BinOp::Intersect => {
                        let Type::Set(et) = self.enc.p.tys[a.ty.index()] else { unreachable!() };
                        self.emit_set_binop(SetBinOp::Intersect, et, &sa, &sb)
                    }
                    BinOp::Diff => {
                        let Type::Set(et) = self.enc.p.tys[a.ty.index()] else { unreachable!() };
                        self.emit_set_binop(SetBinOp::Diff, et, &sa, &sb)
                    }
                    BinOp::In => format!("(select {sb} {sa})"),
                    BinOp::Subset => {
                        let Type::Set(et) = self.enc.p.tys[a.ty.index()] else { unreachable!() };
                        if let Some(elems) = self.enc.exact_sort_elements(et, 16).or_else(|| {
                            (self.expr_is_typeok(a) && self.expr_is_typeok(b))
                                .then(|| self.enc.domain_type_elements(et, 16))
                                .flatten()
                        }) {
                            let conds: Vec<String> = elems
                                .into_iter()
                                .map(|el| format!("(=> (select {sa} {el}) (select {sb} {el}))"))
                                .collect();
                            smt_and(&conds)
                        } else {
                            let es = self.enc.sort(et);
                            let v = self.enc.fresh("x");
                            format!(
                                "(forall (({v} {es})) (=> (select {sa} {v}) (select {sb} {v})))"
                            )
                        }
                    }
                    BinOp::Concat => format!("(seq.++ {sa} {sb})"),
                })
            }
            ExprKind::Builtin(b, args) => self.builtin(*b, args, e.ty, e.span),
            ExprKind::Call(fid, args) => {
                let callee = &self.enc.p.fns[fid.index()];
                let mut evaled = Vec::with_capacity(args.len());
                let mut arg_tok = Vec::with_capacity(args.len());
                let mut arg_origins = Vec::with_capacity(args.len());
                let mut arg_bounds = Vec::with_capacity(args.len());
                for (i, a) in args.iter().enumerate() {
                    let param_ty = callee.locals[i].ty;
                    arg_tok.push(self.expr_within_ty(a, param_ty));
                    arg_origins.push(self.val_origin(a));
                    arg_bounds.push(self.expr_int_bounds(a));
                    evaled.push(self.expr(a)?);
                }
                self.call_fn(*fid, evaled, &arg_tok, &arg_origins, &arg_bounds)
            }
            ExprKind::If { cond, then, otherwise } => {
                let c = self.expr(cond)?;
                self.scope.push(ScopeFrame::Guard(c.clone()));
                let t = self.expr(then);
                self.scope.pop();
                let t = t?;
                self.scope.push(ScopeFrame::Guard(format!("(not {c})")));
                let o = self.expr(otherwise);
                self.scope.pop();
                Ok(format!("(ite {c} {t} {})", o?))
            }
            ExprKind::Match { scrutinee, arms } => {
                let scr = self.expr(scrutinee)?;
                let sname = self.enc.fresh("m");
                self.scope.push(ScopeFrame::Let(sname.clone(), scr.clone()));
                // Compute each arm's reachability condition forward (`cond_i /\ !cond_0 /\ ...`)
                // so `choose_defined` inside an arm is guarded by the arm actually matching.
                let mut arm_conds = Vec::with_capacity(arms.len());
                let mut arm_envs = Vec::with_capacity(arms.len());
                let mut prior_missed = Vec::new();
                for (pat, _) in arms {
                    let mut arm_env = self.env.clone();
                    let cond = self.enc.pattern_match(pat, &sname, scrutinee.ty, &mut arm_env)?;
                    let mut reach = prior_missed.clone();
                    if cond != "true" {
                        reach.push(cond.clone());
                    }
                    arm_conds.push((cond.clone(), smt_and(&reach)));
                    arm_envs.push(arm_env);
                    if cond != "true" {
                        prior_missed.push(format!("(not {cond})"));
                    } else {
                        prior_missed.push("false".to_owned());
                    }
                }
                let mut acc = None;
                for ((_, body), ((cond, reach), arm_env)) in
                    arms.iter().zip(arm_conds.into_iter().zip(arm_envs)).rev()
                {
                    let saved = std::mem::replace(&mut self.env, arm_env);
                    self.scope.push(ScopeFrame::Guard(reach));
                    let b = self.expr(body);
                    self.scope.pop();
                    self.env = saved;
                    let b = b?;
                    acc = Some(match acc {
                        None => b,
                        Some(_) if cond == "true" => b,
                        Some(rest) => format!("(ite {cond} {b} {rest})"),
                    });
                }
                self.scope.pop();
                let acc =
                    acc.ok_or_else(|| EncodeError::new("a match with no arms", Some(e.span)))?;
                Ok(format!("(let (({sname} {scr})) {acc})"))
            }
            ExprKind::Let { local, value, body } => {
                let val_typeok = self.expr_within_ty(value, self.locals[local.index()].ty);
                let val_origin = self.val_origin(value);
                let val_bounds = self.expr_int_bounds(value);
                let v = self.expr(value)?;
                let vname = self.enc.fresh("l");
                self.scope.push(ScopeFrame::Let(vname.clone(), v.clone()));
                let prev = self.env.insert(*local, vname.clone());
                let prev_origin = match val_origin {
                    Some(o) => self.origins.insert(*local, o),
                    None => self.origins.remove(local),
                };
                let prev_bounds = match val_bounds {
                    Some(b) => self.local_bounds.insert(*local, b),
                    None => self.local_bounds.remove(local),
                };
                let had_tok = if val_typeok {
                    !self.typeok_locals.insert(*local)
                } else {
                    self.typeok_locals.remove(local)
                };
                let b = self.expr(body);
                if had_tok {
                    self.typeok_locals.insert(*local);
                } else {
                    self.typeok_locals.remove(local);
                }
                match prev_bounds {
                    Some(b) => {
                        self.local_bounds.insert(*local, b);
                    }
                    None => {
                        self.local_bounds.remove(local);
                    }
                }
                match prev_origin {
                    Some(o) => {
                        self.origins.insert(*local, o);
                    }
                    None => {
                        self.origins.remove(local);
                    }
                }
                match prev {
                    Some(old) => {
                        self.env.insert(*local, old);
                    }
                    None => {
                        self.env.remove(local);
                    }
                }
                self.scope.pop();
                let b = b?;
                Ok(format!("(let (({vname} {v})) {b})"))
            }
            ExprKind::Struct(tid, fields) => {
                if fields.is_empty() {
                    return Ok(format!("mk_T_{}", tid.0));
                }
                let mut parts = Vec::with_capacity(fields.len());
                for f in fields {
                    parts.push(self.expr(f)?);
                }
                Ok(format!("(mk_T_{} {})", tid.0, parts.join(" ")))
            }
            ExprKind::Ctor(tid, ci, fields) => {
                if fields.is_empty() {
                    return Ok(format!("T_{}_c{ci}", tid.0));
                }
                let mut parts = Vec::with_capacity(fields.len());
                for f in fields {
                    parts.push(self.expr(f)?);
                }
                Ok(format!("(T_{}_c{ci} {})", tid.0, parts.join(" ")))
            }
            ExprKind::Tuple(elems) => {
                let ct = self.enc.canon(e.ty).0;
                if elems.is_empty() {
                    return Ok(format!("mk_Tup_{ct}"));
                }
                let mut parts = Vec::with_capacity(elems.len());
                for el in elems {
                    parts.push(self.expr(el)?);
                }
                Ok(format!("(mk_Tup_{ct} {})", parts.join(" ")))
            }
            ExprKind::Set(elems) => {
                let sort = self.enc.sort(e.ty);
                let mut acc = format!("((as const {sort}) false)");
                for el in elems {
                    let v = self.expr(el)?;
                    acc = format!("(store {acc} {v} true)");
                }
                Ok(acc)
            }
            ExprKind::Seq(elems) => {
                if elems.is_empty() {
                    let sort = self.enc.sort(e.ty);
                    return Ok(format!("(as seq.empty {sort})"));
                }
                let mut units = Vec::with_capacity(elems.len());
                for el in elems {
                    let v = self.expr(el)?;
                    units.push(format!("(seq.unit {v})"));
                }
                if units.len() == 1
                    && let Some(unit) = units.pop()
                {
                    Ok(unit)
                } else {
                    Ok(format!("(seq.++ {})", units.join(" ")))
                }
            }
            ExprKind::Map(pairs) => {
                let Type::Map(_, vty) = self.enc.p.tys[e.ty.index()] else { unreachable!() };
                let cv = self.enc.canon(vty).0;
                let sort = self.enc.sort(e.ty);
                let mut acc = format!("((as const {sort}) OptNone_{cv})");
                let mut seen_keys: Vec<String> = Vec::with_capacity(pairs.len());
                for (k, v) in pairs {
                    let sk = self.expr(k)?;
                    let sv = self.expr(v)?;
                    for prev_k in &seen_keys {
                        self.emit_eval_check(
                            "the map literal has the same key twice",
                            format!("(not (= {prev_k} {sk}))"),
                        );
                    }
                    seen_keys.push(sk.clone());
                    acc = format!("(store {acc} {sk} (OptSome_{cv} {sv}))");
                }
                Ok(acc)
            }
            ExprKind::Update { base, updates } => {
                let mut cur = self.expr(base)?;
                for (path, val_expr) in updates {
                    let val = self.expr(val_expr)?;
                    cur = self.apply_update(cur, base.ty, path, val)?;
                }
                Ok(cur)
            }
            ExprKind::Quant { exists, binders, body } => {
                // Desugar multi-binder quantifiers whose inner domains or body may error into
                // nested single-binder quantifiers, matching `spock_engine`'s `nest()` order:
                // each later domain sees the earlier binders and is covered by the outer
                // short-circuit guard.
                if self.eval_mode != EvalCheckMode::None
                    && binders.len() > 1
                    && (binders[1..].iter().any(|(_, d)| {
                        matches!(
                            d,
                            Domain::Set(s) if expr_may_eval_error(self.enc.p, s, self.eval_mode)
                        )
                    }) || expr_may_eval_error(self.enc.p, body, self.eval_mode))
                {
                    let inner = Expr {
                        kind: ExprKind::Quant {
                            exists: *exists,
                            binders: binders[1..].to_vec(),
                            body: body.clone(),
                        },
                        ty: e.ty,
                        span: e.span,
                    };
                    let nested = Expr {
                        kind: ExprKind::Quant {
                            exists: *exists,
                            binders: vec![binders[0].clone()],
                            body: Box::new(inner),
                        },
                        ty: e.ty,
                        span: e.span,
                    };
                    return self.expr(&nested);
                }
                let mut decls = Vec::with_capacity(binders.len());
                let mut bnames = Vec::with_capacity(binders.len());
                let mut btys = Vec::with_capacity(binders.len());
                let mut conds = Vec::new();
                let mut saved = Vec::with_capacity(binders.len());
                let mut saved_tok = Vec::with_capacity(binders.len());
                let mut saved_bounds = Vec::with_capacity(binders.len());
                let scope_len = self.scope.len();
                for (lid, dom) in binders {
                    let bname = self.enc.fresh("q");
                    let bty = self.locals[lid.index()].ty;
                    let bsort = self.enc.sort(bty);
                    let dom_tok = self.domain_binds_typeok(*lid, dom);
                    let dom_bounds = self.domain_int_bounds(dom);
                    self.scope.push(ScopeFrame::Bound(bname.clone(), bsort.clone()));
                    let c = self.in_domain(&bname, bty, dom);
                    let c = match c {
                        Ok(v) => v,
                        Err(err) => {
                            self.scope.truncate(scope_len);
                            return Err(err);
                        }
                    };
                    if c != "true" {
                        conds.push(c.clone());
                    }
                    decls.push(format!("({bname} {bsort})"));
                    bnames.push(bname.clone());
                    btys.push(bty);
                    if c != "true" {
                        self.scope.push(ScopeFrame::Guard(c));
                    }
                    let had_tok = if dom_tok {
                        !self.typeok_locals.insert(*lid)
                    } else {
                        self.typeok_locals.remove(lid)
                    };
                    let prev_bounds = match dom_bounds {
                        Some(b) => self.local_bounds.insert(*lid, b),
                        None => self.local_bounds.remove(lid),
                    };
                    saved_tok.push((*lid, had_tok));
                    saved_bounds.push((*lid, prev_bounds));
                    saved.push((*lid, self.env.insert(*lid, bname)));
                }
                let saved_unordered = self.in_unordered_short_circuit;
                if self.eval_mode != EvalCheckMode::None
                    && expr_may_eval_error(self.enc.p, body, self.eval_mode)
                {
                    if let Some(short_circuit_guard) =
                        self.quant_short_circuit_guard(*exists, binders, &bnames, &btys, body)?
                    {
                        self.scope.push(ScopeFrame::ShortCircuitGuard(short_circuit_guard));
                    } else {
                        self.in_unordered_short_circuit = true;
                    }
                }
                let b = self.expr(body);
                self.in_unordered_short_circuit = saved_unordered;
                self.scope.truncate(scope_len);
                for (lid, prev_bounds) in saved_bounds.into_iter().rev() {
                    match prev_bounds {
                        Some(b) => {
                            self.local_bounds.insert(lid, b);
                        }
                        None => {
                            self.local_bounds.remove(&lid);
                        }
                    }
                }
                for (lid, had_tok) in saved_tok.into_iter().rev() {
                    if had_tok {
                        self.typeok_locals.insert(lid);
                    } else {
                        self.typeok_locals.remove(&lid);
                    }
                }
                for (lid, prev) in saved.into_iter().rev() {
                    match prev {
                        Some(old) => {
                            self.env.insert(lid, old);
                        }
                        None => {
                            self.env.remove(&lid);
                        }
                    }
                }
                let b = b?;
                let q = if *exists { "exists" } else { "forall" };
                let inner = if conds.is_empty() {
                    b
                } else if *exists {
                    format!("(and {} {b})", smt_and(&conds))
                } else {
                    format!("(=> {} {b})", smt_and(&conds))
                };
                Ok(format!("({q} ({}) {inner})", decls.join(" ")))
            }
            ExprKind::Choose { local, domain, body } => {
                let lty = self.locals[local.index()].ty;
                // Case A: finite set literal `choose x in {e1, ..., ek} { P(x) }`. Pick the least
                // satisfying element in exact RFD0001 order via `smt_value_lt` (works even for
                // `(Bool, Int)` or symbolic integer expressions).
                if let Domain::Set(set_expr) = domain.as_ref()
                    && let ExprKind::Set(lit_elems) = &set_expr.kind
                    && lit_elems.len() <= 16
                {
                    if lit_elems.is_empty() {
                        self.emit_choose_defined("false".to_owned());
                        return Err(EncodeError::new(
                            "choose over an empty set has no witness",
                            Some(e.span),
                        ));
                    }
                    let mut vals = Vec::with_capacity(lit_elems.len());
                    let mut preds = Vec::with_capacity(lit_elems.len());
                    for el_expr in lit_elems {
                        let el_tok = self.expr_is_typeok(el_expr)
                            && ty_within(self.enc.p, &self.enc.const_ints, el_expr.ty, lty);
                        let el_smt = self.expr(el_expr)?;
                        let vname = self.enc.fresh("chv");
                        self.scope.push(ScopeFrame::Let(vname.clone(), el_smt.clone()));
                        let prev = self.env.insert(*local, vname.clone());
                        let had_tok = if el_tok {
                            !self.typeok_locals.insert(*local)
                        } else {
                            self.typeok_locals.remove(local)
                        };
                        let saved_mode = self.eval_mode;
                        self.eval_mode = EvalCheckMode::None;
                        let pred = self.expr(body);
                        self.eval_mode = saved_mode;
                        if had_tok {
                            self.typeok_locals.insert(*local);
                        } else {
                            self.typeok_locals.remove(local);
                        }
                        match prev {
                            Some(old) => {
                                self.env.insert(*local, old);
                            }
                            None => {
                                self.env.remove(local);
                            }
                        }
                        self.scope.pop();
                        vals.push((vname, el_smt));
                        preds.push(pred?);
                    }
                    let mut can_compare = true;
                    let mut wins = Vec::with_capacity(vals.len());
                    for i in 0..vals.len() {
                        let mut parts = vec![preds[i].clone()];
                        for j in 0..vals.len() {
                            if i == j {
                                continue;
                            }
                            let Some(lt_ji) = self.enc.smt_value_lt(lty, &vals[j].0, &vals[i].0)
                            else {
                                can_compare = false;
                                break;
                            };
                            let strictly_better = if j < i {
                                format!("(or {lt_ji} (= {} {}))", vals[j].0, vals[i].0)
                            } else {
                                lt_ji
                            };
                            parts.push(format!("(=> {} (not {strictly_better}))", preds[j]));
                        }
                        if !can_compare {
                            break;
                        }
                        wins.push(smt_and(&parts));
                    }
                    if can_compare {
                        self.emit_choose_body_eval_checks(*local, lty, domain, body)?;
                        let bindings: Vec<String> =
                            vals.iter().map(|(v, rhs)| format!("({v} {rhs})")).collect();
                        self.emit_choose_defined(format!(
                            "(let ({}) {})",
                            bindings.join(" "),
                            smt_or(&preds)
                        ));
                        // `lit_elems` isn't empty, so neither is `vals`.
                        if let Some(((last, _), earlier)) = vals.split_last() {
                            let acc = earlier
                                .iter()
                                .zip(&wins)
                                .rev()
                                .fold(last.clone(), |acc, ((v, _), win)| {
                                    format!("(ite {win} {v} {acc})")
                                });
                            return Ok(format!("(let ({}) {acc})", bindings.join(" ")));
                        }
                    }
                }

                // Case B: deterministic canonical choice for small finite concrete domains
                // (matches `spock_engine`'s RFD0001 least-element order and stays quantifier-free).
                let finite_elems = match domain.as_ref() {
                    Domain::Type(dty) => self.enc.domain_type_elements(*dty, 64),
                    Domain::Set(s) => self.enc.exact_sort_elements(lty, 64).or_else(|| {
                        let fits = self.expr_is_typeok(s)
                            && matches!(
                                self.enc.p.tys[s.ty.index()],
                                Type::Set(et) if ty_within(self.enc.p, &self.enc.const_ints, et, lty)
                            );
                        fits.then(|| self.enc.domain_type_elements(lty, 64)).flatten()
                    }),
                };
                if let Some(elems) = finite_elems {
                    if elems.is_empty() {
                        self.emit_choose_defined("false".to_owned());
                        return Err(EncodeError::new(
                            "choose over an empty domain has no witness",
                            Some(e.span),
                        ));
                    }
                    let dom_tok = self.domain_binds_typeok(*local, domain);
                    let mut conds = Vec::with_capacity(elems.len());
                    for el in &elems {
                        let in_d = self.in_domain(el, lty, domain)?;
                        let scope_len = self.scope.len();
                        if in_d != "true" {
                            self.scope.push(ScopeFrame::Guard(in_d.clone()));
                        }
                        for prev_c in &conds {
                            self.scope.push(ScopeFrame::Guard(format!("(not {prev_c})")));
                        }
                        let prev = self.env.insert(*local, el.clone());
                        let had_tok = if dom_tok {
                            !self.typeok_locals.insert(*local)
                        } else {
                            self.typeok_locals.remove(local)
                        };
                        let pred = self.expr(body);
                        self.scope.truncate(scope_len);
                        if had_tok {
                            self.typeok_locals.insert(*local);
                        } else {
                            self.typeok_locals.remove(local);
                        }
                        match prev {
                            Some(old) => {
                                self.env.insert(*local, old);
                            }
                            None => {
                                self.env.remove(local);
                            }
                        }
                        let pred = pred?;
                        let cond =
                            if in_d == "true" { pred } else { format!("(and {in_d} {pred})") };
                        conds.push(cond);
                    }
                    self.emit_choose_defined(smt_or(&conds));
                    // `elems` isn't empty: an empty domain returned above.
                    if let Some((last, earlier)) = elems.split_last() {
                        let acc = earlier
                            .iter()
                            .zip(&conds)
                            .rev()
                            .fold(last.clone(), |acc, (el, cond)| {
                                format!("(ite {cond} {el} {acc})")
                            });
                        return Ok(acc);
                    }
                }

                // Case C: unbounded/out-of-range integer `choose` — pin the exact least witness
                // via `(forall o. cond(o) => ch <= o)`. Any other non-enumerable type cannot pin
                // the least witness deterministically and is refused cleanly instead of picking an
                // arbitrary witness (which would cause spurious violations in `--symbolic`).
                if !matches!(
                    self.enc.p.tys[lty.index()],
                    Type::Int | Type::Nat | Type::Range { .. }
                ) {
                    return Err(EncodeError::new(
                        "choose over this type or domain is not supported in SMT yet",
                        Some(e.span),
                    ));
                }

                self.has_unbounded_choose = true;
                let csort = self.enc.sort(lty);
                let cterm = self.emit_skolem("choose", csort.clone());
                let witness = self.enc.fresh("w");
                self.scope.push(ScopeFrame::Bound(witness.clone(), csort.clone()));
                // Emit domain evaluation checks quantified over all `witness` in `domain`,
                // then silence `eval_mode` for `cterm`, `other`, and the existential/axiom body
                // (whose body eval checks are emitted separately with least-element guards).
                let in_w = self.in_domain(&witness, lty, domain);
                let in_w = match in_w {
                    Ok(v) => v,
                    Err(e) => {
                        self.scope.pop();
                        return Err(e);
                    }
                };
                let saved_mode = self.eval_mode;
                self.eval_mode = EvalCheckMode::None;
                let prev = self.env.insert(*local, witness.clone());
                let pred_w = self.expr(body);
                match prev {
                    Some(old) => {
                        self.env.insert(*local, old);
                    }
                    None => {
                        self.env.remove(local);
                    }
                }
                self.scope.pop();
                let pred_w = match pred_w {
                    Ok(p) => p,
                    Err(e) => {
                        self.eval_mode = saved_mode;
                        return Err(e);
                    }
                };
                let in_dom = match self.in_domain(&cterm, lty, domain) {
                    Ok(v) => v,
                    Err(e) => {
                        self.eval_mode = saved_mode;
                        return Err(e);
                    }
                };
                let prev = self.env.insert(*local, cterm.clone());
                let pred = self.expr(body);
                match prev {
                    Some(old) => {
                        self.env.insert(*local, old);
                    }
                    None => {
                        self.env.remove(local);
                    }
                }
                let pred = match pred {
                    Ok(p) => p,
                    Err(e) => {
                        self.eval_mode = saved_mode;
                        return Err(e);
                    }
                };
                let exists_cond =
                    if in_w == "true" { pred_w } else { format!("(and {in_w} {pred_w})") };
                let holds = if in_dom == "true" { pred } else { format!("(and {in_dom} {pred})") };
                let other = self.enc.fresh("o");
                self.scope.push(ScopeFrame::Bound(other.clone(), csort.clone()));
                let in_o = match self.in_domain(&other, lty, domain) {
                    Ok(v) => v,
                    Err(e) => {
                        self.scope.pop();
                        self.eval_mode = saved_mode;
                        return Err(e);
                    }
                };
                let prev = self.env.insert(*local, other.clone());
                let pred_o = self.expr(body);
                match prev {
                    Some(old) => {
                        self.env.insert(*local, old);
                    }
                    None => {
                        self.env.remove(local);
                    }
                }
                self.scope.pop();
                self.eval_mode = saved_mode;
                let pred_o = pred_o?;
                self.emit_choose_body_eval_checks(*local, lty, domain, body)?;
                let cond = if in_o == "true" { pred_o } else { format!("(and {in_o} {pred_o})") };
                let exists_witness = format!("(exists (({witness} {csort})) {exists_cond})");
                self.emit_choose_defined(exists_witness.clone());
                let conclusion = smt_and(&[
                    holds,
                    format!("(forall (({other} {csort})) (=> {cond} (<= {cterm} {other})))"),
                ]);
                self.emit_axiom(format!("(=> {exists_witness} {conclusion})"));
                Ok(cterm)
            }
            ExprKind::SetOf { binders, filter, value } => {
                let Type::Set(et) = self.enc.p.tys[e.ty.index()] else { unreachable!() };
                // Identity comprehension `{ x for x in s }` is just `s` (η-reduction).
                if let [(lid, Domain::Set(s))] = binders.as_slice()
                    && filter.is_none()
                    && matches!(&value.kind, ExprKind::Local(v) if v == lid)
                {
                    return self.expr(s);
                }
                // Fast constant-array shortcut for `{ x for x: T }` when `T` covers its whole SMT
                // sort (e.g. `Abstract`, `Atoms`, `Bool`, `Int`): avoids both `lambda` and `exists`.
                if let [(lid, Domain::Type(dty))] = binders.as_slice()
                    && filter.is_none()
                    && matches!(&value.kind, ExprKind::Local(v) if v == lid)
                    && !self.enc.ty_needs_typeok(*dty)
                {
                    let sort = self.enc.sort(e.ty);
                    return Ok(format!("((as const {sort}) true)"));
                }
                // Fast quantifier-free store chain when a single binder has a small finite domain
                // and no filter (e.g. `{ d for d: Disk }`).
                if let [(lid, Domain::Type(dty))] = binders.as_slice()
                    && filter.is_none()
                    && let Some(elems) = self.enc.domain_type_elements(*dty, 32)
                {
                    let sort = self.enc.sort(e.ty);
                    let mut acc = format!("((as const {sort}) false)");
                    for el_smt in elems {
                        let prev = self.env.insert(*lid, el_smt);
                        let val = self.expr(value)?;
                        match prev {
                            Some(old) => {
                                self.env.insert(*lid, old);
                            }
                            None => {
                                self.env.remove(lid);
                            }
                        }
                        acc = format!("(store {acc} {val} true)");
                    }
                    return Ok(acc);
                }
                let esort = self.enc.sort(et);
                let el = self.enc.fresh("el");
                // Only bind `el` in `self.scope` inside the identity-projection branch of
                // `encode_setof_member` where `el` is actually bound into `self.env`; otherwise
                // `el` only appears in `(= el value)` and must not pollute Skolems inside `value`.
                let mem = self.encode_setof_member(&el, true, binders, filter.as_deref(), value)?;
                Ok(self.emit_array_lambda(&esort, "Bool", &el, mem))
            }
            ExprKind::MapOf { local, domain, value } => {
                let Type::Map(kt, vt) = self.enc.p.tys[e.ty.index()] else { unreachable!() };
                let cv = self.enc.canon(vt).0;
                let dom_tok = self.domain_binds_typeok(*local, domain);
                // Fast quantifier-free store chain when the key domain is a small finite type
                // (e.g. `{ t -> ... for t: Tower }`), avoiding nested array lambdas.
                if let Domain::Type(dty) = domain.as_ref()
                    && let Some(keys) = self.enc.domain_type_elements(*dty, 32)
                {
                    let sort = self.enc.sort(e.ty);
                    let mut acc = format!("((as const {sort}) OptNone_{cv})");
                    for k_smt in keys {
                        let prev = self.env.insert(*local, k_smt.clone());
                        let prev_origin = self.origins.remove(local);
                        let had_tok = if dom_tok {
                            !self.typeok_locals.insert(*local)
                        } else {
                            self.typeok_locals.remove(local)
                        };
                        let val = self.expr(value);
                        if had_tok {
                            self.typeok_locals.insert(*local);
                        } else {
                            self.typeok_locals.remove(local);
                        }
                        if let Some(o) = prev_origin {
                            self.origins.insert(*local, o);
                        }
                        match prev {
                            Some(old) => {
                                self.env.insert(*local, old);
                            }
                            None => {
                                self.env.remove(local);
                            }
                        }
                        let val = val?;
                        acc = format!("(store {acc} {k_smt} (OptSome_{cv} {val}))");
                    }
                    return Ok(acc);
                }
                let ksort = self.enc.sort(kt);
                let kvar = self.enc.fresh("mk");
                let scope_len = self.scope.len();
                self.scope.push(ScopeFrame::Bound(kvar.clone(), ksort.clone()));
                let in_dom = match self.in_domain(&kvar, kt, domain) {
                    Ok(v) => v,
                    Err(err) => {
                        self.scope.truncate(scope_len);
                        return Err(err);
                    }
                };
                if in_dom != "true" {
                    self.scope.push(ScopeFrame::Guard(in_dom.clone()));
                }
                let prev = self.env.insert(*local, kvar.clone());
                let prev_origin = self.origins.remove(local);
                let had_tok = if dom_tok {
                    !self.typeok_locals.insert(*local)
                } else {
                    self.typeok_locals.remove(local)
                };
                let val = self.expr(value);
                if had_tok {
                    self.typeok_locals.insert(*local);
                } else {
                    self.typeok_locals.remove(local);
                }
                if let Some(o) = prev_origin {
                    self.origins.insert(*local, o);
                }
                match prev {
                    Some(old) => {
                        self.env.insert(*local, old);
                    }
                    None => {
                        self.env.remove(local);
                    }
                }
                self.scope.truncate(scope_len);
                let val = val?;
                let opt_sort = format!("Opt_{cv}");
                let body = if in_dom == "true" {
                    format!("(OptSome_{cv} {val})")
                } else {
                    format!("(ite {in_dom} (OptSome_{cv} {val}) OptNone_{cv})")
                };
                Ok(self.emit_array_lambda(&ksort, &opt_sort, &kvar, body))
            }
            ExprKind::Enabled(aid, args) => {
                let mut evaled = Vec::with_capacity(args.len());
                for a in args {
                    evaled.push(self.expr(a)?);
                }
                let branches = self.enc.expand_action_for_enabled(*aid, &evaled, "en")?;
                if branches.is_empty() {
                    return Ok("false".to_owned());
                }
                let mut disj = Vec::with_capacity(branches.len());
                for b in branches {
                    if b.has_unbounded_choose {
                        return Err(EncodeError::new(
                            "enabled() on an action with unbounded `choose` is not supported in SMT",
                            Some(e.span),
                        ));
                    }
                    if b.skolems.iter().any(|sk| !sk.args.is_empty()) {
                        return Err(EncodeError::new(
                            "enabled() on an action with nested skolem functions is not supported in SMT",
                            Some(e.span),
                        ));
                    }
                    // Soundness: `enabled()` evaluates branches in order and short-circuits
                    // once an earlier branch yields, so branch `b` is reached only when no
                    // earlier branch succeeded. Emit `b.eval_checks` and `b.choose_defined`
                    // under that reachability guard so partial ops / empty `choose` inside
                    // `enabled()` are never silently dropped.
                    let reached_guard =
                        (!disj.is_empty()).then(|| format!("(not {})", smt_or(&disj)));
                    let close_over_branch = |formula: String, include_guard: bool| -> String {
                        let mut prem = Vec::new();
                        if include_guard && b.guard != "true" {
                            prem.push(b.guard.clone());
                        }
                        prem.extend(b.axioms.iter().cloned());
                        let inner = if prem.is_empty() {
                            formula
                        } else {
                            format!("(=> {} {formula})", smt_and(&prem))
                        };
                        let used_decls: Vec<String> = b
                            .skolems
                            .iter()
                            .filter(|sk| inner.contains(&sk.name))
                            .map(|sk| format!("({} {})", sk.name, sk.ret))
                            .collect();
                        let closed = if used_decls.is_empty() {
                            inner
                        } else {
                            format!("(forall ({}) {inner})", used_decls.join(" "))
                        };
                        match &reached_guard {
                            Some(rg) => format!("(=> {rg} {closed})"),
                            None => closed,
                        }
                    };
                    for ev in &b.eval_checks {
                        let check_smt = close_over_branch(ev.smt.clone(), false);
                        self.emit_eval_check(&ev.reason, check_smt);
                    }
                    for cd in &b.choose_defined {
                        let check_smt = close_over_branch(cd.clone(), false);
                        self.emit_eval_check(
                            "choose found no element for which its condition holds",
                            check_smt,
                        );
                    }
                    let mut parts = Vec::new();
                    if b.guard != "true" {
                        parts.push(b.guard);
                    }
                    parts.extend(b.axioms);
                    let body = smt_and(&parts);
                    if b.skolems.is_empty() {
                        disj.push(body);
                    } else {
                        let decls = b
                            .skolems
                            .iter()
                            .map(|sk| format!("({} {})", sk.name, sk.ret))
                            .collect::<Vec<_>>()
                            .join(" ");
                        disj.push(format!("(exists ({decls}) {body})"));
                    }
                }
                Ok(smt_or(&disj))
            }
        }
    }

    /// Emits evaluation well-definedness and `choose`-witness checks over ALL elements of a
    /// comprehension's binder domains when `encode_setof_member` takes a concrete-element
    /// shortcut (`!bind_el`), matching `spock_engine` which evaluates the comprehension eagerly
    /// across its entire domain (P2-V).
    fn emit_setof_all_elem_checks(
        &mut self,
        binders: &[(LocalId, Domain)],
        filter: Option<&Expr>,
    ) -> Result<(), EncodeError> {
        let needs_dom_scan = binders
            .iter()
            .any(|(_, d)| matches!(d, Domain::Set(s) if matches!(&s.kind, ExprKind::SetOf { .. })));
        if filter.is_none() && !needs_dom_scan {
            return Ok(());
        }
        let scope_len = self.scope.len();
        let mut saved_env = Vec::with_capacity(binders.len());
        let mut saved_tok = Vec::with_capacity(binders.len());
        let mut saved_bounds = Vec::with_capacity(binders.len());
        let res = (|| -> Result<(), EncodeError> {
            for (lid, dom) in binders {
                let bname = self.enc.fresh("sc");
                let bty = self.locals[lid.index()].ty;
                let bsort = self.enc.sort(bty);
                let dom_tok = self.domain_binds_typeok(*lid, dom);
                let dom_bounds = self.domain_int_bounds(dom);
                self.scope.push(ScopeFrame::Bound(bname.clone(), bsort));
                let c = self.in_domain(&bname, bty, dom)?;
                if c != "true" {
                    self.scope.push(ScopeFrame::Guard(c));
                }
                let had_tok = if dom_tok {
                    !self.typeok_locals.insert(*lid)
                } else {
                    self.typeok_locals.remove(lid)
                };
                let prev_bounds = match dom_bounds {
                    Some(b) => self.local_bounds.insert(*lid, b),
                    None => self.local_bounds.remove(lid),
                };
                saved_tok.push((*lid, had_tok));
                saved_bounds.push((*lid, prev_bounds));
                saved_env.push((*lid, self.env.insert(*lid, bname)));
            }
            if let Some(f) = filter {
                let _ = self.expr(f)?;
            }
            Ok(())
        })();
        self.scope.truncate(scope_len);
        for (lid, prev_bounds) in saved_bounds.into_iter().rev() {
            match prev_bounds {
                Some(b) => {
                    self.local_bounds.insert(lid, b);
                }
                None => {
                    self.local_bounds.remove(&lid);
                }
            }
        }
        for (lid, had_tok) in saved_tok.into_iter().rev() {
            if had_tok {
                self.typeok_locals.insert(lid);
            } else {
                self.typeok_locals.remove(&lid);
            }
        }
        for (lid, prev) in saved_env.into_iter().rev() {
            match prev {
                Some(old) => {
                    self.env.insert(lid, old);
                }
                None => {
                    self.env.remove(&lid);
                }
            }
        }
        res
    }

    /// Encodes `el_smt in { value for binders if filter }` directly as `(exists (binders) ...)`,
    /// avoiding a redundant `(select (lambda ...) el_smt)` wrapper.
    ///
    /// When `bind_el` is true, `el_smt` is a fresh lambda variable not yet in `self.scope` and
    /// must be pushed as `ScopeFrame::Bound` in the identity-projection branch where `filter`
    /// references `el_smt`.
    fn encode_setof_member(
        &mut self,
        el_smt: &str,
        bind_el: bool,
        binders: &[(LocalId, Domain)],
        filter: Option<&Expr>,
        value: &Expr,
    ) -> Result<String, EncodeError> {
        // Identity projection `{ x for x in D if P(x) }`: eliminate the trivial
        // `(exists ((sb T)) (and in_D(sb) P(sb) (= el sb)))` directly to `(and in_D(el) P(el))`.
        if let [(lid, dom)] = binders
            && matches!(&value.kind, ExprKind::Local(v) if v == lid)
        {
            if !bind_el {
                self.emit_setof_all_elem_checks(binders, filter)?;
            }
            let bty = self.locals[lid.index()].ty;
            let dom_tok = self.domain_binds_typeok(*lid, dom);
            let dom_bounds = self.domain_int_bounds(dom);
            let scope_len = self.scope.len();
            if bind_el {
                let bsort = self.enc.sort(bty);
                self.scope.push(ScopeFrame::Bound(el_smt.to_owned(), bsort));
            }
            let c = match self.in_domain(el_smt, bty, dom) {
                Ok(v) => v,
                Err(err) => {
                    self.scope.truncate(scope_len);
                    return Err(err);
                }
            };
            let mut conds = Vec::new();
            if c != "true" {
                conds.push(c.clone());
            }
            if let Some(f) = filter {
                let prev = self.env.insert(*lid, el_smt.to_owned());
                let had_tok = if dom_tok {
                    !self.typeok_locals.insert(*lid)
                } else {
                    self.typeok_locals.remove(lid)
                };
                let prev_bounds = match dom_bounds {
                    Some(b) => self.local_bounds.insert(*lid, b),
                    None => self.local_bounds.remove(lid),
                };
                if c != "true" {
                    self.scope.push(ScopeFrame::Guard(c));
                }
                let fres = self.expr(f);
                match prev_bounds {
                    Some(b) => {
                        self.local_bounds.insert(*lid, b);
                    }
                    None => {
                        self.local_bounds.remove(lid);
                    }
                }
                if had_tok {
                    self.typeok_locals.insert(*lid);
                } else {
                    self.typeok_locals.remove(lid);
                }
                match prev {
                    Some(old) => {
                        self.env.insert(*lid, old);
                    }
                    None => {
                        self.env.remove(lid);
                    }
                }
                self.scope.truncate(scope_len);
                conds.push(fres?);
            } else {
                self.scope.truncate(scope_len);
            }
            return Ok(smt_and(&conds));
        }

        // Bijective tuple projection `{ (x0, ..., xk) for x0 in D0, ..., xk in Dk if P }`:
        // eliminate all `exists` binders by projecting each `xi` directly via `(tup_{ct}_{i} el)`.
        if let ExprKind::Tuple(elems) = &value.kind
            && elems.len() == binders.len()
            && !binders.is_empty()
            && elems
                .iter()
                .zip(binders.iter())
                .all(|(el, (lid, _))| matches!(&el.kind, ExprKind::Local(v) if v == lid))
        {
            if !bind_el {
                self.emit_setof_all_elem_checks(binders, filter)?;
            }
            let ct = self.enc.canon(value.ty).0;
            let mut conds = Vec::new();
            let mut saved_env = Vec::with_capacity(binders.len());
            let mut saved_tok = Vec::with_capacity(binders.len());
            let scope_len = self.scope.len();
            if bind_el {
                let tsort = self.enc.sort(value.ty);
                self.scope.push(ScopeFrame::Bound(el_smt.to_owned(), tsort));
            }
            let body_res = (|| -> Result<(), EncodeError> {
                for (i, (lid, dom)) in binders.iter().enumerate() {
                    let proj = format!("(tup_{ct}_{i} {el_smt})");
                    let bty = self.locals[lid.index()].ty;
                    let dom_tok = self.domain_binds_typeok(*lid, dom);
                    let c = self.in_domain(&proj, bty, dom)?;
                    if c != "true" {
                        conds.push(c.clone());
                        self.scope.push(ScopeFrame::Guard(c));
                    }
                    saved_env.push((*lid, self.env.insert(*lid, proj)));
                    let had_tok = if dom_tok {
                        !self.typeok_locals.insert(*lid)
                    } else {
                        self.typeok_locals.remove(lid)
                    };
                    saved_tok.push((*lid, had_tok));
                }
                if let Some(f) = filter {
                    conds.push(self.expr(f)?);
                }
                Ok(())
            })();
            self.scope.truncate(scope_len);
            for (lid, had_tok) in saved_tok.into_iter().rev() {
                if had_tok {
                    self.typeok_locals.insert(lid);
                } else {
                    self.typeok_locals.remove(&lid);
                }
            }
            for (lid, prev) in saved_env.into_iter().rev() {
                match prev {
                    Some(old) => {
                        self.env.insert(lid, old);
                    }
                    None => {
                        self.env.remove(&lid);
                    }
                }
            }
            body_res?;
            return Ok(smt_and(&conds));
        }

        let mut decls = Vec::with_capacity(binders.len());
        let mut conds = Vec::new();
        let mut saved = Vec::with_capacity(binders.len());
        let scope_len = self.scope.len();
        for (lid, dom) in binders {
            let bname = self.enc.fresh("sb");
            let bty = self.locals[lid.index()].ty;
            let bsort = self.enc.sort(bty);
            self.scope.push(ScopeFrame::Bound(bname.clone(), bsort.clone()));
            let c = match self.in_domain(&bname, bty, dom) {
                Ok(v) => v,
                Err(err) => {
                    self.scope.truncate(scope_len);
                    return Err(err);
                }
            };
            decls.push(format!("({bname} {bsort})"));
            if c != "true" {
                conds.push(c.clone());
                self.scope.push(ScopeFrame::Guard(c));
            }
            saved.push((*lid, self.env.insert(*lid, bname)));
        }
        let body_res = (|| -> Result<(), EncodeError> {
            if let Some(f) = filter {
                let f_smt = self.expr(f)?;
                conds.push(f_smt.clone());
                self.scope.push(ScopeFrame::Guard(f_smt));
            }
            let val = self.expr(value)?;
            conds.push(format!("(= {el_smt} {val})"));
            Ok(())
        })();
        self.scope.truncate(scope_len);
        for (lid, prev) in saved.into_iter().rev() {
            match prev {
                Some(old) => {
                    self.env.insert(lid, old);
                }
                None => {
                    self.env.remove(&lid);
                }
            }
        }
        body_res?;
        Ok(format!("(exists ({}) {})", decls.join(" "), smt_and(&conds)))
    }

    fn eval_const_int(&self, e: &Expr) -> Option<i64> {
        match &e.kind {
            ExprKind::Int(n) => Some(*n),
            ExprKind::Const(id) => self.enc.const_ints.get(id).copied(),
            ExprKind::Unary(UnOp::Neg, x) => self.eval_const_int(x)?.checked_neg(),
            ExprKind::Binary(BinOp::Add, a, b) => {
                self.eval_const_int(a)?.checked_add(self.eval_const_int(b)?)
            }
            ExprKind::Binary(BinOp::Sub, a, b) => {
                self.eval_const_int(a)?.checked_sub(self.eval_const_int(b)?)
            }
            _ => None,
        }
    }

    fn builtin(
        &mut self,
        b: Builtin,
        args: &[Expr],
        ret_ty: Ty,
        span: Span,
    ) -> Result<String, EncodeError> {
        match b {
            Builtin::BitVec(op) => self.encode_bitvec_op(op, args, span),
            Builtin::Float(op) => self.encode_float_op(op, args, span),
            Builtin::Rational(op) => self.encode_rational_op(op, args, span),
            Builtin::Text(op) => self.encode_text_op(op, args, ret_ty, span),
            Builtin::Len => {
                let target = &args[0];
                match &self.enc.p.tys[target.ty.index()] {
                    Type::Seq(_) => {
                        let s = self.expr(target)?;
                        Ok(format!("(seq.len {s})"))
                    }
                    Type::Set(_) => self.encode_set_len(target, span),
                    Type::Map(_, _) => self.encode_map_len(target, span),
                    _ => unreachable!("len on non-collection"),
                }
            }
            Builtin::Keys => {
                let m = self.expr(&args[0])?;
                let Type::Map(kt, vt) = self.enc.p.tys[args[0].ty.index()] else { unreachable!() };
                let cv = self.enc.canon(vt).0;
                let ks = self.enc.sort(kt);
                let v = self.enc.fresh("k");
                Ok(self.emit_array_lambda(
                    &ks,
                    "Bool",
                    &v,
                    format!("((_ is OptSome_{cv}) (select {m} {v}))"),
                ))
            }
            Builtin::HasKey => {
                let m = self.expr(&args[0])?;
                let k = self.expr(&args[1])?;
                let Type::Map(_, vt) = self.enc.p.tys[args[0].ty.index()] else { unreachable!() };
                let cv = self.enc.canon(vt).0;
                Ok(format!("((_ is OptSome_{cv}) (select {m} {k}))"))
            }
            Builtin::ToNat => {
                let n = self.expr(&args[0])?;
                self.emit_eval_check("negative Nat", format!("(<= 0 {n})"));
                Ok(n)
            }
            Builtin::Remove => {
                let m = self.expr(&args[0])?;
                let k = self.expr(&args[1])?;
                let Type::Map(_, vt) = self.enc.p.tys[args[0].ty.index()] else { unreachable!() };
                let cv = self.enc.canon(vt).0;
                Ok(format!("(store {m} {k} OptNone_{cv})"))
            }
            Builtin::RangeSet => {
                if let (Some(lo_i), Some(hi_i)) =
                    (self.eval_const_int(&args[0]), self.eval_const_int(&args[1]))
                {
                    if lo_i > hi_i {
                        return Ok("((as const (Array Int Bool)) false)".to_owned());
                    }
                    if hi_i.checked_sub(lo_i).is_some_and(|d| d < 16) {
                        let mut acc = "((as const (Array Int Bool)) false)".to_owned();
                        for n in lo_i..=hi_i {
                            acc = format!("(store {acc} {} true)", smt_int(n));
                        }
                        return Ok(acc);
                    }
                }
                let lo = self.expr(&args[0])?;
                let hi = self.expr(&args[1])?;
                let v = self.enc.fresh("r");
                Ok(self.emit_array_lambda(
                    "Int",
                    "Bool",
                    &v,
                    format!("(and (<= {lo} {v}) (<= {v} {hi}))"),
                ))
            }
            Builtin::RangeSetExcl => {
                if let (Some(lo_i), Some(hi_i)) =
                    (self.eval_const_int(&args[0]), self.eval_const_int(&args[1]))
                {
                    if lo_i >= hi_i {
                        return Ok("((as const (Array Int Bool)) false)".to_owned());
                    }
                    if hi_i.abs_diff(lo_i) <= 16 {
                        let mut acc = "((as const (Array Int Bool)) false)".to_owned();
                        for n in lo_i..hi_i {
                            acc = format!("(store {acc} {} true)", smt_int(n));
                        }
                        return Ok(acc);
                    }
                }
                let lo = self.expr(&args[0])?;
                let hi = self.expr(&args[1])?;
                let v = self.enc.fresh("r");
                Ok(self.emit_array_lambda(
                    "Int",
                    "Bool",
                    &v,
                    format!("(and (<= {lo} {v}) (< {v} {hi}))"),
                ))
            }
            Builtin::UnionAll => {
                let ss = self.expr(&args[0])?;
                let Type::Set(et) = self.enc.p.tys[ret_ty.index()] else { unreachable!() };
                let es = self.enc.sort(et);
                let set_sort = self.enc.sort(ret_ty);
                let x = self.enc.fresh("x");
                let s = self.enc.fresh("s");
                Ok(self.emit_array_lambda(
                    &es,
                    "Bool",
                    &x,
                    format!("(exists (({s} {set_sort})) (and (select {ss} {s}) (select {s} {x})))"),
                ))
            }
            Builtin::Subsets => {
                let sup = self.expr(&args[0])?;
                let Type::Set(et) = self.enc.p.tys[args[0].ty.index()] else { unreachable!() };
                let es = self.enc.sort(et);
                let set_sort = self.enc.sort(args[0].ty);
                let sub = self.enc.fresh("sub");
                let x = self.enc.fresh("x");
                Ok(self.emit_array_lambda(
                    &set_sort,
                    "Bool",
                    &sub,
                    format!("(forall (({x} {es})) (=> (select {sub} {x}) (select {sup} {x})))"),
                ))
            }
            Builtin::Maps => {
                let dom = self.expr(&args[0])?;
                let cod = self.expr(&args[1])?;
                let Type::Set(map_ty) = self.enc.p.tys[ret_ty.index()] else { unreachable!() };
                let Type::Map(kt, vt) = self.enc.p.tys[map_ty.index()] else { unreachable!() };
                let cv = self.enc.canon(vt).0;
                let map_sort = self.enc.sort(map_ty);
                let ks = self.enc.sort(kt);
                let m = self.enc.fresh("m");
                let k = self.enc.fresh("k");
                Ok(self.emit_array_lambda(
                    &map_sort,
                    "Bool",
                    &m,
                    format!(
                        "(forall (({k} {ks})) \
                         (and (= ((_ is OptSome_{cv}) (select {m} {k})) (select {dom} {k})) \
                              (=> ((_ is OptSome_{cv}) (select {m} {k})) (select {cod} (opt_val_{cv} (select {m} {k}))))))"
                    ),
                ))
            }
            Builtin::Push => {
                let seq = self.expr(&args[0])?;
                let el = self.expr(&args[1])?;
                Ok(format!("(seq.++ {seq} (seq.unit {el}))"))
            }
            Builtin::Head => {
                let seq = self.expr(&args[0])?;
                self.emit_eval_check("head of an empty sequence", format!("(> (seq.len {seq}) 0)"));
                Ok(format!("(seq.nth {seq} 0)"))
            }
            Builtin::Tail => {
                let seq = self.expr(&args[0])?;
                self.emit_eval_check("tail of an empty sequence", format!("(> (seq.len {seq}) 0)"));
                Ok(format!("(seq.extract {seq} 1 (- (seq.len {seq}) 1))"))
            }
            Builtin::Slice => {
                let seq = self.expr(&args[0])?;
                let from = self.expr(&args[1])?;
                let to = self.expr(&args[2])?;
                self.emit_eval_check(
                    "slice out of range",
                    format!("(and (<= 0 {from}) (<= {from} {to}) (<= {to} (seq.len {seq})))"),
                );
                Ok(format!("(seq.extract {seq} {from} (- {to} {from}))"))
            }
            Builtin::Elements => {
                let seq = self.expr(&args[0])?;
                let Type::Seq(et) = self.enc.p.tys[args[0].ty.index()] else { unreachable!() };
                let es = self.enc.sort(et);
                let x = self.enc.fresh("x");
                let i = self.enc.fresh("i");
                Ok(self.emit_array_lambda(
                    &es,
                    "Bool",
                    &x,
                    format!(
                        "(exists (({i} Int)) (and (<= 0 {i}) (< {i} (seq.len {seq})) (= (seq.nth {seq} {i}) {x})))"
                    ),
                ))
            }
            Builtin::Min | Builtin::Max => {
                let target = &args[0];
                let set = self.expr(target)?;
                let set_sort = self.enc.sort(target.ty);
                let empty_msg = match b {
                    Builtin::Min => "min of an empty set",
                    Builtin::Max => "max of an empty set",
                    _ => unreachable!(),
                };
                self.emit_eval_check(
                    empty_msg,
                    format!("(not (= {set} ((as const {set_sort}) false)))"),
                );
                let Type::Set(et) = self.enc.p.tys[target.ty.index()] else { unreachable!() };
                // Fast quantifier-free chain ONLY when `target` is syntactically guaranteed to
                // contain only in-range elements (e.g. a `State` field like `self.towers[to]`).
                if self.expr_is_typeok(target)
                    && let Some(elems) = self.enc.domain_type_elements(et, 64)
                {
                    let ordered: Vec<String> =
                        if b == Builtin::Min { elems } else { elems.into_iter().rev().collect() };
                    if let Some((last, earlier)) = ordered.split_last() {
                        let chain = earlier.iter().rev().fold(last.clone(), |chain, el| {
                            format!("(ite (select {set} {el}) {el} {chain})")
                        });
                        return Ok(chain);
                    }
                }
                let (el_sort, cmp) = match &self.enc.p.tys[et.index()] {
                    Type::BitVec(bv) => {
                        let c = match (b, bv.signedness) {
                            (Builtin::Min, spock_ir::bitvec::Signedness::Signed) => "bvsle",
                            (Builtin::Min, spock_ir::bitvec::Signedness::Unsigned) => "bvule",
                            (_, spock_ir::bitvec::Signedness::Signed) => "bvsge",
                            (_, spock_ir::bitvec::Signedness::Unsigned) => "bvuge",
                        };
                        (self.enc.sort(et), c)
                    }
                    _ => ("Int".to_owned(), if b == Builtin::Min { "<=" } else { ">=" }),
                };
                let m = self
                    .emit_skolem(if b == Builtin::Min { "min" } else { "max" }, el_sort.clone());
                let w = self.enc.fresh("w");
                let x = self.enc.fresh("x");
                // Guard by non-emptiness so `.min()` / `.max()` on an unevaluated short-circuit
                // branch (`s.is_empty() || d < s.min()`) never forces `s` to be non-empty.
                self.emit_axiom(format!(
                    "(=> (exists (({w} {el_sort})) (select {set} {w})) \
                     (and (select {set} {m}) \
                          (forall (({x} {el_sort})) (=> (select {set} {x}) ({cmp} {m} {x})))))"
                ));
                Ok(m)
            }
        }
    }

    fn encode_bitvec_op(
        &mut self,
        op: spock_ir::bitvec::BvOp,
        args: &[Expr],
        _span: Span,
    ) -> Result<String, EncodeError> {
        use spock_ir::bitvec::{ArithMode, ArithOp, BitOp, BvOp, DivRemOp, Signedness};
        match op {
            BvOp::Cast(to) => {
                let a = self.expr(&args[0])?;
                let to_w = to.width.bits();
                let (tmin, tmax) = to.bounds();
                match self.enc.p.tys[args[0].ty.index()] {
                    Type::BitVec(from) => {
                        let from_w = from.width.bits();
                        let (fmin, fmax) = from.bounds();
                        let ext_op = if from.signedness == Signedness::Signed {
                            "sign_extend"
                        } else {
                            "zero_extend"
                        };
                        if fmin < tmin || fmax > tmax {
                            let ext_w = from_w.max(to_w) + 1;
                            let a_ext = format!("((_ {ext_op} {}) {a})", ext_w - from_w);
                            self.emit_eval_check(
                                "fixed-width integer cast out of range",
                                format!(
                                    "(and (bvsle {} {a_ext}) (bvsle {a_ext} {}))",
                                    smt_bv_const(tmin, ext_w),
                                    smt_bv_const(tmax, ext_w),
                                ),
                            );
                        }
                        Ok(if to_w == from_w {
                            a
                        } else if to_w < from_w {
                            format!("((_ extract {} 0) {a})", to_w - 1)
                        } else {
                            format!("((_ {ext_op} {}) {a})", to_w - from_w)
                        })
                    }
                    _ => {
                        self.emit_eval_check(
                            "fixed-width integer cast out of range",
                            format!(
                                "(and (<= {} {a}) (<= {a} {}))",
                                smt_i128(tmin),
                                smt_i128(tmax),
                            ),
                        );
                        Ok(format!("((_ int2bv {to_w}) {a})"))
                    }
                }
            }
            BvOp::ToInt => {
                let a = self.expr(&args[0])?;
                let Type::BitVec(from) = self.enc.p.tys[args[0].ty.index()] else { unreachable!() };
                let w = from.width.bits();
                match from.signedness {
                    Signedness::Unsigned => {
                        if w == 64 {
                            self.emit_eval_check(
                                "fixed-width integer does not fit in Int",
                                format!("(bvule {a} (_ bv{} 64))", i64::MAX),
                            );
                        }
                        Ok(format!("(bv2nat {a})"))
                    }
                    Signedness::Signed => {
                        let two_w: u128 = 1u128 << w;
                        let v = self.enc.fresh("bvi");
                        Ok(format!(
                            "(let (({v} {a})) (ite (= ((_ extract {} {}) {v}) (_ bv1 1)) (- (bv2nat {v}) {two_w}) (bv2nat {v})))",
                            w - 1,
                            w - 1,
                        ))
                    }
                }
            }
            BvOp::Not => Ok(format!("(bvnot {})", self.expr(&args[0])?)),
            BvOp::Neg => {
                let a = self.expr(&args[0])?;
                let Type::BitVec(bv_ty) = self.enc.p.tys[args[0].ty.index()] else {
                    unreachable!()
                };
                let w = bv_ty.width.bits();
                match bv_ty.signedness {
                    Signedness::Unsigned => {
                        self.emit_eval_check(
                            "fixed-width integer overflow",
                            format!("(= {a} (_ bv0 {w}))"),
                        );
                    }
                    Signedness::Signed => {
                        let min_bits = 1u64 << (w - 1);
                        self.emit_eval_check(
                            "fixed-width integer overflow",
                            format!("(not (= {a} (_ bv{min_bits} {w})))"),
                        );
                    }
                }
                Ok(format!("(bvneg {a})"))
            }
            BvOp::Lt | BvOp::Le | BvOp::Gt | BvOp::Ge => {
                let a = self.expr(&args[0])?;
                let b = self.expr(&args[1])?;
                let Type::BitVec(bv_ty) = self.enc.p.tys[args[0].ty.index()] else {
                    unreachable!()
                };
                let signed = bv_ty.signedness == Signedness::Signed;
                let sym = match (op, signed) {
                    (BvOp::Lt, false) => "bvult",
                    (BvOp::Le, false) => "bvule",
                    (BvOp::Gt, false) => "bvugt",
                    (BvOp::Ge, false) => "bvuge",
                    (BvOp::Lt, true) => "bvslt",
                    (BvOp::Le, true) => "bvsle",
                    (BvOp::Gt, true) => "bvsgt",
                    (BvOp::Ge, true) => "bvsge",
                    _ => unreachable!(),
                };
                Ok(format!("({sym} {a} {b})"))
            }
            BvOp::Bits(bit_op) => {
                let a = self.expr(&args[0])?;
                let b = self.expr(&args[1])?;
                let Type::BitVec(bv_ty) = self.enc.p.tys[args[0].ty.index()] else {
                    unreachable!()
                };
                let w = bv_ty.width.bits();
                let shr = if bv_ty.signedness == Signedness::Signed { "bvashr" } else { "bvlshr" };
                match bit_op {
                    BitOp::And => Ok(format!("(bvand {a} {b})")),
                    BitOp::Or => Ok(format!("(bvor {a} {b})")),
                    BitOp::Xor => Ok(format!("(bvxor {a} {b})")),
                    BitOp::Shl => {
                        self.emit_eval_check(
                            "shift count out of bounds",
                            format!("(bvult {b} (_ bv{w} {w}))"),
                        );
                        Ok(format!("(bvshl {a} {b})"))
                    }
                    BitOp::Shr => {
                        self.emit_eval_check(
                            "shift count out of bounds",
                            format!("(bvult {b} (_ bv{w} {w}))"),
                        );
                        Ok(format!("({shr} {a} {b})"))
                    }
                    BitOp::WrappingShl => {
                        Ok(format!("(bvshl {a} (bvand {b} (_ bv{} {w})))", w - 1))
                    }
                    BitOp::WrappingShr => {
                        Ok(format!("({shr} {a} (bvand {b} (_ bv{} {w})))", w - 1))
                    }
                }
            }
            BvOp::DivRem(dr_op) => {
                let a = self.expr(&args[0])?;
                let b = self.expr(&args[1])?;
                let Type::BitVec(bv_ty) = self.enc.p.tys[args[0].ty.index()] else {
                    unreachable!()
                };
                let w = bv_ty.width.bits();
                self.emit_eval_check("division by zero", format!("(not (= {b} (_ bv0 {w})))"));
                let signed = bv_ty.signedness == Signedness::Signed;
                if signed {
                    let min_bits = 1u64 << (w - 1);
                    let neg1 = bv_ty.width.mask();
                    self.emit_eval_check(
                        "fixed-width integer overflow",
                        format!(
                            "(not (and (= {a} (_ bv{min_bits} {w})) (= {b} (_ bv{neg1} {w}))))"
                        ),
                    );
                }
                let sym = match (dr_op, signed) {
                    (DivRemOp::Div, false) => "bvudiv",
                    (DivRemOp::Rem, false) => "bvurem",
                    (DivRemOp::Div, true) => "bvsdiv",
                    (DivRemOp::Rem, true) => "bvsrem",
                };
                Ok(format!("({sym} {a} {b})"))
            }
            BvOp::Arith(arith_op, mode) => {
                let a = self.expr(&args[0])?;
                let b = self.expr(&args[1])?;
                let Type::BitVec(bv_ty) = self.enc.p.tys[args[0].ty.index()] else {
                    unreachable!()
                };
                let w = bv_ty.width.bits();
                let signed = bv_ty.signedness == Signedness::Signed;
                let op_sym = match arith_op {
                    ArithOp::Add => "bvadd",
                    ArithOp::Sub => "bvsub",
                    ArithOp::Mul => "bvmul",
                };
                match mode {
                    ArithMode::Wrapping => Ok(format!("({op_sym} {a} {b})")),
                    ArithMode::Checked => {
                        match (arith_op, signed) {
                            (ArithOp::Add, false) => {
                                self.emit_eval_check(
                                    "fixed-width integer overflow",
                                    format!(
                                        "(= ((_ extract {w} {w}) (bvadd ((_ zero_extend 1) {a}) ((_ zero_extend 1) {b}))) (_ bv0 1))"
                                    ),
                                );
                            }
                            (ArithOp::Sub, false) => {
                                self.emit_eval_check(
                                    "fixed-width integer overflow",
                                    format!("(bvuge {a} {b})"),
                                );
                            }
                            (ArithOp::Mul, false) => {
                                self.emit_eval_check(
                                    "fixed-width integer overflow",
                                    format!(
                                        "(= ((_ extract {} {w}) (bvmul ((_ zero_extend {w}) {a}) ((_ zero_extend {w}) {b}))) (_ bv0 {w}))",
                                        2 * w - 1,
                                    ),
                                );
                            }
                            (ArithOp::Add | ArithOp::Sub, true) => {
                                let v = self.enc.fresh("bvx");
                                self.emit_eval_check(
                                    "fixed-width integer overflow",
                                    format!(
                                        "(let (({v} ({op_sym} ((_ sign_extend 1) {a}) ((_ sign_extend 1) {b})))) (= ((_ extract {w} {w}) {v}) ((_ extract {} {}) {v})))",
                                        w - 1,
                                        w - 1,
                                    ),
                                );
                            }
                            (ArithOp::Mul, true) => {
                                let v = self.enc.fresh("bvm");
                                self.emit_eval_check(
                                    "fixed-width integer overflow",
                                    format!(
                                        "(let (({v} (bvmul ((_ sign_extend {w}) {a}) ((_ sign_extend {w}) {b})))) (= {v} ((_ sign_extend {w}) ((_ extract {} 0) {v}))))",
                                        w - 1,
                                    ),
                                );
                            }
                        }
                        Ok(format!("({op_sym} {a} {b})"))
                    }
                    ArithMode::Saturating => {
                        let mask = bv_ty.width.mask();
                        match (arith_op, signed) {
                            (ArithOp::Add, false) => {
                                let v = self.enc.fresh("bvs");
                                Ok(format!(
                                    "(let (({v} (bvadd ((_ zero_extend 1) {a}) ((_ zero_extend 1) {b})))) (ite (= ((_ extract {w} {w}) {v}) (_ bv1 1)) (_ bv{mask} {w}) ((_ extract {} 0) {v})))",
                                    w - 1,
                                ))
                            }
                            (ArithOp::Sub, false) => {
                                let va = self.enc.fresh("bva");
                                let vb = self.enc.fresh("bvb");
                                Ok(format!(
                                    "(let (({va} {a}) ({vb} {b})) (ite (bvuge {va} {vb}) (bvsub {va} {vb}) (_ bv0 {w})))"
                                ))
                            }
                            (ArithOp::Mul, false) => {
                                let v = self.enc.fresh("bvm");
                                Ok(format!(
                                    "(let (({v} (bvmul ((_ zero_extend {w}) {a}) ((_ zero_extend {w}) {b})))) (ite (= ((_ extract {} {w}) {v}) (_ bv0 {w})) ((_ extract {} 0) {v}) (_ bv{mask} {w})))",
                                    2 * w - 1,
                                    w - 1,
                                ))
                            }
                            (_, true) => {
                                let pad = if arith_op == ArithOp::Mul { w } else { 1 };
                                let ext_w = w + pad;
                                let (min, max) = bv_ty.bounds();
                                let v = self.enc.fresh("bvs");
                                let min_ext = smt_bv_const(min, ext_w);
                                let max_ext = smt_bv_const(max, ext_w);
                                let min_bv = smt_bv_const(min, w);
                                let max_bv = smt_bv_const(max, w);
                                Ok(format!(
                                    "(let (({v} ({op_sym} ((_ sign_extend {pad}) {a}) ((_ sign_extend {pad}) {b})))) (ite (bvsgt {v} {max_ext}) {max_bv} (ite (bvslt {v} {min_ext}) {min_bv} ((_ extract {} 0) {v}))))",
                                    w - 1,
                                ))
                            }
                        }
                    }
                }
            }
        }
    }

    fn encode_text_op(
        &mut self,
        op: spock_ir::TextOp,
        args: &[Expr],
        ret_ty: Ty,
        span: Span,
    ) -> Result<String, EncodeError> {
        use spock_ir::TextOp as T;
        match op {
            T::CharCode => self.expr(&args[0]),
            T::CharFromCode => {
                let code = self.expr(&args[0])?;
                let Type::Def(tid) = self.enc.p.tys[ret_ty.index()] else { unreachable!() };
                let valid = format!(
                    "(and (<= 0 {code}) (<= {code} 1114111) (not (and (<= 55296 {code}) (<= {code} 57343))))"
                );
                Ok(format!("(ite {valid} (T_{}_c1 {code}) T_{}_c0)", tid.0, tid.0))
            }
            T::CharLenUtf8 => {
                let c = self.expr(&args[0])?;
                Ok(format!("(ite (<= {c} 127) 1 (ite (<= {c} 2047) 2 (ite (<= {c} 65535) 3 4)))"))
            }
            T::CharIsAscii => {
                let c = self.expr(&args[0])?;
                Ok(format!("(<= {c} 127)"))
            }
            T::CharToString => {
                let c = self.expr(&args[0])?;
                self.emit_eval_check(
                    "SMT string alphabet is limited to U+0000..=U+2FFFF",
                    format!("(<= {c} 196607)"),
                );
                Ok(format!("(str.from_code {c})"))
            }
            T::StrLen => {
                let s = self.expr(&args[0])?;
                Ok(format!("(str.len {s})"))
            }
            T::StrConcat => {
                let a = self.expr(&args[0])?;
                let b = self.expr(&args[1])?;
                Ok(format!("(str.++ {a} {b})"))
            }
            T::StrIndex => {
                let s = self.expr(&args[0])?;
                let idx = self.expr(&args[1])?;
                self.emit_eval_check(
                    "string index out of bounds",
                    format!("(and (<= 0 {idx}) (< {idx} (str.len {s})))"),
                );
                Ok(format!("(str.to_code (str.at {s} {idx}))"))
            }
            T::StrSlice => {
                let s = self.expr(&args[0])?;
                let lo = self.expr(&args[1])?;
                let hi = self.expr(&args[2])?;
                self.emit_eval_check(
                    "string slice out of bounds",
                    format!("(and (<= 0 {lo}) (<= {lo} {hi}) (<= {hi} (str.len {s})))"),
                );
                Ok(format!("(str.substr {s} {lo} (- {hi} {lo}))"))
            }
            T::StrContains => {
                let a = self.expr(&args[0])?;
                let b = self.expr(&args[1])?;
                Ok(format!("(str.contains {a} {b})"))
            }
            T::StrStartsWith => {
                let a = self.expr(&args[0])?;
                let b = self.expr(&args[1])?;
                Ok(format!("(str.prefixof {b} {a})"))
            }
            T::StrEndsWith => {
                let a = self.expr(&args[0])?;
                let b = self.expr(&args[1])?;
                Ok(format!("(str.suffixof {b} {a})"))
            }
            T::Lt | T::Le | T::Gt | T::Ge => {
                let a = self.expr(&args[0])?;
                let b = self.expr(&args[1])?;
                let is_char = matches!(self.enc.p.tys[args[0].ty.index()], Type::Char);
                if is_char {
                    let sym = match op {
                        T::Lt => "<",
                        T::Le => "<=",
                        T::Gt => ">",
                        T::Ge => ">=",
                        _ => unreachable!(),
                    };
                    Ok(format!("({sym} {a} {b})"))
                } else {
                    Ok(match op {
                        T::Lt => format!("(str.< {a} {b})"),
                        T::Le => format!("(str.<= {a} {b})"),
                        T::Gt => format!("(str.< {b} {a})"),
                        T::Ge => format!("(str.<= {b} {a})"),
                        _ => unreachable!(),
                    })
                }
            }
            T::StrByteLen | T::StrChars | T::StrBytes | T::StrFromChars => Err(EncodeError::new(
                "SMT does not support UTF-8 byte/char-sequence conversions yet",
                Some(span),
            )),
        }
    }

    fn encode_rational_op(
        &mut self,
        op: spock_ir::RationalOp,
        args: &[Expr],
        span: Span,
    ) -> Result<String, EncodeError> {
        use spock_ir::RationalOp as RO;
        fn eval_const_int(p: &Program, e: &Expr) -> Option<i64> {
            match &e.kind {
                ExprKind::Int(n) => Some(*n),
                ExprKind::Unary(spock_ir::UnOp::Neg, x) => eval_const_int(p, x)?.checked_neg(),
                ExprKind::Const(cid) => {
                    p.consts[cid.index()].value.as_ref().and_then(|v| eval_const_int(p, v))
                }
                _ => None,
            }
        }
        fn eval_const_rat(p: &Program, e: &Expr) -> Option<spock_ir::Rational> {
            match &e.kind {
                ExprKind::Rational(r) => Some(*r),
                ExprKind::Const(cid) => {
                    p.consts[cid.index()].value.as_ref().and_then(|v| eval_const_rat(p, v))
                }
                ExprKind::Builtin(Builtin::Rational(RO::FromInt), xs) if xs.len() == 1 => {
                    Some(spock_ir::Rational::from_i64(eval_const_int(p, &xs[0])?))
                }
                ExprKind::Builtin(Builtin::Rational(RO::New), xs) if xs.len() == 2 => {
                    let n = eval_const_int(p, &xs[0])?;
                    let d = eval_const_int(p, &xs[1])?;
                    spock_ir::Rational::new(n as i128, d as i128)
                }
                ExprKind::Builtin(Builtin::Rational(RO::Neg), xs) if xs.len() == 1 => {
                    eval_const_rat(p, &xs[0])?.checked_neg()
                }
                ExprKind::Builtin(Builtin::Rational(RO::Abs), xs) if xs.len() == 1 => {
                    eval_const_rat(p, &xs[0])?.abs()
                }
                ExprKind::Builtin(Builtin::Rational(RO::Add), xs) if xs.len() == 2 => {
                    eval_const_rat(p, &xs[0])?.checked_add(eval_const_rat(p, &xs[1])?)
                }
                ExprKind::Builtin(Builtin::Rational(RO::Sub), xs) if xs.len() == 2 => {
                    eval_const_rat(p, &xs[0])?.checked_sub(eval_const_rat(p, &xs[1])?)
                }
                ExprKind::Builtin(Builtin::Rational(RO::Mul), xs) if xs.len() == 2 => {
                    eval_const_rat(p, &xs[0])?.checked_mul(eval_const_rat(p, &xs[1])?)
                }
                ExprKind::Builtin(Builtin::Rational(RO::Div), xs) if xs.len() == 2 => {
                    eval_const_rat(p, &xs[0])?.checked_div(eval_const_rat(p, &xs[1])?)
                }
                _ => None,
            }
        }
        let is_const_rat = |e: &Expr| eval_const_rat(self.enc.p, e);
        let emit_rat_overflow = |this: &mut Self| {
            if this.eval_mode == EvalCheckMode::ConstConcrete {
                this.emit_eval_check("rational overflow", "false".to_owned());
            }
        };
        match op {
            RO::New => {
                // Keep SMT inside linear LIRA and total (no variable divisor / div-by-zero).
                let Some(d) = eval_const_int(self.enc.p, &args[1]) else {
                    return Err(EncodeError::new(
                        "SMT requires a constant nonzero denominator in Rational::new",
                        Some(span),
                    ));
                };
                if d == 0 {
                    return Err(EncodeError::new("division by zero in Rational::new", Some(span)));
                }
                if let Some(n) = eval_const_int(self.enc.p, &args[0])
                    && spock_ir::Rational::new(n as i128, d as i128).is_none()
                {
                    emit_rat_overflow(self);
                }
                let a = self.expr(&args[0])?;
                Ok(format!("(/ (to_real {a}) {})", smt_real_int(d)))
            }
            RO::FromInt => {
                let a = self.expr(&args[0])?;
                Ok(format!("(to_real {a})"))
            }
            RO::Add | RO::Sub => {
                if let (Some(ra), Some(rb)) = (is_const_rat(&args[0]), is_const_rat(&args[1])) {
                    let res = if op == RO::Add { ra.checked_add(rb) } else { ra.checked_sub(rb) };
                    if res.is_none() {
                        emit_rat_overflow(self);
                    }
                }
                let a = self.expr(&args[0])?;
                let b = self.expr(&args[1])?;
                let sym = if op == RO::Add { "+" } else { "-" };
                Ok(format!("({sym} {a} {b})"))
            }
            RO::Mul => {
                // Soundness guard: Q and R are elementarily equivalent for linear arithmetic,
                // but diverge for nonlinear constraints (e.g. x * x == 2). Require at least one
                // constant operand so the encoded formula stays strictly inside linear LIRA.
                let ra = is_const_rat(&args[0]);
                let rb = is_const_rat(&args[1]);
                if ra.is_none() && rb.is_none() {
                    return Err(EncodeError::new(
                        "nonlinear Rational multiplication is not supported in SMT (to preserve soundness between Q and R)",
                        Some(span),
                    ));
                }
                if let (Some(ra), Some(rb)) = (ra, rb)
                    && ra.checked_mul(rb).is_none()
                {
                    emit_rat_overflow(self);
                }
                let a = self.expr(&args[0])?;
                let b = self.expr(&args[1])?;
                Ok(format!("(* {a} {b})"))
            }
            RO::Div => {
                let Some(rhs) = is_const_rat(&args[1]) else {
                    return Err(EncodeError::new(
                        "SMT requires a constant nonzero divisor for Rational division",
                        Some(span),
                    ));
                };
                if rhs.num() == 0 {
                    return Err(EncodeError::new(
                        "division by zero in Rational division",
                        Some(span),
                    ));
                }
                if let Some(ra) = is_const_rat(&args[0])
                    && ra.checked_div(rhs).is_none()
                {
                    emit_rat_overflow(self);
                }
                let a = self.expr(&args[0])?;
                let b = self.expr(&args[1])?;
                Ok(format!("(/ {a} {b})"))
            }
            RO::Neg => {
                if let Some(ra) = is_const_rat(&args[0])
                    && ra.checked_neg().is_none()
                {
                    emit_rat_overflow(self);
                }
                let a = self.expr(&args[0])?;
                Ok(format!("(- {a})"))
            }
            RO::Abs => {
                if let Some(ra) = is_const_rat(&args[0])
                    && ra.abs().is_none()
                {
                    emit_rat_overflow(self);
                }
                let a = self.expr(&args[0])?;
                Ok(format!("(ite (< {a} 0.0) (- {a}) {a})"))
            }
            RO::Lt | RO::Le | RO::Gt | RO::Ge => {
                let a = self.expr(&args[0])?;
                let b = self.expr(&args[1])?;
                let sym = match op {
                    RO::Lt => "<",
                    RO::Le => "<=",
                    RO::Gt => ">",
                    RO::Ge => ">=",
                    _ => unreachable!(),
                };
                Ok(format!("({sym} {a} {b})"))
            }
            RO::Floor => {
                let a = self.expr(&args[0])?;
                Ok(format!("(to_int {a})"))
            }
            RO::Ceil => {
                let a = self.expr(&args[0])?;
                Ok(format!("(- (to_int (- {a})))"))
            }
            RO::Trunc => {
                let a = self.expr(&args[0])?;
                Ok(format!("(ite (>= {a} 0.0) (to_int {a}) (- (to_int (- {a}))))"))
            }
            RO::Round => {
                let a = self.expr(&args[0])?;
                Ok(format!(
                    "(ite (>= {a} 0.0) (to_int (+ {a} (/ 1.0 2.0))) (- (to_int (+ (- {a}) (/ 1.0 2.0)))))"
                ))
            }
            RO::IsInt => {
                let a = self.expr(&args[0])?;
                Ok(format!("(is_int {a})"))
            }
            RO::Num | RO::Den => Err(EncodeError::new(
                "Rational::num and Rational::den are not supported in SMT",
                Some(span),
            )),
        }
    }

    fn encode_float_op(
        &mut self,
        op: spock_ir::float::FloatOp,
        args: &[Expr],
        span: Span,
    ) -> Result<String, EncodeError> {
        use spock_ir::float::{FloatOp as F, FloatType as FT};
        let fp_dims = |ft: FT| -> Result<(u32, u32), EncodeError> {
            match ft {
                FT::F8 => Err(EncodeError::new(
                    "SMT does not support f8 (OCP E4M3FN) yet; use f16, f32, or f64",
                    Some(span),
                )),
                FT::F16 => Ok((5, 11)),
                FT::F32 => Ok((8, 24)),
                FT::F64 => Ok((11, 53)),
            }
        };
        match op {
            F::Add | F::Sub | F::Mul | F::Div => {
                let a = self.expr(&args[0])?;
                let b = self.expr(&args[1])?;
                let name = match op {
                    F::Add => "fp.add",
                    F::Sub => "fp.sub",
                    F::Mul => "fp.mul",
                    F::Div => "fp.div",
                    _ => unreachable!(),
                };
                Ok(format!("({name} RNE {a} {b})"))
            }
            F::Rem => Err(EncodeError::new(
                "SMT does not support truncated floating-point remainder (`%`) yet; use `spock check`",
                Some(span),
            )),
            F::Neg => Ok(format!("(fp.neg {})", self.expr(&args[0])?)),
            F::Abs => Ok(format!("(fp.abs {})", self.expr(&args[0])?)),
            F::Min | F::Max => {
                let Type::Float(ft) = self.enc.p.tys[args[0].ty.index()] else { unreachable!() };
                let (eb, sb) = fp_dims(ft)?;
                let a = self.expr(&args[0])?;
                let b = self.expr(&args[1])?;
                let va = self.enc.fresh("fa");
                let vb = self.enc.fresh("fb");
                let (op_name, zero_comb) =
                    if op == F::Min { ("fp.min", "or") } else { ("fp.max", "and") };
                Ok(format!(
                    "(let (({va} {a}) ({vb} {b})) (ite (and (fp.isZero {va}) (fp.isZero {vb})) (ite ({zero_comb} (fp.isNegative {va}) (fp.isNegative {vb})) (_ -zero {eb} {sb}) (_ +zero {eb} {sb})) ({op_name} {va} {vb})))"
                ))
            }
            F::Floor => Ok(format!("(fp.roundToIntegral RTN {})", self.expr(&args[0])?)),
            F::Ceil => Ok(format!("(fp.roundToIntegral RTP {})", self.expr(&args[0])?)),
            F::Round => Ok(format!("(fp.roundToIntegral RNE {})", self.expr(&args[0])?)),
            F::Trunc => Ok(format!("(fp.roundToIntegral RTZ {})", self.expr(&args[0])?)),
            F::Sqrt => Ok(format!("(fp.sqrt RNE {})", self.expr(&args[0])?)),
            F::Eq => Ok(format!("(fp.eq {} {})", self.expr(&args[0])?, self.expr(&args[1])?)),
            F::Ne => Ok(format!("(not (fp.eq {} {}))", self.expr(&args[0])?, self.expr(&args[1])?)),
            F::Lt => Ok(format!("(fp.lt {} {})", self.expr(&args[0])?, self.expr(&args[1])?)),
            F::Le => Ok(format!("(fp.leq {} {})", self.expr(&args[0])?, self.expr(&args[1])?)),
            F::Gt => Ok(format!("(fp.gt {} {})", self.expr(&args[0])?, self.expr(&args[1])?)),
            F::Ge => Ok(format!("(fp.geq {} {})", self.expr(&args[0])?, self.expr(&args[1])?)),
            F::TotalEq => Ok(format!("(= {} {})", self.expr(&args[0])?, self.expr(&args[1])?)),
            F::IsNan => Ok(format!("(fp.isNaN {})", self.expr(&args[0])?)),
            F::IsInfinite => Ok(format!("(fp.isInfinite {})", self.expr(&args[0])?)),
            F::IsFinite => {
                let a = self.expr(&args[0])?;
                Ok(format!("(not (or (fp.isNaN {a}) (fp.isInfinite {a})))"))
            }
            F::Cast(target) => {
                let (eb, sb) = fp_dims(target)?;
                let a = self.expr(&args[0])?;
                Ok(format!("((_ to_fp {eb} {sb}) RNE {a})"))
            }
            F::FromInt(target) => {
                let (eb, sb) = fp_dims(target)?;
                let n = self.expr(&args[0])?;
                Ok(format!("((_ to_fp {eb} {sb}) RNE (to_real {n}))"))
            }
            F::Nan(ft) => {
                let (eb, sb) = fp_dims(ft)?;
                Ok(format!("(_ NaN {eb} {sb})"))
            }
            F::Inf(ft) => {
                let (eb, sb) = fp_dims(ft)?;
                Ok(format!("(_ +oo {eb} {sb})"))
            }
            F::NegInf(ft) => {
                let (eb, sb) = fp_dims(ft)?;
                Ok(format!("(_ -oo {eb} {sb})"))
            }
            F::ToBits | F::FromBits(_) | F::ToInt => Err(EncodeError::new(
                "SMT does not support float bit-reinterpretation or float-to-Int truncation yet",
                Some(span),
            )),
        }
    }

    fn apply_update(
        &mut self,
        cur: String,
        cur_ty: Ty,
        path: &[PathStep],
        val: String,
    ) -> Result<String, EncodeError> {
        let Some((first, rest)) = path.split_first() else {
            return Ok(val);
        };
        match first {
            PathStep::Field(fi) => {
                let Type::Def(tid) = self.enc.p.tys[cur_ty.index()] else { unreachable!() };
                let TypeDefKind::Struct(fields) = &self.enc.p.types[tid.index()].kind else {
                    unreachable!()
                };
                let bname = self.enc.fresh("u");
                self.scope.push(ScopeFrame::Let(bname.clone(), cur.clone()));
                let mut rebuilt = Vec::with_capacity(fields.len());
                let res = (|| -> Result<(), EncodeError> {
                    for (i, f) in fields.iter().enumerate() {
                        let old = format!("(T_{}_f{i} {bname})", tid.0);
                        if i as u32 == *fi {
                            rebuilt.push(self.apply_update(old, f.ty, rest, val.clone())?);
                        } else {
                            rebuilt.push(old);
                        }
                    }
                    Ok(())
                })();
                self.scope.pop();
                res?;
                Ok(format!("(let (({bname} {cur})) (mk_T_{} {}))", tid.0, rebuilt.join(" ")))
            }
            PathStep::Component(ci) => {
                let Type::Tuple(elems) = &self.enc.p.tys[cur_ty.index()] else { unreachable!() };
                let ct = self.enc.canon(cur_ty).0;
                let bname = self.enc.fresh("u");
                self.scope.push(ScopeFrame::Let(bname.clone(), cur.clone()));
                let mut rebuilt = Vec::with_capacity(elems.len());
                let res = (|| -> Result<(), EncodeError> {
                    for (i, &et) in elems.iter().enumerate() {
                        let old = format!("(tup_{ct}_{i} {bname})");
                        if i as u32 == *ci {
                            rebuilt.push(self.apply_update(old, et, rest, val.clone())?);
                        } else {
                            rebuilt.push(old);
                        }
                    }
                    Ok(())
                })();
                self.scope.pop();
                res?;
                Ok(format!("(let (({bname} {cur})) (mk_Tup_{ct} {}))", rebuilt.join(" ")))
            }
            PathStep::Index(key_expr) => {
                let k = self.expr(key_expr)?;
                match &self.enc.p.tys[cur_ty.index()] {
                    Type::Map(_, vt) => {
                        let cv = self.enc.canon(*vt).0;
                        if !rest.is_empty() {
                            self.emit_eval_check(
                                "the key isn't in the map",
                                format!("((_ is OptSome_{cv}) (select {cur} {k}))"),
                            );
                        }
                        let bname = self.enc.fresh("u");
                        let kname = self.enc.fresh("uk");
                        let old = format!("(opt_val_{cv} (select {bname} {kname}))");
                        self.scope.push(ScopeFrame::Let(bname.clone(), cur.clone()));
                        self.scope.push(ScopeFrame::Let(kname.clone(), k.clone()));
                        if !rest.is_empty() {
                            self.scope.push(ScopeFrame::Guard(format!(
                                "((_ is OptSome_{cv}) (select {bname} {kname}))"
                            )));
                        }
                        let new_v = self.apply_update(old, *vt, rest, val);
                        if !rest.is_empty() {
                            self.scope.pop();
                        }
                        self.scope.pop();
                        self.scope.pop();
                        let new_v = new_v?;
                        Ok(format!(
                            "(let (({bname} {cur}) ({kname} {k})) \
                             (store {bname} {kname} (OptSome_{cv} {new_v})))"
                        ))
                    }
                    Type::Seq(et) => {
                        let bname = self.enc.fresh("u");
                        let iname = self.enc.fresh("ui");
                        self.emit_eval_check(
                            "index out of range for sequence",
                            format!("(and (<= 0 {k}) (< {k} (seq.len {cur})))"),
                        );
                        let old = format!("(seq.nth {bname} {iname})");
                        self.scope.push(ScopeFrame::Let(bname.clone(), cur.clone()));
                        self.scope.push(ScopeFrame::Let(iname.clone(), k.clone()));
                        self.scope.push(ScopeFrame::Guard(format!(
                            "(and (<= 0 {iname}) (< {iname} (seq.len {bname})))"
                        )));
                        let new_v = self.apply_update(old, *et, rest, val);
                        self.scope.pop();
                        self.scope.pop();
                        self.scope.pop();
                        let new_v = new_v?;
                        // Z3 5.4.1 does not expose `seq.update`; decompose using standard
                        // `seq.extract` + `seq.unit` + `seq.++` (supported by both Z3 and cvc5).
                        Ok(format!(
                            "(let (({bname} {cur}) ({iname} {k})) \
                             (seq.++ (seq.extract {bname} 0 {iname}) \
                                     (seq.unit {new_v}) \
                                     (seq.extract {bname} (+ {iname} 1) (- (- (seq.len {bname}) {iname}) 1))))"
                        ))
                    }
                    _ => unreachable!("index update on non-map/seq"),
                }
            }
        }
    }

    /// Recognizes small exact cardinality comparisons (`== 0`, `!= 0`, `> 0`, `<= 0`, `>= 1`,
    /// `< 1`, and — for unbounded sets/maps where finite summation is unavailable — `<= 1`,
    /// `< 2`, `>= 2`, `> 1`, `== 1`, `!= 1` and swapped operands), lowering them directly to
    /// exact array equality or first-order quantifiers.
    fn try_encode_len_zero_cmp(
        &mut self,
        op: BinOp,
        a: &Expr,
        b: &Expr,
    ) -> Result<Option<String>, EncodeError> {
        #[derive(Clone, Copy)]
        enum LenCmp {
            Empty,
            NonEmpty,
            AtMostOne,
            AtLeastTwo,
            ExactlyOne,
            NotOne,
        }
        fn extract<'e>(lhs: &'e Expr, rhs: &Expr) -> Option<(&'e Expr, i64)> {
            if let (ExprKind::Builtin(Builtin::Len, args), ExprKind::Int(n)) =
                (&lhs.kind, &rhs.kind)
            {
                Some((&args[0], *n))
            } else {
                None
            }
        }
        let (coll, cmp) = if let Some((c, n)) = extract(a, b) {
            match (op, n) {
                (BinOp::Eq | BinOp::Le, 0) | (BinOp::Lt, 1) => (c, LenCmp::Empty),
                (BinOp::Ne | BinOp::Gt, 0) | (BinOp::Ge, 1) => (c, LenCmp::NonEmpty),
                (BinOp::Le, 1) | (BinOp::Lt, 2) => (c, LenCmp::AtMostOne),
                (BinOp::Ge, 2) | (BinOp::Gt, 1) => (c, LenCmp::AtLeastTwo),
                (BinOp::Eq, 1) => (c, LenCmp::ExactlyOne),
                (BinOp::Ne, 1) => (c, LenCmp::NotOne),
                _ => return Ok(None),
            }
        } else if let Some((c, n)) = extract(b, a) {
            match (op, n) {
                (BinOp::Eq | BinOp::Ge, 0) | (BinOp::Gt, 1) => (c, LenCmp::Empty),
                (BinOp::Ne | BinOp::Lt, 0) | (BinOp::Le, 1) => (c, LenCmp::NonEmpty),
                (BinOp::Ge, 1) | (BinOp::Gt, 2) => (c, LenCmp::AtMostOne),
                (BinOp::Le, 2) | (BinOp::Lt, 1) => (c, LenCmp::AtLeastTwo),
                (BinOp::Eq, 1) => (c, LenCmp::ExactlyOne),
                (BinOp::Ne, 1) => (c, LenCmp::NotOne),
                _ => return Ok(None),
            }
        } else {
            return Ok(None);
        };
        // Keep quantifier-free exact summation when a small finite domain is already available
        // for `1`/`2` comparisons; only lower to first-order quantifiers when unbounded.
        if !matches!(cmp, LenCmp::Empty | LenCmp::NonEmpty) {
            match &self.enc.p.tys[coll.ty.index()] {
                Type::Set(et) => {
                    let has_finite = self.enc.exact_sort_elements(*et, 64).is_some()
                        || (self.expr_is_typeok(coll)
                            && self.enc.domain_type_elements(*et, 64).is_some());
                    if has_finite {
                        return Ok(None);
                    }
                }
                Type::Map(kt, _) => {
                    let has_finite = self.enc.exact_sort_elements(*kt, 64).is_some()
                        || (self.expr_is_typeok(coll)
                            && self.enc.domain_type_elements(*kt, 64).is_some());
                    if has_finite {
                        return Ok(None);
                    }
                }
                Type::Seq(_) => return Ok(None),
                _ => return Ok(None),
            }
        }
        let sc = self.expr(coll)?;
        let ty = self.enc.p.tys[coll.ty.index()].clone();
        match ty {
            Type::Set(et) => {
                let sort = self.enc.sort(coll.ty);
                let empty = format!("(= {sc} ((as const {sort}) false))");
                let es = self.enc.sort(et);
                let res = match cmp {
                    LenCmp::Empty => empty,
                    LenCmp::NonEmpty => format!("(not {empty})"),
                    LenCmp::AtMostOne => {
                        let x1 = self.enc.fresh("u1");
                        let x2 = self.enc.fresh("u2");
                        format!(
                            "(forall (({x1} {es}) ({x2} {es})) (=> (and (select {sc} {x1}) (select {sc} {x2})) (= {x1} {x2})))"
                        )
                    }
                    LenCmp::AtLeastTwo => {
                        let x1 = self.enc.fresh("u1");
                        let x2 = self.enc.fresh("u2");
                        format!(
                            "(exists (({x1} {es}) ({x2} {es})) (and (select {sc} {x1}) (select {sc} {x2}) (not (= {x1} {x2}))))"
                        )
                    }
                    LenCmp::ExactlyOne => {
                        let x0 = self.enc.fresh("u0");
                        let x1 = self.enc.fresh("u1");
                        let x2 = self.enc.fresh("u2");
                        format!(
                            "(and (exists (({x0} {es})) (select {sc} {x0})) (forall (({x1} {es}) ({x2} {es})) (=> (and (select {sc} {x1}) (select {sc} {x2})) (= {x1} {x2}))))"
                        )
                    }
                    LenCmp::NotOne => {
                        let x1 = self.enc.fresh("u1");
                        let x2 = self.enc.fresh("u2");
                        format!(
                            "(or {empty} (exists (({x1} {es}) ({x2} {es})) (and (select {sc} {x1}) (select {sc} {x2}) (not (= {x1} {x2})))))"
                        )
                    }
                };
                Ok(Some(res))
            }
            Type::Map(kt, vt) => {
                let cv = self.enc.canon(vt).0;
                let sort = self.enc.sort(coll.ty);
                let empty = format!("(= {sc} ((as const {sort}) OptNone_{cv}))");
                let ks = self.enc.sort(kt);
                let has = |k: &str| format!("((_ is OptSome_{cv}) (select {sc} {k}))");
                let res = match cmp {
                    LenCmp::Empty => empty,
                    LenCmp::NonEmpty => format!("(not {empty})"),
                    LenCmp::AtMostOne => {
                        let k1 = self.enc.fresh("k1");
                        let k2 = self.enc.fresh("k2");
                        format!(
                            "(forall (({k1} {ks}) ({k2} {ks})) (=> (and {} {}) (= {k1} {k2})))",
                            has(&k1),
                            has(&k2),
                        )
                    }
                    LenCmp::AtLeastTwo => {
                        let k1 = self.enc.fresh("k1");
                        let k2 = self.enc.fresh("k2");
                        format!(
                            "(exists (({k1} {ks}) ({k2} {ks})) (and {} {} (not (= {k1} {k2}))))",
                            has(&k1),
                            has(&k2),
                        )
                    }
                    LenCmp::ExactlyOne => {
                        let k0 = self.enc.fresh("k0");
                        let k1 = self.enc.fresh("k1");
                        let k2 = self.enc.fresh("k2");
                        format!(
                            "(and (exists (({k0} {ks})) {}) (forall (({k1} {ks}) ({k2} {ks})) (=> (and {} {}) (= {k1} {k2}))))",
                            has(&k0),
                            has(&k1),
                            has(&k2),
                        )
                    }
                    LenCmp::NotOne => {
                        let k1 = self.enc.fresh("k1");
                        let k2 = self.enc.fresh("k2");
                        format!(
                            "(or {empty} (exists (({k1} {ks}) ({k2} {ks})) (and {} {} (not (= {k1} {k2})))))",
                            has(&k1),
                            has(&k2),
                        )
                    }
                };
                Ok(Some(res))
            }
            Type::Seq(_) => {
                let empty = format!("(= (seq.len {sc}) 0)");
                Ok(Some(match cmp {
                    LenCmp::Empty => empty,
                    LenCmp::NonEmpty => format!("(not {empty})"),
                    _ => unreachable!(),
                }))
            }
            _ => Ok(None),
        }
    }

    /// Exact cardinality of a `Set<T>` expression. Never emits an approximate one-sided Skolem
    /// (which would be unsound under `enabled(...)` and cause spurious violations in BMC).
    fn encode_set_len(&mut self, target: &Expr, span: Span) -> Result<String, EncodeError> {
        let Type::Set(et) = self.enc.p.tys[target.ty.index()] else { unreachable!() };
        // 1. Finite set literal `{e1, ..., ek}`: exact dedup sum for any element type.
        if let ExprKind::Set(elems) = &target.kind {
            if elems.is_empty() {
                return Ok("0".to_owned());
            }
            let mut vals = Vec::with_capacity(elems.len());
            for el in elems {
                vals.push(self.expr(el)?);
            }
            let mut terms = vec!["1".to_owned()];
            for i in 1..vals.len() {
                let dup: Vec<String> =
                    (0..i).map(|j| format!("(= {} {})", vals[i], vals[j])).collect();
                terms.push(format!("(ite {} 0 1)", smt_or(&dup)));
            }
            return Ok(if terms.len() == 1 {
                terms[0].clone()
            } else {
                format!("(+ {})", terms.join(" "))
            });
        }
        // 1b. Integer ranges `(lo..=hi).len()` and `(lo..hi).len()`: exact arithmetic length.
        if let ExprKind::Builtin(Builtin::RangeSet, args) = &target.kind {
            let lo = self.expr(&args[0])?;
            let hi = self.expr(&args[1])?;
            return Ok(format!("(ite (<= {lo} {hi}) (+ (- {hi} {lo}) 1) 0)"));
        }
        if let ExprKind::Builtin(Builtin::RangeSetExcl, args) = &target.kind {
            let lo = self.expr(&args[0])?;
            let hi = self.expr(&args[1])?;
            return Ok(format!("(ite (< {lo} {hi}) (- {hi} {lo}) 0)"));
        }
        // 2. `base | {e1, ..., ek}` or `{e1, ..., ek} | base`: exact `len(base) + new_elems`.
        if let ExprKind::Binary(BinOp::Union, a, b) = &target.kind {
            if let ExprKind::Set(elems) = &b.kind {
                return self.encode_set_len_delta(a, elems, true, span);
            }
            if let ExprKind::Set(elems) = &a.kind {
                return self.encode_set_len_delta(b, elems, true, span);
            }
        }
        // 3. `base - {e1, ..., ek}`: exact `len(base) - removed_elems`.
        if let ExprKind::Binary(BinOp::Diff, a, b) = &target.kind
            && let ExprKind::Set(elems) = &b.kind
        {
            return self.encode_set_len_delta(a, elems, false, span);
        }
        // 4. Non-recursive helper call returning `Set`: inline to compute exact length.
        if let ExprKind::Call(fid, call_args) = &target.kind {
            let f = &self.enc.p.fns[fid.index()];
            if !f.recursive {
                return self.inline_call_with(*fid, call_args, |inner, body| {
                    inner.encode_set_len(body, span)
                });
            }
        }
        // 5. Finite exact sort, or finite Range domain when `target` is syntactically `TypeOK`.
        let elems = self.enc.exact_sort_elements(et, 64).or_else(|| {
            self.expr_is_typeok(target).then(|| self.enc.domain_type_elements(et, 64)).flatten()
        });
        let Some(elems) = elems else {
            return Err(EncodeError::new(
                "Set::len on an unbounded or out-of-range set is not supported in SMT \
                 (hint: `len() == 0`, `<= 1`, `== 1`, `>= 2` work directly; other cardinalities \
                 can be written with `all`/`any` quantifiers)",
                Some(span),
            ));
        };
        if elems.is_empty() {
            let _ = self.expr(target)?;
            return Ok("0".to_owned());
        }
        let s = self.expr(target)?;
        let terms: Vec<String> =
            elems.into_iter().map(|e| format!("(ite (select {s} {e}) 1 0)")).collect();
        Ok(format!("(+ 0 {})", terms.join(" ")))
    }

    fn encode_set_len_delta(
        &mut self,
        base: &Expr,
        elems: &[Expr],
        adding: bool,
        span: Span,
    ) -> Result<String, EncodeError> {
        let mut acc_len = self.encode_set_len(base, span)?;
        if elems.is_empty() {
            return Ok(acc_len);
        }
        let mut acc_set = self.expr(base)?;
        for el in elems {
            let se = self.expr(el)?;
            if adding {
                acc_len = format!("(+ {acc_len} (ite (select {acc_set} {se}) 0 1))");
                acc_set = format!("(store {acc_set} {se} true)");
            } else {
                acc_len = format!("(- {acc_len} (ite (select {acc_set} {se}) 1 0))");
                acc_set = format!("(store {acc_set} {se} false)");
            }
        }
        Ok(acc_len)
    }

    /// Exact cardinality of a `Map<K, V>` expression. Never emits an approximate one-sided Skolem.
    fn encode_map_len(&mut self, target: &Expr, span: Span) -> Result<String, EncodeError> {
        let Type::Map(kt, vt) = self.enc.p.tys[target.ty.index()] else { unreachable!() };
        let cv = self.enc.canon(vt).0;
        // 1. Finite map literal `{k1 -> v1, ...}`: encode keys, values, and duplicate-key
        //    checks so evaluation errors inside map literals are never skipped.
        if let ExprKind::Map(pairs) = &target.kind {
            if pairs.is_empty() {
                return Ok("0".to_owned());
            }
            let mut ks = Vec::with_capacity(pairs.len());
            for (k, v) in pairs {
                let sk = self.expr(k)?;
                let _ = self.expr(v)?;
                if !ks.is_empty() {
                    let dup: Vec<String> =
                        ks.iter().map(|prev| format!("(= {sk} {prev})")).collect();
                    self.emit_eval_check(
                        "duplicate key in map literal",
                        format!("(not {})", smt_or(&dup)),
                    );
                }
                ks.push(sk);
            }
            let mut terms = vec!["1".to_owned()];
            for i in 1..ks.len() {
                let dup: Vec<String> = (0..i).map(|j| format!("(= {} {})", ks[i], ks[j])).collect();
                terms.push(format!("(ite {} 0 1)", smt_or(&dup)));
            }
            return Ok(if terms.len() == 1 {
                terms[0].clone()
            } else {
                format!("(+ {})", terms.join(" "))
            });
        }
        // 2. Map comprehension `{ k -> v for k in dom }`: encode `value` under the binder so
        //    its evaluation/choose checks are emitted before returning the domain's cardinality.
        if let ExprKind::MapOf { local, domain, value } = &target.kind {
            let dom_len = match domain.as_ref() {
                Domain::Set(dom) => Some(self.encode_set_len(dom, span)?),
                Domain::Type(dty) => {
                    self.enc.domain_type_elements(*dty, 64).map(|keys| keys.len().to_string())
                }
            };
            if let Some(len_smt) = dom_len {
                let dom_tok = self.domain_binds_typeok(*local, domain);
                if let Domain::Type(dty) = domain.as_ref()
                    && let Some(keys) = self.enc.domain_type_elements(*dty, 32)
                {
                    for k_smt in keys {
                        let prev = self.env.insert(*local, k_smt);
                        let prev_origin = self.origins.remove(local);
                        let had_tok = if dom_tok {
                            !self.typeok_locals.insert(*local)
                        } else {
                            self.typeok_locals.remove(local)
                        };
                        let res = self.expr(value);
                        if had_tok {
                            self.typeok_locals.insert(*local);
                        } else {
                            self.typeok_locals.remove(local);
                        }
                        if let Some(o) = prev_origin {
                            self.origins.insert(*local, o);
                        }
                        match prev {
                            Some(old) => {
                                self.env.insert(*local, old);
                            }
                            None => {
                                self.env.remove(local);
                            }
                        }
                        res?;
                    }
                } else {
                    let ksort = self.enc.sort(kt);
                    let kvar = self.enc.fresh("mk");
                    let scope_len = self.scope.len();
                    self.scope.push(ScopeFrame::Bound(kvar.clone(), ksort));
                    let in_dom = match self.in_domain(&kvar, kt, domain) {
                        Ok(v) => v,
                        Err(err) => {
                            self.scope.truncate(scope_len);
                            return Err(err);
                        }
                    };
                    if in_dom != "true" {
                        self.scope.push(ScopeFrame::Guard(in_dom));
                    }
                    let prev = self.env.insert(*local, kvar);
                    let prev_origin = self.origins.remove(local);
                    let had_tok = if dom_tok {
                        !self.typeok_locals.insert(*local)
                    } else {
                        self.typeok_locals.remove(local)
                    };
                    let res = self.expr(value);
                    if had_tok {
                        self.typeok_locals.insert(*local);
                    } else {
                        self.typeok_locals.remove(local);
                    }
                    if let Some(o) = prev_origin {
                        self.origins.insert(*local, o);
                    }
                    match prev {
                        Some(old) => {
                            self.env.insert(*local, old);
                        }
                        None => {
                            self.env.remove(local);
                        }
                    }
                    self.scope.truncate(scope_len);
                    res?;
                }
                return Ok(len_smt);
            }
        }
        // 3. `m.update(k, v)` on single-key map updates.
        if let ExprKind::Update { base, updates } = &target.kind
            && updates.iter().all(|(p, _)| matches!(p.as_slice(), [PathStep::Index(_)]))
        {
            let mut acc_len = self.encode_map_len(base, span)?;
            let mut acc_map = self.expr(base)?;
            for (path, val_expr) in updates {
                let [PathStep::Index(k_expr)] = path.as_slice() else { unreachable!() };
                let sk = self.expr(k_expr)?;
                let sv = self.expr(val_expr)?;
                acc_len = format!(
                    "(+ {acc_len} (ite ((_ is OptSome_{cv}) (select {acc_map} {sk})) 0 1))"
                );
                acc_map = format!("(store {acc_map} {sk} (OptSome_{cv} {sv}))");
            }
            return Ok(acc_len);
        }
        // 4. `m.remove(k)`.
        if let ExprKind::Builtin(Builtin::Remove, rargs) = &target.kind {
            let base_len = self.encode_map_len(&rargs[0], span)?;
            let base_map = self.expr(&rargs[0])?;
            let sk = self.expr(&rargs[1])?;
            return Ok(format!(
                "(- {base_len} (ite ((_ is OptSome_{cv}) (select {base_map} {sk})) 1 0))"
            ));
        }
        // 5. Non-recursive helper call returning `Map`: inline to compute exact length.
        if let ExprKind::Call(fid, call_args) = &target.kind {
            let f = &self.enc.p.fns[fid.index()];
            if !f.recursive {
                return self.inline_call_with(*fid, call_args, |inner, body| {
                    inner.encode_map_len(body, span)
                });
            }
        }
        // 6. Finite exact sort, or finite Range domain when `target` is syntactically `TypeOK`.
        let keys = self.enc.exact_sort_elements(kt, 64).or_else(|| {
            self.expr_is_typeok(target).then(|| self.enc.domain_type_elements(kt, 64)).flatten()
        });
        let Some(keys) = keys else {
            return Err(EncodeError::new(
                "Map::len on an unbounded or out-of-range map is not supported in SMT",
                Some(span),
            ));
        };
        if keys.is_empty() {
            let _ = self.expr(target)?;
            return Ok("0".to_owned());
        }
        let s = self.expr(target)?;
        let terms: Vec<String> = keys
            .into_iter()
            .map(|k| format!("(ite ((_ is OptSome_{cv}) (select {s} {k})) 1 0)"))
            .collect();
        Ok(format!("(+ 0 {})", terms.join(" ")))
    }

    fn inline_call_with<F>(
        &mut self,
        fid: FnId,
        args: &[Expr],
        encode_body: F,
    ) -> Result<String, EncodeError>
    where
        F: FnOnce(&mut ExprCtx<'_, 'p>, &'p Expr) -> Result<String, EncodeError>,
    {
        let f = &self.enc.p.fns[fid.index()];
        let mut evaled = Vec::with_capacity(args.len());
        let mut arg_tok = Vec::with_capacity(args.len());
        let mut arg_origins = Vec::with_capacity(args.len());
        let mut arg_bounds = Vec::with_capacity(args.len());
        for (i, a) in args.iter().enumerate() {
            let param_ty = f.locals[i].ty;
            arg_tok.push(self.expr_within_ty(a, param_ty));
            arg_origins.push(self.val_origin(a));
            arg_bounds.push(self.expr_int_bounds(a));
            evaled.push(self.expr(a)?);
        }
        let mut inner_env = FxHashMap::default();
        let mut inner_scope = self.scope.clone();
        let mut inner_tok = FxHashSet::default();
        let mut inner_origins = FxHashMap::default();
        let mut inner_bounds = FxHashMap::default();
        let mut bindings = Vec::with_capacity(evaled.len());
        for (i, arg) in evaled.into_iter().enumerate() {
            let v = self.enc.fresh("arg");
            bindings.push(format!("({v} {arg})"));
            inner_scope.push(ScopeFrame::Let(v.clone(), arg));
            inner_env.insert(LocalId(i as u32), v);
            if arg_tok[i] {
                inner_tok.insert(LocalId(i as u32));
            }
            if let Some(o) = arg_origins[i].clone() {
                inner_origins.insert(LocalId(i as u32), o);
            }
            if let Some(b) = arg_bounds[i] {
                inner_bounds.insert(LocalId(i as u32), b);
            }
        }
        let mut inner = ExprCtx {
            enc: self.enc,
            locals: &f.locals,
            env: inner_env,
            scope: inner_scope,
            skolems: Vec::new(),
            axioms: Vec::new(),
            has_unbounded_choose: false,
            choose_defined: Vec::new(),
            eval_mode: self.eval_mode,
            eval_checks: Vec::new(),
            cur_span: self.cur_span,
            in_unordered_short_circuit: self.in_unordered_short_circuit,
            typeok_locals: inner_tok,
            local_bounds: inner_bounds,
            origins: inner_origins,
        };
        let body = encode_body(&mut inner, &f.body)?;
        self.skolems.extend(inner.skolems);
        self.axioms.extend(inner.axioms);
        self.has_unbounded_choose |= inner.has_unbounded_choose;
        self.choose_defined.extend(inner.choose_defined);
        self.eval_checks.extend(inner.eval_checks);
        if bindings.is_empty() {
            Ok(body)
        } else {
            Ok(format!("(let ({}) {body})", bindings.join(" ")))
        }
    }

    fn call_fn(
        &mut self,
        fid: FnId,
        args: Vec<String>,
        arg_typeok: &[bool],
        arg_origins: &[Option<ValOrigin>],
        arg_bounds: &[Option<(i64, i64)>],
    ) -> Result<String, EncodeError> {
        if self.enc.fn_defined.contains(&fid) {
            return if args.is_empty() {
                Ok(format!("fn_{}", fid.0))
            } else {
                Ok(format!("(fn_{} {})", fid.0, args.join(" ")))
            };
        }
        let f = &self.enc.p.fns[fid.index()];
        if f.recursive {
            return Err(EncodeError::new(
                format!(
                    "recursive function `{}` is not supported by automatic SMT yet; \
                     use `spock check`",
                    f.name
                ),
                Some(f.span),
            ));
        }
        let mut inner_env = FxHashMap::default();
        let mut inner_scope = self.scope.clone();
        let mut inner_tok = FxHashSet::default();
        let mut inner_origins = FxHashMap::default();
        let mut inner_bounds = FxHashMap::default();
        let mut bindings = Vec::with_capacity(args.len());
        for (i, arg) in args.into_iter().enumerate() {
            let v = self.enc.fresh("arg");
            bindings.push(format!("({v} {arg})"));
            inner_scope.push(ScopeFrame::Let(v.clone(), arg));
            inner_env.insert(LocalId(i as u32), v);
            if arg_typeok.get(i).copied().unwrap_or(false) {
                inner_tok.insert(LocalId(i as u32));
            }
            if let Some(o) = arg_origins.get(i).and_then(|o| o.clone()) {
                inner_origins.insert(LocalId(i as u32), o);
            }
            if let Some(b) = arg_bounds.get(i).copied().flatten() {
                inner_bounds.insert(LocalId(i as u32), b);
            }
        }
        let mut inner = ExprCtx {
            enc: self.enc,
            locals: &f.locals,
            env: inner_env,
            scope: inner_scope,
            skolems: Vec::new(),
            axioms: Vec::new(),
            has_unbounded_choose: false,
            choose_defined: Vec::new(),
            eval_mode: self.eval_mode,
            eval_checks: Vec::new(),
            cur_span: self.cur_span,
            in_unordered_short_circuit: self.in_unordered_short_circuit,
            typeok_locals: inner_tok,
            local_bounds: inner_bounds,
            origins: inner_origins,
        };
        let body = inner.expr(&f.body)?;
        self.skolems.extend(inner.skolems);
        self.axioms.extend(inner.axioms);
        self.has_unbounded_choose |= inner.has_unbounded_choose;
        self.choose_defined.extend(inner.choose_defined);
        self.eval_checks.extend(inner.eval_checks);
        if bindings.is_empty() {
            Ok(body)
        } else {
            Ok(format!("(let ({}) {body})", bindings.join(" ")))
        }
    }

    fn in_domain(&mut self, var: &str, ty: Ty, dom: &Domain) -> Result<String, EncodeError> {
        match dom {
            Domain::Type(t) => {
                let check_ty = if self.enc.ty_needs_typeok(*t) { *t } else { ty };
                if self.enc.ty_needs_typeok(check_ty) {
                    Ok(format!("(typeok_{} {var})", check_ty.0))
                } else {
                    Ok("true".to_owned())
                }
            }
            Domain::Set(set_expr) => self.encode_set_member(var, ty, set_expr),
        }
    }

    /// Directly encodes `var in set_expr`, β-reducing set literals, boolean set ops (`|`, `&`,
    /// `-`), comprehensions, `RangeSet`, `Maps`, and `Subsets` without allocating intermediate
    /// array lambdas or `store` wrappers.
    fn encode_set_member(
        &mut self,
        var: &str,
        ty: Ty,
        set_expr: &Expr,
    ) -> Result<String, EncodeError> {
        match &set_expr.kind {
            ExprKind::Set(elems) => {
                let mut disj = Vec::with_capacity(elems.len());
                for el in elems {
                    let se = self.expr(el)?;
                    disj.push(format!("(= {var} {se})"));
                }
                Ok(smt_or(&disj))
            }
            ExprKind::Binary(BinOp::Union, a, b) => {
                let ma = self.encode_set_member(var, ty, a)?;
                let mb = self.encode_set_member(var, ty, b)?;
                Ok(format!("(or {ma} {mb})"))
            }
            ExprKind::Binary(BinOp::Intersect, a, b) => {
                let ma = self.encode_set_member(var, ty, a)?;
                let mb = self.encode_set_member(var, ty, b)?;
                Ok(format!("(and {ma} {mb})"))
            }
            ExprKind::Binary(BinOp::Diff, a, b) => {
                let ma = self.encode_set_member(var, ty, a)?;
                let mb = self.encode_set_member(var, ty, b)?;
                Ok(format!("(and {ma} (not {mb}))"))
            }
            ExprKind::SetOf { binders, filter, value } => {
                self.encode_setof_member(var, false, binders, filter.as_deref(), value)
            }
            ExprKind::Builtin(Builtin::RangeSet, args) => {
                let lo = self.expr(&args[0])?;
                let hi = self.expr(&args[1])?;
                Ok(format!("(and (<= {lo} {var}) (<= {var} {hi}))"))
            }
            ExprKind::Builtin(Builtin::RangeSetExcl, args) => {
                let lo = self.expr(&args[0])?;
                let hi = self.expr(&args[1])?;
                Ok(format!("(and (<= {lo} {var}) (< {var} {hi}))"))
            }
            ExprKind::Builtin(Builtin::Maps, args) => {
                let dom_s = self.expr(&args[0])?;
                let cod_s = self.expr(&args[1])?;
                let Type::Map(kt, vt) = self.enc.p.tys[ty.index()] else { unreachable!() };
                let cv = self.enc.canon(vt).0;
                let ks = self.enc.sort(kt);
                let k = self.enc.fresh("k");
                Ok(format!(
                    "(forall (({k} {ks})) \
                     (and (= ((_ is OptSome_{cv}) (select {var} {k})) (select {dom_s} {k})) \
                          (=> ((_ is OptSome_{cv}) (select {var} {k})) \
                              (select {cod_s} (opt_val_{cv} (select {var} {k}))))))"
                ))
            }
            ExprKind::Builtin(Builtin::Subsets, args) => {
                let sup_s = self.expr(&args[0])?;
                let Type::Set(et) = self.enc.p.tys[ty.index()] else { unreachable!() };
                if let Some(elems) = self.enc.exact_sort_elements(et, 16) {
                    let conds: Vec<String> = elems
                        .into_iter()
                        .map(|el| format!("(=> (select {var} {el}) (select {sup_s} {el}))"))
                        .collect();
                    return Ok(smt_and(&conds));
                }
                let es = self.enc.sort(et);
                let x = self.enc.fresh("x");
                Ok(format!("(forall (({x} {es})) (=> (select {var} {x}) (select {sup_s} {x})))"))
            }
            _ => {
                let set = self.expr(set_expr)?;
                Ok(format!("(select {set} {var})"))
            }
        }
    }
}

pub fn smt_int(n: i64) -> String {
    if n < 0 { format!("(- {})", (n as i128).unsigned_abs()) } else { n.to_string() }
}

fn smt_i128(n: i128) -> String {
    if n < 0 { format!("(- {})", n.unsigned_abs()) } else { n.to_string() }
}

fn smt_bitvec(bv: spock_ir::bitvec::BitVec) -> String {
    format!("(_ bv{} {})", bv.bits(), bv.ty().width.bits())
}

fn smt_bv_const(value: i128, width: u32) -> String {
    debug_assert!((1..=128).contains(&width));
    let mask: u128 = if width == 128 { u128::MAX } else { (1u128 << width) - 1 };
    let bits = (value as u128) & mask;
    format!("(_ bv{bits} {width})")
}

/// Encodes a Rust UTF-8 string as an SMT-LIB2 2.6 string literal (`""` for quote, `\u{5c}` for
/// backslash so sequences like `\u{41}` are never interpreted as SMT-LIB escapes, and `\u{HHHH}`
/// for non-printable-ASCII Unicode scalars).
pub fn smt_string(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\"\""),
            '\\' => out.push_str("\\u{5c}"),
            c if (' '..='~').contains(&c) => out.push(c),
            c => {
                use std::fmt::Write as _;
                let _ = write!(out, "\\u{{{:x}}}", c as u32);
            }
        }
    }
    out.push('"');
    out
}

fn smt_string_checked(s: &str, span: Option<Span>) -> Result<String, EncodeError> {
    if let Some(ch) = s.chars().find(|&c| (c as u32) > 0x2FFFF) {
        return Err(EncodeError::new(
            format!(
                "SMT string theory only supports Unicode scalar values up to U+2FFFF (found U+{:04X}); use `spock check`",
                ch as u32
            ),
            span,
        ));
    }
    Ok(smt_string(s))
}

fn is_uninhabited_apply_fn(p: &Program, f: &spock_ir::Function) -> bool {
    if !f.name.starts_with("__apply_") {
        return false;
    }
    let ExprKind::Match { arms, .. } = &f.body.kind else {
        return false;
    };
    if arms.len() != 1 {
        return false;
    }
    let (Pattern::Ctor(tid, 0, pats), _) = &arms[0] else {
        return false;
    };
    if !pats.is_empty() {
        return false;
    }
    matches!(
        &p.types[tid.index()].kind,
        TypeDefKind::Variant(ctors) if ctors.len() == 1 && ctors[0].name == "__Empty"
    )
}

fn smt_float_sort(ft: spock_ir::float::FloatType) -> &'static str {
    match ft {
        spock_ir::float::FloatType::F8 => unreachable!("f8 is rejected before SMT sort emission"),
        spock_ir::float::FloatType::F16 => "Float16",
        spock_ir::float::FloatType::F32 => "Float32",
        spock_ir::float::FloatType::F64 => "Float64",
    }
}

fn smt_real_int(n: i64) -> String {
    if n < 0 { format!("(- {}.0)", n.unsigned_abs()) } else { format!("{n}.0") }
}

fn smt_rational(r: spock_ir::Rational) -> String {
    if r.den() == 1 {
        smt_real_int(r.num())
    } else {
        format!("(/ {} {})", smt_real_int(r.num()), smt_real_int(r.den()))
    }
}

/// Encodes a canonical IEEE 754 `f16`/`f32`/`f64` as an exact SMT-LIB2 `(fp #bS #bE #bM)` literal.
fn smt_float(v: spock_ir::float::FloatVal) -> String {
    use spock_ir::float::FloatType as FT;
    let (eb, mb) = match v.ty {
        FT::F8 => unreachable!("f8 is rejected before SMT literal emission"),
        FT::F16 => (5u32, 10u32),
        FT::F32 => (8u32, 23u32),
        FT::F64 => (11u32, 52u32),
    };
    let sign = (v.bits >> (eb + mb)) & 1;
    let exp = (v.bits >> mb) & ((1u64 << eb) - 1);
    let mant = v.bits & ((1u64 << mb) - 1);
    format!(
        "(fp #b{sign} #b{:0ewidth$b} #b{:0mwidth$b})",
        exp,
        mant,
        ewidth = eb as usize,
        mwidth = mb as usize
    )
}

pub fn smt_and(parts: &[String]) -> String {
    let real: Vec<&String> = parts.iter().filter(|p| p.as_str() != "true").collect();
    match real.len() {
        0 => "true".to_owned(),
        1 => real[0].clone(),
        _ => {
            let mut out = String::from("(and");
            for p in real {
                out.push(' ');
                out.push_str(p);
            }
            out.push(')');
            out
        }
    }
}

pub fn smt_or(parts: &[String]) -> String {
    let real: Vec<&String> = parts.iter().filter(|p| p.as_str() != "false").collect();
    match real.len() {
        0 => "false".to_owned(),
        1 => real[0].clone(),
        _ => {
            let mut out = String::from("(or");
            for p in real {
                out.push(' ');
                out.push_str(p);
            }
            out.push(')');
            out
        }
    }
}

/// True when every runtime value satisfying `typeok(src)` is guaranteed to satisfy `typeok(dst)`.
///
fn state_map_field_key_ty_in(p: &Program, fi: u32) -> Option<Ty> {
    let TypeDefKind::Struct(fields) = &p.types[p.state.index()].kind else {
        return None;
    };
    let field = fields.get(fi as usize)?;
    match p.tys[field.ty.index()] {
        Type::Map(kty, _) => Some(kty),
        _ => None,
    }
}

fn ty_int_bounds(p: &Program, const_ints: &FxHashMap<ConstId, i64>, ty: Ty) -> Option<(i64, i64)> {
    match &p.tys[ty.index()] {
        Type::Range { lo, hi } => Some((*const_ints.get(lo)?, *const_ints.get(hi)?)),
        _ => None,
    }
}

fn const_int_of(const_ints: &FxHashMap<ConstId, i64>, e: &Expr) -> Option<i64> {
    match &e.kind {
        ExprKind::Int(n) => Some(*n),
        ExprKind::Const(cid) => const_ints.get(cid).copied(),
        ExprKind::Unary(UnOp::Neg, x) => const_int_of(const_ints, x)?.checked_neg(),
        _ => None,
    }
}

fn expr_int_bounds_in(
    p: &Program,
    const_ints: &FxHashMap<ConstId, i64>,
    locals: &[spock_ir::Local],
    tok: &FxHashSet<LocalId>,
    bounds: &FxHashMap<LocalId, (i64, i64)>,
    e: &Expr,
) -> Option<(i64, i64)> {
    match &e.kind {
        ExprKind::Int(n) => Some((*n, *n)),
        ExprKind::Const(cid) => const_ints
            .get(cid)
            .map(|&n| (n, n))
            .or_else(|| ty_int_bounds(p, const_ints, p.consts[cid.index()].ty)),
        ExprKind::Local(id) => bounds.get(id).copied().or_else(|| {
            tok.contains(id).then(|| ty_int_bounds(p, const_ints, locals[id.index()].ty)).flatten()
        }),
        _ => expr_is_typeok_in(p, const_ints, locals, e, tok)
            .then(|| ty_int_bounds(p, const_ints, e.ty))
            .flatten(),
    }
}

fn set_elem_int_bounds_in(
    p: &Program,
    const_ints: &FxHashMap<ConstId, i64>,
    locals: &[spock_ir::Local],
    tok: &FxHashSet<LocalId>,
    bounds: &FxHashMap<LocalId, (i64, i64)>,
    s: &Expr,
) -> Option<(i64, i64)> {
    match &s.kind {
        ExprKind::Builtin(b @ (Builtin::RangeSet | Builtin::RangeSetExcl), args)
            if args.len() == 2 =>
        {
            let a = const_int_of(const_ints, &args[0])?;
            let b_val = const_int_of(const_ints, &args[1])?;
            let hi_val = if *b == Builtin::RangeSet { b_val } else { b_val.checked_sub(1)? };
            (a <= hi_val).then_some((a, hi_val))
        }
        ExprKind::Binary(BinOp::Diff, a, _) => {
            set_elem_int_bounds_in(p, const_ints, locals, tok, bounds, a)
        }
        ExprKind::Binary(BinOp::Intersect, a, b) => {
            match (
                set_elem_int_bounds_in(p, const_ints, locals, tok, bounds, a),
                set_elem_int_bounds_in(p, const_ints, locals, tok, bounds, b),
            ) {
                (Some((a1, b1)), Some((a2, b2))) => Some((a1.max(a2), b1.min(b2))),
                (Some(x), None) | (None, Some(x)) => Some(x),
                (None, None) => None,
            }
        }
        ExprKind::Binary(BinOp::Union, a, b) => {
            let (a1, b1) = set_elem_int_bounds_in(p, const_ints, locals, tok, bounds, a)?;
            let (a2, b2) = set_elem_int_bounds_in(p, const_ints, locals, tok, bounds, b)?;
            Some((a1.min(a2), b1.max(b2)))
        }
        ExprKind::Set(elems) if !elems.is_empty() => {
            let mut iter =
                elems.iter().map(|el| expr_int_bounds_in(p, const_ints, locals, tok, bounds, el));
            let (mut lo, mut hi) = iter.next()??;
            for b in iter {
                let (a, z) = b?;
                lo = lo.min(a);
                hi = hi.max(z);
            }
            Some((lo, hi))
        }
        ExprKind::SetOf { binders, value, .. } => {
            if let [(lid, dom)] = binders.as_slice()
                && matches!(&value.kind, ExprKind::Local(v) if v == lid)
            {
                domain_int_bounds_in(p, const_ints, locals, tok, bounds, dom)
            } else {
                None
            }
        }
        _ => {
            if expr_is_typeok_in(p, const_ints, locals, s, tok)
                && let Type::Set(et) = p.tys[s.ty.index()]
            {
                ty_int_bounds(p, const_ints, et)
            } else {
                None
            }
        }
    }
}

fn domain_int_bounds_in(
    p: &Program,
    const_ints: &FxHashMap<ConstId, i64>,
    locals: &[spock_ir::Local],
    tok: &FxHashSet<LocalId>,
    bounds: &FxHashMap<LocalId, (i64, i64)>,
    dom: &Domain,
) -> Option<(i64, i64)> {
    match dom {
        Domain::Type(ty) => ty_int_bounds(p, const_ints, *ty),
        Domain::Set(s) => set_elem_int_bounds_in(p, const_ints, locals, tok, bounds, s),
    }
}

fn expr_within_ty_in(
    enc: &Encoder<'_>,
    locals: &[spock_ir::Local],
    tok: &FxHashSet<LocalId>,
    bounds: &FxHashMap<LocalId, (i64, i64)>,
    e: &Expr,
    dst: Ty,
) -> bool {
    let p = enc.p;
    let const_ints = &enc.const_ints;
    if !enc.ty_needs_typeok(dst) && ty_within(p, const_ints, e.ty, dst) {
        return true;
    }
    if let Type::Range { lo, hi } = &p.tys[dst.index()]
        && let (Some(&a), Some(&b)) = (const_ints.get(lo), const_ints.get(hi))
        && let Some((elo, ehi)) = expr_int_bounds_in(p, const_ints, locals, tok, bounds, e)
        && a <= elo
        && ehi <= b
    {
        return true;
    }
    match &e.kind {
        ExprKind::Int(n) => match &p.tys[dst.index()] {
            Type::Int => true,
            Type::Nat => *n >= 0,
            Type::Range { lo, hi } => matches!(
                (const_ints.get(lo), const_ints.get(hi)),
                (Some(&a), Some(&b)) if a <= *n && *n <= b
            ),
            _ => false,
        },
        ExprKind::Const(cid) => {
            if let Type::Range { lo, hi } = &p.tys[dst.index()]
                && let (Some(&n), Some(&a), Some(&b)) =
                    (const_ints.get(cid), const_ints.get(lo), const_ints.get(hi))
            {
                return a <= n && n <= b;
            }
            ty_within(p, const_ints, p.consts[cid.index()].ty, dst)
        }
        _ => {
            expr_is_typeok_in(p, const_ints, locals, e, tok) && ty_within(p, const_ints, e.ty, dst)
        }
    }
}

fn val_origin_in(
    enc: &Encoder<'_>,
    locals: &[spock_ir::Local],
    tok: &FxHashSet<LocalId>,
    bounds: &FxHashMap<LocalId, (i64, i64)>,
    e: &Expr,
    origins: &FxHashMap<LocalId, ValOrigin>,
    depth: usize,
) -> Option<ValOrigin> {
    if depth >= 8 {
        return None;
    }
    let p = enc.p;
    match &e.kind {
        ExprKind::Local(lid) => origins.get(lid).cloned(),
        ExprKind::Field(base, fi) => {
            match val_origin_in(enc, locals, tok, bounds, base, origins, depth + 1)? {
                ValOrigin::StateParam => Some(ValOrigin::StateField(*fi)),
                ValOrigin::StructFields(fields) => fields.get(*fi as usize).cloned().flatten(),
                _ => None,
            }
        }
        ExprKind::Index(base, key) => {
            match val_origin_in(enc, locals, tok, bounds, base, origins, depth + 1)? {
                ValOrigin::StateField(fi)
                    if state_map_field_key_ty_in(p, fi).is_some_and(|kty| {
                        expr_within_ty_in(enc, locals, tok, bounds, key, kty)
                    }) =>
                {
                    Some(ValOrigin::StateField2D(fi))
                }
                _ => None,
            }
        }
        ExprKind::Struct(_, fields) => Some(ValOrigin::StructFields(
            fields
                .iter()
                .map(|f| val_origin_in(enc, locals, tok, bounds, f, origins, depth + 1))
                .collect(),
        )),
        ExprKind::MapOf { domain, .. } => match domain.as_ref() {
            Domain::Type(dty) => Some(ValOrigin::TotalMapOnType(*dty)),
            Domain::Set(_) => None,
        },
        ExprKind::Let { local, value, body } => {
            let mut inner_origins = origins.clone();
            match val_origin_in(enc, locals, tok, bounds, value, origins, depth + 1) {
                Some(o) => {
                    inner_origins.insert(*local, o);
                }
                None => {
                    inner_origins.remove(local);
                }
            }
            let mut inner_tok = tok.clone();
            if expr_within_ty_in(enc, locals, tok, bounds, value, locals[local.index()].ty) {
                inner_tok.insert(*local);
            } else {
                inner_tok.remove(local);
            }
            let mut inner_bounds = bounds.clone();
            match expr_int_bounds_in(p, &enc.const_ints, locals, tok, bounds, value) {
                Some(b) => {
                    inner_bounds.insert(*local, b);
                }
                None => {
                    inner_bounds.remove(local);
                }
            }
            val_origin_in(enc, locals, &inner_tok, &inner_bounds, body, &inner_origins, depth + 1)
        }
        ExprKind::Call(fid, args) => {
            let f = &p.fns[fid.index()];
            if f.recursive {
                return None;
            }
            let mut inner_origins = FxHashMap::default();
            let mut inner_tok = FxHashSet::default();
            let mut inner_bounds = FxHashMap::default();
            for (i, a) in args.iter().enumerate() {
                if let Some(o) = val_origin_in(enc, locals, tok, bounds, a, origins, depth + 1) {
                    inner_origins.insert(LocalId(i as u32), o);
                }
                if expr_within_ty_in(enc, locals, tok, bounds, a, f.locals[i].ty) {
                    inner_tok.insert(LocalId(i as u32));
                }
                if let Some(b) = expr_int_bounds_in(p, &enc.const_ints, locals, tok, bounds, a) {
                    inner_bounds.insert(LocalId(i as u32), b);
                }
            }
            val_origin_in(
                enc,
                &f.locals,
                &inner_tok,
                &inner_bounds,
                &f.body,
                &inner_origins,
                depth + 1,
            )
        }
        _ => None,
    }
}

/// Outside state fields, Spock accepts widening/narrowing range coercions (e.g. `Int -> 0..=2`,
/// `Set<Int> -> Set<0..=2>`) without runtime range checks (RFD0001). Propagating `TypeOK` across
/// any assignment, field/ctor initialization, comprehension, or call boundary MUST check
/// `ty_within(p, const_ints, src, dst)` first so out-of-range values are never laundered into a
/// narrower type.
fn ty_within(p: &Program, const_ints: &FxHashMap<ConstId, i64>, src: Ty, dst: Ty) -> bool {
    if src == dst {
        return true;
    }
    match (&p.tys[src.index()], &p.tys[dst.index()]) {
        (Type::Bool, Type::Bool) | (Type::Int, Type::Int) => true,
        (Type::Range { .. } | Type::Nat, Type::Int) => true,
        // Every `Nat`-typed term is `>= 0` (RFD0018): `ToNat` checks the only way in.
        (Type::Nat, Type::Nat) => true,
        (Type::Range { lo, .. }, Type::Nat) => const_ints.get(lo).is_some_and(|&lo| lo >= 0),
        (Type::Int, Type::Nat) | (Type::Nat, Type::Range { .. }) => false,
        (Type::Range { lo: a, hi: b }, Type::Range { lo: c, hi: d }) => {
            if a == c && b == d {
                return true;
            }
            match (const_ints.get(a), const_ints.get(b), const_ints.get(c), const_ints.get(d)) {
                (Some(&va), Some(&vb), Some(&vc), Some(&vd)) => vc <= va && vb <= vd,
                _ => false,
            }
        }
        (Type::Int, Type::Range { .. }) => false,
        (Type::Def(a), Type::Def(b)) => a == b,
        (Type::Tuple(xs), Type::Tuple(ys)) => {
            xs.len() == ys.len() && xs.iter().zip(ys).all(|(&x, &y)| ty_within(p, const_ints, x, y))
        }
        (Type::Set(a), Type::Set(b)) | (Type::Seq(a), Type::Seq(b)) => {
            ty_within(p, const_ints, *a, *b)
        }
        (Type::Map(k1, v1), Type::Map(k2, v2)) => {
            ty_within(p, const_ints, *k1, *k2) && ty_within(p, const_ints, *v1, *v2)
        }
        _ => false,
    }
}

fn domain_binds_typeok_in(
    p: &Program,
    const_ints: &FxHashMap<ConstId, i64>,
    locals: &[spock_ir::Local],
    lid: LocalId,
    dom: &Domain,
    tok: &FxHashSet<LocalId>,
) -> bool {
    let lty = locals[lid.index()].ty;
    match dom {
        Domain::Type(dty) => ty_within(p, const_ints, *dty, lty),
        Domain::Set(s) => {
            expr_is_typeok_in(p, const_ints, locals, s, tok)
                && matches!(p.tys[s.ty.index()], Type::Set(et) if ty_within(p, const_ints, et, lty))
        }
    }
}

fn expr_is_typeok_in(
    p: &Program,
    const_ints: &FxHashMap<ConstId, i64>,
    locals: &[spock_ir::Local],
    e: &Expr,
    tok: &FxHashSet<LocalId>,
) -> bool {
    match &e.kind {
        ExprKind::Local(id) => {
            tok.contains(id) && ty_within(p, const_ints, locals[id.index()].ty, e.ty)
        }
        ExprKind::Const(cid) => ty_within(p, const_ints, p.consts[cid.index()].ty, e.ty),
        ExprKind::Field(base, fi) => {
            expr_is_typeok_in(p, const_ints, locals, base, tok)
                && matches!(
                    &p.tys[base.ty.index()],
                    Type::Def(tid) if matches!(
                        &p.types[tid.index()].kind,
                        TypeDefKind::Struct(fields)
                            if fields.get(*fi as usize).is_some_and(|f| ty_within(p, const_ints, f.ty, e.ty))
                    )
                )
        }
        ExprKind::Component(base, ci) => {
            expr_is_typeok_in(p, const_ints, locals, base, tok)
                && matches!(
                    &p.tys[base.ty.index()],
                    Type::Tuple(elems)
                        if elems.get(*ci as usize).is_some_and(|&ct| ty_within(p, const_ints, ct, e.ty))
                )
        }
        ExprKind::Index(base, _) => {
            expr_is_typeok_in(p, const_ints, locals, base, tok)
                && match &p.tys[base.ty.index()] {
                    Type::Map(_, vt) | Type::Seq(vt) => ty_within(p, const_ints, *vt, e.ty),
                    _ => false,
                }
        }
        ExprKind::Builtin(Builtin::Subsets, args) => {
            expr_is_typeok_in(p, const_ints, locals, &args[0], tok)
                && matches!(p.tys[e.ty.index()], Type::Set(inner) if ty_within(p, const_ints, args[0].ty, inner))
        }
        ExprKind::Builtin(Builtin::UnionAll, args) => {
            expr_is_typeok_in(p, const_ints, locals, &args[0], tok)
                && matches!(p.tys[args[0].ty.index()], Type::Set(inner) if ty_within(p, const_ints, inner, e.ty))
        }
        ExprKind::Builtin(Builtin::Keys, args) => {
            expr_is_typeok_in(p, const_ints, locals, &args[0], tok)
                && matches!(
                    (&p.tys[args[0].ty.index()], &p.tys[e.ty.index()]),
                    (Type::Map(k, _), Type::Set(dk)) if ty_within(p, const_ints, *k, *dk)
                )
        }
        ExprKind::Builtin(Builtin::Maps, args) => {
            expr_is_typeok_in(p, const_ints, locals, &args[0], tok)
                && expr_is_typeok_in(p, const_ints, locals, &args[1], tok)
                && matches!(
                    (&p.tys[args[0].ty.index()], &p.tys[args[1].ty.index()], &p.tys[e.ty.index()]),
                    (Type::Set(k), Type::Set(v), Type::Set(mt))
                        if matches!(p.tys[mt.index()], Type::Map(dk, dv) if ty_within(p, const_ints, *k, dk) && ty_within(p, const_ints, *v, dv))
                )
        }
        ExprKind::Binary(BinOp::Intersect | BinOp::Diff, a, _) => {
            expr_is_typeok_in(p, const_ints, locals, a, tok) && ty_within(p, const_ints, a.ty, e.ty)
        }
        ExprKind::Binary(BinOp::Union, a, b) => {
            expr_is_typeok_in(p, const_ints, locals, a, tok)
                && ty_within(p, const_ints, a.ty, e.ty)
                && expr_is_typeok_in(p, const_ints, locals, b, tok)
                && ty_within(p, const_ints, b.ty, e.ty)
        }
        ExprKind::If { then, otherwise, .. } => {
            expr_is_typeok_in(p, const_ints, locals, then, tok)
                && ty_within(p, const_ints, then.ty, e.ty)
                && expr_is_typeok_in(p, const_ints, locals, otherwise, tok)
                && ty_within(p, const_ints, otherwise.ty, e.ty)
        }
        ExprKind::Tuple(elems) => {
            let Type::Tuple(dst_tys) = &p.tys[e.ty.index()] else { return false };
            elems.len() == dst_tys.len()
                && elems.iter().zip(dst_tys).all(|(el, &dty)| {
                    expr_is_typeok_in(p, const_ints, locals, el, tok)
                        && ty_within(p, const_ints, el.ty, dty)
                })
        }
        ExprKind::Struct(tid, fields) => {
            if p.tys[e.ty.index()] != Type::Def(*tid) {
                return false;
            }
            let TypeDefKind::Struct(defs) = &p.types[tid.index()].kind else { return false };
            fields.len() == defs.len()
                && fields.iter().zip(defs).all(|(f, def)| {
                    expr_is_typeok_in(p, const_ints, locals, f, tok)
                        && ty_within(p, const_ints, f.ty, def.ty)
                })
        }
        ExprKind::Ctor(tid, ci, args) => {
            if p.tys[e.ty.index()] != Type::Def(*tid) {
                return false;
            }
            let TypeDefKind::Variant(ctors) = &p.types[tid.index()].kind else { return false };
            let Some(ctor) = ctors.get(*ci as usize) else { return false };
            args.len() == ctor.fields.len()
                && args.iter().zip(&ctor.fields).all(|(a, def)| {
                    expr_is_typeok_in(p, const_ints, locals, a, tok)
                        && ty_within(p, const_ints, a.ty, def.ty)
                })
        }
        ExprKind::Update { base, updates } => {
            if !expr_is_typeok_in(p, const_ints, locals, base, tok)
                || !ty_within(p, const_ints, base.ty, e.ty)
            {
                return false;
            }
            updates.iter().all(|(path, val)| {
                let mut cur_ty = e.ty;
                for step in path {
                    match step {
                        PathStep::Field(fi) => {
                            let Type::Def(tid) = p.tys[cur_ty.index()] else { return false };
                            let TypeDefKind::Struct(defs) = &p.types[tid.index()].kind else {
                                return false;
                            };
                            let Some(def) = defs.get(*fi as usize) else { return false };
                            cur_ty = def.ty;
                        }
                        PathStep::Component(ci) => {
                            let Type::Tuple(elems) = &p.tys[cur_ty.index()] else { return false };
                            let Some(&ct) = elems.get(*ci as usize) else { return false };
                            cur_ty = ct;
                        }
                        PathStep::Index(idx) => {
                            if !expr_is_typeok_in(p, const_ints, locals, idx, tok) {
                                return false;
                            }
                            match p.tys[cur_ty.index()] {
                                Type::Map(kt, vt) => {
                                    if !ty_within(p, const_ints, idx.ty, kt) {
                                        return false;
                                    }
                                    cur_ty = vt;
                                }
                                Type::Seq(vt) => {
                                    cur_ty = vt;
                                }
                                _ => return false,
                            }
                        }
                    }
                }
                expr_is_typeok_in(p, const_ints, locals, val, tok)
                    && ty_within(p, const_ints, val.ty, cur_ty)
            })
        }
        ExprKind::Call(fid, args) => {
            let f = &p.fns[fid.index()];
            if f.recursive
                || !ty_within(p, const_ints, f.body.ty, f.ret)
                || !ty_within(p, const_ints, f.ret, e.ty)
            {
                return false;
            }
            let mut callee_tok = FxHashSet::default();
            for (i, a) in args.iter().enumerate() {
                if expr_is_typeok_in(p, const_ints, locals, a, tok)
                    && ty_within(p, const_ints, a.ty, f.locals[i].ty)
                {
                    callee_tok.insert(LocalId(i as u32));
                }
            }
            expr_is_typeok_in(p, const_ints, &f.locals, &f.body, &callee_tok)
        }
        ExprKind::Set(elems) => elems.is_empty(),
        ExprKind::Map(pairs) => pairs.is_empty(),
        ExprKind::Seq(elems) => elems.is_empty(),
        ExprKind::SetOf { binders, value, .. } => {
            let Type::Set(dst_et) = p.tys[e.ty.index()] else { return false };
            let mut inner = tok.clone();
            for (lid, dom) in binders {
                if !domain_binds_typeok_in(p, const_ints, locals, *lid, dom, &inner) {
                    return false;
                }
                inner.insert(*lid);
            }
            expr_is_typeok_in(p, const_ints, locals, value, &inner)
                && ty_within(p, const_ints, value.ty, dst_et)
        }
        _ => false,
    }
}

fn expr_uses_unbound_const(p: &Program, e: &Expr) -> bool {
    fn go(p: &Program, e: &Expr, seen: &mut FxHashSet<ConstId>) -> bool {
        match &e.kind {
            ExprKind::Const(cid) => {
                if !seen.insert(*cid) {
                    return false;
                }
                match &p.consts[cid.index()].value {
                    None => true,
                    Some(v) => go(p, v, seen),
                }
            }
            ExprKind::Bool(_)
            | ExprKind::Int(_)
            | ExprKind::BitVec(_)
            | ExprKind::Float(_)
            | ExprKind::Rational(_)
            | ExprKind::Char(_)
            | ExprKind::Str(_)
            | ExprKind::Atom(..)
            | ExprKind::Local(_) => false,
            ExprKind::Field(x, _) | ExprKind::Component(x, _) | ExprKind::Unary(_, x) => {
                go(p, x, seen)
            }
            ExprKind::Index(a, b) | ExprKind::Binary(_, a, b) => go(p, a, seen) || go(p, b, seen),
            ExprKind::Builtin(_, xs)
            | ExprKind::Call(_, xs)
            | ExprKind::Struct(_, xs)
            | ExprKind::Ctor(_, _, xs)
            | ExprKind::Tuple(xs)
            | ExprKind::Set(xs)
            | ExprKind::Seq(xs)
            | ExprKind::Enabled(_, xs) => xs.iter().any(|x| go(p, x, seen)),
            ExprKind::Map(ps) => ps.iter().any(|(k, v)| go(p, k, seen) || go(p, v, seen)),
            ExprKind::If { cond, then, otherwise } => {
                go(p, cond, seen) || go(p, then, seen) || go(p, otherwise, seen)
            }
            ExprKind::Match { scrutinee, arms } => {
                go(p, scrutinee, seen) || arms.iter().any(|(_, b)| go(p, b, seen))
            }
            ExprKind::Let { value, body, .. } => go(p, value, seen) || go(p, body, seen),
            ExprKind::Update { base, updates } => {
                go(p, base, seen)
                    || updates.iter().any(|(path, v)| {
                        go(p, v, seen)
                            || path
                                .iter()
                                .any(|s| matches!(s, PathStep::Index(i) if go(p, i, seen)))
                    })
            }
            ExprKind::Quant { binders, body, .. } => {
                binders.iter().any(|(_, d)| matches!(d, Domain::Set(s) if go(p, s, seen)))
                    || go(p, body, seen)
            }
            ExprKind::Choose { domain, body, .. } => {
                matches!(domain.as_ref(), Domain::Set(s) if go(p, s, seen)) || go(p, body, seen)
            }
            ExprKind::SetOf { binders, filter, value } => {
                binders.iter().any(|(_, d)| matches!(d, Domain::Set(s) if go(p, s, seen)))
                    || filter.as_deref().is_some_and(|f| go(p, f, seen))
                    || go(p, value, seen)
            }
            ExprKind::MapOf { domain, value, .. } => {
                matches!(domain.as_ref(), Domain::Set(s) if go(p, s, seen)) || go(p, value, seen)
            }
        }
    }
    go(p, e, &mut FxHashSet::default())
}

fn expr_may_eval_error(p: &Program, e: &Expr, mode: EvalCheckMode) -> bool {
    let check_map_idx = mode != EvalCheckMode::None;
    let check_int_ov = mode == EvalCheckMode::ConstConcrete;
    fn go(
        p: &Program,
        e: &Expr,
        check_map_idx: bool,
        check_int_ov: bool,
        seen: &mut FxHashSet<FnId>,
    ) -> bool {
        match &e.kind {
            ExprKind::Index(base, idx) => {
                let is_seq = matches!(p.tys[base.ty.index()], Type::Seq(_));
                is_seq
                    || check_map_idx
                    || go(p, base, check_map_idx, check_int_ov, seen)
                    || go(p, idx, check_map_idx, check_int_ov, seen)
            }
            ExprKind::Choose { .. }
            | ExprKind::Enabled(..)
            | ExprKind::Binary(BinOp::Div | BinOp::Rem, ..)
            | ExprKind::Builtin(
                Builtin::Head
                | Builtin::Tail
                | Builtin::Slice
                | Builtin::Min
                | Builtin::Max
                | Builtin::ToNat
                | Builtin::Text(
                    spock_ir::TextOp::StrIndex
                    | spock_ir::TextOp::StrSlice
                    | spock_ir::TextOp::CharToString,
                )
                | Builtin::Float(spock_ir::float::FloatOp::ToInt)
                | Builtin::Rational(spock_ir::RationalOp::New | spock_ir::RationalOp::Div),
                _,
            ) => true,
            ExprKind::Binary(BinOp::Add | BinOp::Sub | BinOp::Mul, ..)
            | ExprKind::Unary(UnOp::Neg, _)
                if check_int_ov =>
            {
                true
            }
            ExprKind::Map(ps) if ps.len() >= 2 => true,
            ExprKind::Bool(_)
            | ExprKind::Int(_)
            | ExprKind::BitVec(_)
            | ExprKind::Float(_)
            | ExprKind::Rational(_)
            | ExprKind::Char(_)
            | ExprKind::Str(_)
            | ExprKind::Atom(..)
            | ExprKind::Const(_)
            | ExprKind::Local(_) => false,
            ExprKind::Field(x, _) | ExprKind::Component(x, _) | ExprKind::Unary(_, x) => {
                go(p, x, check_map_idx, check_int_ov, seen)
            }
            ExprKind::Binary(_, a, b) => {
                go(p, a, check_map_idx, check_int_ov, seen)
                    || go(p, b, check_map_idx, check_int_ov, seen)
            }
            ExprKind::Call(fid, xs) => {
                xs.iter().any(|x| go(p, x, check_map_idx, check_int_ov, seen))
                    || (seen.insert(*fid)
                        && go(p, &p.fns[fid.index()].body, check_map_idx, check_int_ov, seen))
            }
            ExprKind::Builtin(_, xs)
            | ExprKind::Struct(_, xs)
            | ExprKind::Ctor(_, _, xs)
            | ExprKind::Tuple(xs)
            | ExprKind::Set(xs)
            | ExprKind::Seq(xs) => xs.iter().any(|x| go(p, x, check_map_idx, check_int_ov, seen)),
            ExprKind::Map(ps) => ps.iter().any(|(k, v)| {
                go(p, k, check_map_idx, check_int_ov, seen)
                    || go(p, v, check_map_idx, check_int_ov, seen)
            }),
            ExprKind::If { cond, then, otherwise } => {
                go(p, cond, check_map_idx, check_int_ov, seen)
                    || go(p, then, check_map_idx, check_int_ov, seen)
                    || go(p, otherwise, check_map_idx, check_int_ov, seen)
            }
            ExprKind::Match { scrutinee, arms } => {
                go(p, scrutinee, check_map_idx, check_int_ov, seen)
                    || arms.iter().any(|(_, b)| go(p, b, check_map_idx, check_int_ov, seen))
            }
            ExprKind::Let { value, body, .. } => {
                go(p, value, check_map_idx, check_int_ov, seen)
                    || go(p, body, check_map_idx, check_int_ov, seen)
            }
            ExprKind::Update { base, updates } => {
                go(p, base, check_map_idx, check_int_ov, seen)
                    || updates.iter().any(|(path, v)| {
                        if go(p, v, check_map_idx, check_int_ov, seen) {
                            return true;
                        }
                        let mut cur_ty = base.ty;
                        for (pos, step) in path.iter().enumerate() {
                            match step {
                                PathStep::Field(fi) => {
                                    if let Type::Def(tid) = p.tys[cur_ty.index()]
                                        && let TypeDefKind::Struct(fields) =
                                            &p.types[tid.index()].kind
                                    {
                                        cur_ty = fields[*fi as usize].ty;
                                    }
                                }
                                PathStep::Component(ci) => {
                                    if let Type::Tuple(ts) = &p.tys[cur_ty.index()] {
                                        cur_ty = ts[*ci as usize];
                                    }
                                }
                                PathStep::Index(i) => {
                                    if go(p, i, check_map_idx, check_int_ov, seen) {
                                        return true;
                                    }
                                    match &p.tys[cur_ty.index()] {
                                        Type::Seq(_) => return true,
                                        Type::Map(_, vt) => {
                                            if pos + 1 < path.len() {
                                                return true;
                                            }
                                            cur_ty = *vt;
                                        }
                                        _ => {}
                                    }
                                }
                            }
                        }
                        false
                    })
            }
            ExprKind::Quant { binders, body, .. } => binders.iter().any(
                |(_, d)| matches!(d, Domain::Set(s) if go(p, s, check_map_idx, check_int_ov, seen)),
            ) || go(
                p,
                body,
                check_map_idx,
                check_int_ov,
                seen,
            ),
            ExprKind::SetOf { binders, filter, value } => binders.iter().any(
                |(_, d)| matches!(d, Domain::Set(s) if go(p, s, check_map_idx, check_int_ov, seen)),
            ) || filter
                .as_deref()
                .is_some_and(|f| go(p, f, check_map_idx, check_int_ov, seen))
                || go(p, value, check_map_idx, check_int_ov, seen),
            ExprKind::MapOf { domain, value, .. } => {
                matches!(domain.as_ref(), Domain::Set(s) if go(p, s, check_map_idx, check_int_ov, seen))
                    || go(p, value, check_map_idx, check_int_ov, seen)
            }
        }
    }
    go(p, e, check_map_idx, check_int_ov, &mut FxHashSet::default())
}

fn collect_conjuncts<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) {
    if let ExprKind::Binary(BinOp::And, a, b) = &e.kind {
        collect_conjuncts(a, out);
        collect_conjuncts(b, out);
    } else {
        out.push(e);
    }
}

fn expr_needs_skolem(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Choose { .. }
        | ExprKind::Builtin(Builtin::Min | Builtin::Max | Builtin::Len, _)
        | ExprKind::Enabled(..) => true,
        ExprKind::Bool(_)
        | ExprKind::Int(_)
        | ExprKind::Atom(..)
        | ExprKind::Const(_)
        | ExprKind::Local(_)
        | ExprKind::BitVec(_)
        | ExprKind::Float(_)
        | ExprKind::Rational(_)
        | ExprKind::Char(_)
        | ExprKind::Str(_) => false,
        ExprKind::Field(x, _) | ExprKind::Component(x, _) | ExprKind::Unary(_, x) => {
            expr_needs_skolem(x)
        }
        ExprKind::Index(a, b) | ExprKind::Binary(_, a, b) => {
            expr_needs_skolem(a) || expr_needs_skolem(b)
        }
        ExprKind::Builtin(_, xs)
        | ExprKind::Call(_, xs)
        | ExprKind::Struct(_, xs)
        | ExprKind::Ctor(_, _, xs)
        | ExprKind::Tuple(xs)
        | ExprKind::Set(xs)
        | ExprKind::Seq(xs) => xs.iter().any(expr_needs_skolem),
        ExprKind::Map(ps) => ps.iter().any(|(k, v)| expr_needs_skolem(k) || expr_needs_skolem(v)),
        ExprKind::If { cond, then, otherwise } => {
            expr_needs_skolem(cond) || expr_needs_skolem(then) || expr_needs_skolem(otherwise)
        }
        ExprKind::Match { scrutinee, arms } => {
            expr_needs_skolem(scrutinee) || arms.iter().any(|(_, b)| expr_needs_skolem(b))
        }
        ExprKind::Let { value, body, .. } => expr_needs_skolem(value) || expr_needs_skolem(body),
        ExprKind::Update { base, updates } => {
            expr_needs_skolem(base)
                || updates.iter().any(|(p, v)| {
                    expr_needs_skolem(v)
                        || p.iter().any(|s| match s {
                            PathStep::Index(i) => expr_needs_skolem(i),
                            _ => false,
                        })
                })
        }
        ExprKind::Quant { binders, body, .. } => {
            expr_needs_skolem(body)
                || binders.iter().any(|(_, d)| matches!(d, Domain::Set(s) if expr_needs_skolem(s)))
        }
        ExprKind::SetOf { binders, filter, value } => {
            expr_needs_skolem(value)
                || filter.as_deref().is_some_and(expr_needs_skolem)
                || binders.iter().any(|(_, d)| matches!(d, Domain::Set(s) if expr_needs_skolem(s)))
        }
        ExprKind::MapOf { domain, value, .. } => {
            expr_needs_skolem(value)
                || matches!(domain.as_ref(), Domain::Set(s) if expr_needs_skolem(s))
        }
    }
}

fn collect_callees(e: &Expr, out: &mut Vec<FnId>) {
    match &e.kind {
        ExprKind::Call(fid, xs) => {
            out.push(*fid);
            for x in xs {
                collect_callees(x, out);
            }
        }
        ExprKind::Bool(_)
        | ExprKind::Int(_)
        | ExprKind::Atom(..)
        | ExprKind::Const(_)
        | ExprKind::Local(_)
        | ExprKind::BitVec(_)
        | ExprKind::Float(_)
        | ExprKind::Rational(_)
        | ExprKind::Char(_)
        | ExprKind::Str(_) => {}
        ExprKind::Field(x, _) | ExprKind::Component(x, _) | ExprKind::Unary(_, x) => {
            collect_callees(x, out);
        }
        ExprKind::Index(a, b) | ExprKind::Binary(_, a, b) => {
            collect_callees(a, out);
            collect_callees(b, out);
        }
        ExprKind::Builtin(_, xs)
        | ExprKind::Struct(_, xs)
        | ExprKind::Ctor(_, _, xs)
        | ExprKind::Tuple(xs)
        | ExprKind::Set(xs)
        | ExprKind::Seq(xs)
        | ExprKind::Enabled(_, xs) => {
            for x in xs {
                collect_callees(x, out);
            }
        }
        ExprKind::Map(ps) => {
            for (k, v) in ps {
                collect_callees(k, out);
                collect_callees(v, out);
            }
        }
        ExprKind::If { cond, then, otherwise } => {
            collect_callees(cond, out);
            collect_callees(then, out);
            collect_callees(otherwise, out);
        }
        ExprKind::Match { scrutinee, arms } => {
            collect_callees(scrutinee, out);
            for (_, b) in arms {
                collect_callees(b, out);
            }
        }
        ExprKind::Let { value, body, .. } => {
            collect_callees(value, out);
            collect_callees(body, out);
        }
        ExprKind::Update { base, updates } => {
            collect_callees(base, out);
            for (p, v) in updates {
                for step in p {
                    if let PathStep::Index(i) = step {
                        collect_callees(i, out);
                    }
                }
                collect_callees(v, out);
            }
        }
        ExprKind::Quant { binders, body, .. } => {
            for (_, d) in binders {
                if let Domain::Set(s) = d {
                    collect_callees(s, out);
                }
            }
            collect_callees(body, out);
        }
        ExprKind::Choose { domain, body, .. } => {
            if let Domain::Set(s) = domain.as_ref() {
                collect_callees(s, out);
            }
            collect_callees(body, out);
        }
        ExprKind::SetOf { binders, filter, value } => {
            for (_, d) in binders {
                if let Domain::Set(s) = d {
                    collect_callees(s, out);
                }
            }
            if let Some(f) = filter {
                collect_callees(f, out);
            }
            collect_callees(value, out);
        }
        ExprKind::MapOf { domain, value, .. } => {
            if let Domain::Set(s) = domain.as_ref() {
                collect_callees(s, out);
            }
            collect_callees(value, out);
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum SortArity {
    Finite(usize),
    Unbounded,
}

impl SortArity {
    fn add(self, other: Self) -> Self {
        match (self, other) {
            (Self::Finite(a), Self::Finite(b)) => Self::Finite(a.saturating_add(b)),
            _ => Self::Unbounded,
        }
    }

    fn max(self, other: Self) -> Self {
        match (self, other) {
            (Self::Finite(a), Self::Finite(b)) => Self::Finite(a.max(b)),
            _ => Self::Unbounded,
        }
    }
}

fn parse_all_sexps(smt: &str) -> Option<Vec<crate::sexp::Sexp>> {
    let mut out = Vec::new();
    let mut rest = smt;
    loop {
        let trimmed = rest.trim_start();
        if trimmed.is_empty() {
            return Some(out);
        }
        let (sexp, next) = crate::sexp::parse_one(trimmed).ok()?;
        out.push(sexp);
        rest = next;
    }
}

fn ty_abstract_arity(
    p: &Program,
    ty: Ty,
    target_id: usize,
    visiting: &mut FxHashSet<usize>,
) -> SortArity {
    match &p.tys[ty.index()] {
        Type::Bool
        | Type::Int
        | Type::Nat
        | Type::BitVec(_)
        | Type::Float(_)
        | Type::Rational
        | Type::Range { .. }
        | Type::Char
        | Type::String => SortArity::Finite(0),
        Type::Def(tid) => type_def_abstract_arity(p, tid.index(), target_id, visiting),
        Type::Tuple(elems) => {
            let mut acc = SortArity::Finite(0);
            for &et in elems {
                acc = acc.add(ty_abstract_arity(p, et, target_id, visiting));
            }
            acc
        }
        Type::Seq(elem) => match ty_abstract_arity(p, *elem, target_id, visiting) {
            SortArity::Finite(0) => SortArity::Finite(0),
            _ => SortArity::Unbounded,
        },
        Type::Set(_) => SortArity::Finite(0),
        Type::Map(_, v) => match ty_abstract_arity(p, *v, target_id, visiting) {
            SortArity::Finite(0) => SortArity::Finite(0),
            _ => SortArity::Unbounded,
        },
    }
}

fn type_def_abstract_arity(
    p: &Program,
    def_idx: usize,
    target_id: usize,
    visiting: &mut FxHashSet<usize>,
) -> SortArity {
    if def_idx == target_id {
        return SortArity::Finite(1);
    }
    if !visiting.insert(def_idx) {
        return SortArity::Unbounded;
    }
    let res = match &p.types[def_idx].kind {
        TypeDefKind::Atoms(_) | TypeDefKind::Abstract => SortArity::Finite(0),
        TypeDefKind::Struct(fields) => {
            let mut acc = SortArity::Finite(0);
            for f in fields {
                acc = acc.add(ty_abstract_arity(p, f.ty, target_id, visiting));
            }
            acc
        }
        TypeDefKind::Variant(ctors) => {
            let mut best = SortArity::Finite(0);
            for c in ctors {
                let mut sum = SortArity::Finite(0);
                for f in &c.fields {
                    sum = sum.add(ty_abstract_arity(p, f.ty, target_id, visiting));
                }
                best = best.max(sum);
            }
            best
        }
    };
    visiting.remove(&def_idx);
    res
}

fn sexp_sort_arity(
    p: &Program,
    sort: &crate::sexp::Sexp,
    target_id: usize,
    max_arr_key: &mut SortArity,
) -> SortArity {
    match sort {
        crate::sexp::Sexp::Atom(name) => {
            if let Some(rest) = name.strip_prefix("T_")
                && let Ok(def_idx) = rest.parse::<usize>()
                && def_idx < p.types.len()
            {
                return type_def_abstract_arity(p, def_idx, target_id, &mut FxHashSet::default());
            }
            if let Some(rest) = name.strip_prefix("Tup_")
                && let Ok(ty_idx) = rest.parse::<usize>()
                && ty_idx < p.tys.len()
            {
                return ty_abstract_arity(
                    p,
                    Ty(ty_idx as u32),
                    target_id,
                    &mut FxHashSet::default(),
                );
            }
            if let Some(rest) = name.strip_prefix("Opt_")
                && let Ok(ty_idx) = rest.parse::<usize>()
                && ty_idx < p.tys.len()
            {
                return ty_abstract_arity(
                    p,
                    Ty(ty_idx as u32),
                    target_id,
                    &mut FxHashSet::default(),
                );
            }
            if let Some(rest) = name.strip_prefix("Seq_")
                && let Ok(ty_idx) = rest.parse::<usize>()
                && ty_idx < p.tys.len()
            {
                return match ty_abstract_arity(
                    p,
                    Ty(ty_idx as u32),
                    target_id,
                    &mut FxHashSet::default(),
                ) {
                    SortArity::Finite(0) => SortArity::Finite(0),
                    _ => SortArity::Unbounded,
                };
            }
            SortArity::Finite(0)
        }
        crate::sexp::Sexp::List(items) => {
            if items.len() == 3 && items[0].as_atom() == Some("Array") {
                let k_arity = sexp_sort_arity(p, &items[1], target_id, max_arr_key);
                *max_arr_key = max_arr_key.max(k_arity);
                let v_arity = sexp_sort_arity(p, &items[2], target_id, max_arr_key);
                return match v_arity {
                    SortArity::Finite(0) => SortArity::Finite(0),
                    _ => SortArity::Unbounded,
                };
            }
            SortArity::Unbounded
        }
    }
}

fn sexp_is_array_sort(sort: &crate::sexp::Sexp) -> bool {
    matches!(
        sort.as_list(),
        Some([head, _, _]) if head.as_atom() == Some("Array")
    )
}

fn compute_sort_herbrand_bound(
    p: &Program,
    target_id: usize,
    sexps: &[crate::sexp::Sexp],
) -> Option<usize> {
    let mut total = SortArity::Finite(0);
    let mut max_arr_key = SortArity::Finite(0);
    let mut array_syms: FxHashSet<String> = FxHashSet::default();

    // Register struct/tuple selectors whose return type is a Set/Map (`Array`) so array
    // disequalities like `(not (= (T_0_f0 s_0) ...))` are recognized accurately.
    for (def_idx, td) in p.types.iter().enumerate() {
        if let TypeDefKind::Struct(fields) = &td.kind {
            for (fi, f) in fields.iter().enumerate() {
                if let Type::Set(k) | Type::Map(k, _) = p.tys[f.ty.index()] {
                    array_syms.insert(format!("T_{def_idx}_f{fi}"));
                    max_arr_key = max_arr_key.max(ty_abstract_arity(
                        p,
                        k,
                        target_id,
                        &mut FxHashSet::default(),
                    ));
                }
            }
        }
    }
    for (ti, ty) in p.tys.iter().enumerate() {
        if let Type::Tuple(elems) = ty {
            for (i, &et) in elems.iter().enumerate() {
                if let Type::Set(k) | Type::Map(k, _) = p.tys[et.index()] {
                    array_syms.insert(format!("tup_{ti}_{i}"));
                    max_arr_key = max_arr_key.max(ty_abstract_arity(
                        p,
                        k,
                        target_id,
                        &mut FxHashSet::default(),
                    ));
                }
            }
        }
        if let Type::Set(k) | Type::Map(k, _) = *ty {
            array_syms.insert(format!("opt_val_{ti}"));
            max_arr_key =
                max_arr_key.max(ty_abstract_arity(p, k, target_id, &mut FxHashSet::default()));
        }
    }

    let mut define_funs: FxHashMap<&str, &crate::sexp::Sexp> = FxHashMap::default();
    let mut cache: FxHashMap<(&str, bool, bool), SortArity> = FxHashMap::default();
    let mut visiting: FxHashSet<(&str, bool, bool)> = FxHashSet::default();

    for cmd in sexps {
        let Some(items) = cmd.as_list() else { continue };
        let Some(head) = items.first().and_then(crate::sexp::Sexp::as_atom) else { continue };
        match head {
            "declare-const" if items.len() == 3 => {
                if sexp_is_array_sort(&items[2])
                    && let Some(name) = items[1].as_atom()
                {
                    array_syms.insert(name.to_owned());
                }
                total = total.add(sexp_sort_arity(p, &items[2], target_id, &mut max_arr_key));
            }
            "declare-fun" if items.len() == 4 => {
                let args_empty = items[2].as_list().is_some_and(<[_]>::is_empty);
                let ret_arity = sexp_sort_arity(p, &items[3], target_id, &mut max_arr_key);
                if sexp_is_array_sort(&items[3])
                    && let Some(name) = items[1].as_atom()
                {
                    array_syms.insert(name.to_owned());
                }
                if args_empty {
                    total = total.add(ret_arity);
                } else if ret_arity != SortArity::Finite(0) {
                    return None;
                }
            }
            "define-fun" | "define-fun-rec" if items.len() == 5 => {
                if let Some(name) = items[1].as_atom() {
                    if sexp_is_array_sort(&items[3]) {
                        array_syms.insert(name.to_owned());
                    }
                    if let Some(params) = items[2].as_list() {
                        for param in params {
                            if let Some([pname, psort]) = param.as_list()
                                && sexp_is_array_sort(psort)
                                && let Some(ps) = pname.as_atom()
                            {
                                array_syms.insert(ps.to_owned());
                            }
                        }
                    }
                    define_funs.insert(name, &items[4]);
                    cache.clear();
                }
            }
            "assert" if items.len() == 2 => {
                let mut hctx = HerbrandCtx {
                    p,
                    target_id,
                    array_syms: &array_syms,
                    let_arrays: Vec::new(),
                    define_funs: &define_funs,
                    max_arr_key: &mut max_arr_key,
                    cache: &mut cache,
                    visiting: &mut visiting,
                };
                let delta = hctx.walk(&items[1], true, false);
                total = total.add(delta);
            }
            _ => {}
        }
    }

    match total {
        SortArity::Finite(n) => Some(n.max(2)),
        SortArity::Unbounded => None,
    }
}

struct HerbrandCtx<'a, 'b, 's> {
    p: &'a Program,
    target_id: usize,
    array_syms: &'b FxHashSet<String>,
    let_arrays: Vec<String>,
    define_funs: &'b FxHashMap<&'s str, &'s crate::sexp::Sexp>,
    max_arr_key: &'b mut SortArity,
    cache: &'b mut FxHashMap<(&'s str, bool, bool), SortArity>,
    visiting: &'b mut FxHashSet<(&'s str, bool, bool)>,
}

impl<'a, 'b, 's> HerbrandCtx<'a, 'b, 's> {
    fn walk_define_fun(&mut self, name: &str, pos: bool, under_forall: bool) -> SortArity {
        let Some((&kname, &body)) = self.define_funs.get_key_value(name) else {
            return SortArity::Finite(0);
        };
        let key = (kname, pos, under_forall);
        if let Some(&cached) = self.cache.get(&key) {
            return cached;
        }
        if !self.visiting.insert(key) {
            // Recursive `define-fun-rec` has no finite Herbrand bound.
            return SortArity::Unbounded;
        }
        let res = self.walk(body, pos, under_forall);
        self.visiting.remove(&key);
        self.cache.insert(key, res);
        res
    }

    fn walk(&mut self, expr: &crate::sexp::Sexp, pos: bool, under_forall: bool) -> SortArity {
        if let Some(atom) = expr.as_atom() {
            return self.walk_define_fun(atom, pos, under_forall);
        }
        let Some(items) = expr.as_list() else {
            return SortArity::Finite(0);
        };
        let Some(head) = items.first().and_then(crate::sexp::Sexp::as_atom) else {
            let mut acc = SortArity::Finite(0);
            for child in items {
                acc = acc.add(self.walk(child, pos, under_forall));
            }
            return acc;
        };
        match head {
            "not" if items.len() == 2 => self.walk(&items[1], !pos, under_forall),
            "and" | "or" => {
                let mut acc = SortArity::Finite(0);
                for child in &items[1..] {
                    acc = acc.add(self.walk(child, pos, under_forall));
                }
                acc
            }
            "=>" if items.len() == 3 => {
                let a = self.walk(&items[1], !pos, under_forall);
                let b = self.walk(&items[2], pos, under_forall);
                a.add(b)
            }
            "ite" if items.len() == 4 => {
                let c_pos = self.walk(&items[1], true, under_forall);
                let c_neg = self.walk(&items[1], false, under_forall);
                let t = self.walk(&items[2], pos, under_forall);
                let e = self.walk(&items[3], pos, under_forall);
                c_pos.add(c_neg).add(t).add(e)
            }
            "forall" | "exists" if items.len() == 3 => {
                let is_existential = (head == "exists" && pos) || (head == "forall" && !pos);
                let mut binder_arity = SortArity::Finite(0);
                if let Some(binders) = items[1].as_list() {
                    for b in binders {
                        if let Some([_, sort]) = b.as_list() {
                            binder_arity = binder_arity.add(sexp_sort_arity(
                                self.p,
                                sort,
                                self.target_id,
                                self.max_arr_key,
                            ));
                        }
                    }
                }
                if is_existential {
                    if under_forall && binder_arity != SortArity::Finite(0) {
                        return SortArity::Unbounded;
                    }
                    let body = self.walk(&items[2], pos, under_forall);
                    binder_arity.add(body)
                } else {
                    let next_forall = under_forall || binder_arity != SortArity::Finite(0);
                    self.walk(&items[2], pos, next_forall)
                }
            }
            "lambda" if items.len() == 3 => {
                let mut binder_has_target = false;
                if let Some(binders) = items[1].as_list() {
                    for b in binders {
                        if let Some([_, sort]) = b.as_list() {
                            let a = sexp_sort_arity(self.p, sort, self.target_id, self.max_arr_key);
                            *self.max_arr_key = self.max_arr_key.max(a);
                            if a != SortArity::Finite(0) {
                                binder_has_target = true;
                            }
                        }
                    }
                }
                let nf = under_forall || binder_has_target;
                let p1 = self.walk(&items[2], true, nf);
                let p2 = self.walk(&items[2], false, nf);
                p1.add(p2)
            }
            "=" | "distinct" if items.len() >= 3 => {
                let is_diseq = (head == "=" && !pos) || (head == "distinct" && pos);
                let mut acc = SortArity::Finite(0);
                if is_diseq
                    && items[1..]
                        .iter()
                        .any(|ch| sexp_looks_like_array(ch, self.array_syms, &self.let_arrays))
                {
                    if under_forall && *self.max_arr_key != SortArity::Finite(0) {
                        return SortArity::Unbounded;
                    }
                    acc = acc.add(*self.max_arr_key);
                }
                for child in &items[1..] {
                    let c1 = self.walk(child, true, under_forall);
                    let c2 = self.walk(child, false, under_forall);
                    acc = acc.add(c1).add(c2);
                }
                acc
            }
            "let" if items.len() == 3 => {
                let mut acc = SortArity::Finite(0);
                let saved_let_len = self.let_arrays.len();
                let mut new_let_arrays = Vec::new();
                if let Some(bindings) = items[1].as_list() {
                    for b in bindings {
                        if let Some([var, val]) = b.as_list() {
                            if let Some(vname) = var.as_atom()
                                && sexp_looks_like_array(val, self.array_syms, &self.let_arrays)
                            {
                                new_let_arrays.push(vname.to_owned());
                            }
                            let c1 = self.walk(val, true, under_forall);
                            let c2 = self.walk(val, false, under_forall);
                            acc = acc.add(c1).add(c2);
                        }
                    }
                }
                self.let_arrays.extend(new_let_arrays);
                let body = self.walk(&items[2], pos, under_forall);
                self.let_arrays.truncate(saved_let_len);
                acc.add(body)
            }
            _ => {
                let mut acc = self.walk_define_fun(head, pos, under_forall);
                for child in &items[1..] {
                    acc = acc.add(self.walk(child, pos, under_forall));
                }
                acc
            }
        }
    }
}

fn sexp_looks_like_array(
    expr: &crate::sexp::Sexp,
    array_syms: &FxHashSet<String>,
    let_arrays: &[String],
) -> bool {
    match expr {
        crate::sexp::Sexp::Atom(name) => {
            array_syms.contains(name) || let_arrays.iter().any(|s| s == name)
        }
        crate::sexp::Sexp::List(items) => {
            let Some(first) = items.first() else { return false };
            match first {
                crate::sexp::Sexp::Atom(head) => match head.as_str() {
                    "store" | "lambda" => true,
                    "ite" if items.len() == 4 => {
                        sexp_looks_like_array(&items[2], array_syms, let_arrays)
                            || sexp_looks_like_array(&items[3], array_syms, let_arrays)
                    }
                    "let" if items.len() == 3 => {
                        let mut extended = let_arrays.to_vec();
                        if let Some(bindings) = items[1].as_list() {
                            for b in bindings {
                                if let Some([var, val]) = b.as_list()
                                    && let Some(vname) = var.as_atom()
                                    && sexp_looks_like_array(val, array_syms, let_arrays)
                                {
                                    extended.push(vname.to_owned());
                                }
                            }
                        }
                        sexp_looks_like_array(&items[2], array_syms, &extended)
                    }
                    other => array_syms.contains(other),
                },
                crate::sexp::Sexp::List(sub) => {
                    matches!(sub.first().and_then(crate::sexp::Sexp::as_atom), Some("as" | "_"))
                }
            }
        }
    }
}

struct EncodedDomainPred {
    smt: String,
    skolems: Vec<Skolem>,
    axioms: Vec<String>,
    choose_defined: Vec<String>,
    eval_checks: Vec<EvalCheck>,
}

struct EnumeratedDomain {
    elems: Vec<(String, String)>,
    skolems: Vec<Skolem>,
    axioms: Vec<String>,
}

impl EnumeratedDomain {
    fn empty() -> Self {
        EnumeratedDomain { elems: Vec::new(), skolems: Vec::new(), axioms: Vec::new() }
    }
}

struct EnumeratedProduct {
    elems: Vec<ExistsVarElem>,
    skolems: Vec<Skolem>,
    axioms: Vec<String>,
}

struct RigidInstance {
    fixed: FxHashMap<LocalId, String>,
    guard: String,
    skolems: Vec<Skolem>,
    axioms: Vec<String>,
}

struct TemporalVarSlot<'p> {
    pre: LocalId,
    post: Option<LocalId>,
    pre_var: String,
    post_var: Option<String>,
    dom: &'p Domain,
}

#[derive(Default)]
struct SafetyParts {
    init_preds: Vec<NamedPred>,
    inv_preds: Vec<NamedPred>,
    step_preds: Vec<NamedPred>,
}

fn contains_extended_temporal(t: &Temporal) -> bool {
    match t {
        Temporal::Guarantees(..) | Temporal::ExistsVar { .. } | Temporal::ForallVar { .. } => true,
        Temporal::Not(a)
        | Temporal::Always(a)
        | Temporal::Eventually(a)
        | Temporal::All(_, _, a)
        | Temporal::Any(_, _, a) => contains_extended_temporal(a),
        Temporal::And(xs) | Temporal::Or(xs) => xs.iter().any(contains_extended_temporal),
        Temporal::Implies(a, b) | Temporal::LeadsTo(a, b) => {
            contains_extended_temporal(a) || contains_extended_temporal(b)
        }
        Temporal::State(..)
        | Temporal::Step(..)
        | Temporal::Branch(..)
        | Temporal::Past(..)
        | Temporal::Probability(..) => false,
    }
}

fn is_pure_state_formula(t: &Temporal) -> bool {
    match t {
        Temporal::State(..) => true,
        Temporal::Not(a) | Temporal::All(_, _, a) | Temporal::Any(_, _, a) => {
            is_pure_state_formula(a)
        }
        Temporal::And(xs) | Temporal::Or(xs) => xs.iter().all(is_pure_state_formula),
        Temporal::Implies(a, b) => is_pure_state_formula(a) && is_pure_state_formula(b),
        _ => false,
    }
}

fn is_pure_step_formula(t: &Temporal) -> bool {
    match t {
        Temporal::State(..) | Temporal::Step(..) => true,
        Temporal::Not(a) | Temporal::All(_, _, a) | Temporal::Any(_, _, a) => {
            is_pure_step_formula(a)
        }
        Temporal::And(xs) | Temporal::Or(xs) => xs.iter().all(is_pure_step_formula),
        Temporal::Implies(a, b) => is_pure_step_formula(a) && is_pure_step_formula(b),
        _ => false,
    }
}

/// Match explicit lowering. A Boolean combination of state and step
/// predicates is a step predicate as soon as any operand uses both states.
/// The monitor excludes full stutters before evaluating the whole predicate.
fn is_step_level(t: &Temporal) -> bool {
    is_pure_step_formula(t) && !is_pure_state_formula(t)
}

fn encode_temporal_bool_in_ctx<'a, 'p>(
    ctx: &mut ExprCtx<'a, 'p>,
    t: &Temporal,
    allow_step: bool,
) -> Result<String, EncodeError> {
    match t {
        Temporal::State(fid, args) => {
            let mut call_args = vec!["s_cur".to_owned()];
            let mut arg_tok = vec![true];
            let mut arg_origins = vec![Some(ValOrigin::StateParam)];
            let mut arg_bounds = vec![None];
            for a in args {
                let p_idx = arg_tok.len();
                let param_ty = ctx.enc.p.fns[fid.index()].locals[p_idx].ty;
                arg_tok.push(ctx.expr_within_ty(a, param_ty));
                arg_origins.push(ctx.val_origin(a));
                arg_bounds.push(ctx.expr_int_bounds(a));
                call_args.push(ctx.expr(a)?);
            }
            ctx.call_fn(*fid, call_args, &arg_tok, &arg_origins, &arg_bounds)
        }
        Temporal::Step(fid, args) => {
            if !allow_step {
                return Err(EncodeError::new(
                    "step predicate is not allowed in a state-level formula",
                    None,
                ));
            }
            let mut call_args = vec!["s_cur".to_owned(), "s_next".to_owned()];
            let mut arg_tok = vec![true, true];
            let mut arg_origins = vec![Some(ValOrigin::StateParam), Some(ValOrigin::StateParam)];
            let mut arg_bounds = vec![None, None];
            for a in args {
                let p_idx = arg_tok.len();
                let param_ty = ctx.enc.p.fns[fid.index()].locals[p_idx].ty;
                arg_tok.push(ctx.expr_within_ty(a, param_ty));
                arg_origins.push(ctx.val_origin(a));
                arg_bounds.push(ctx.expr_int_bounds(a));
                call_args.push(ctx.expr(a)?);
            }
            ctx.call_fn(*fid, call_args, &arg_tok, &arg_origins, &arg_bounds)
        }
        Temporal::Not(a) => {
            let sa = encode_temporal_bool_in_ctx(ctx, a, allow_step)?;
            Ok(format!("(not {sa})"))
        }
        Temporal::And(xs) => {
            let mut out = Vec::with_capacity(xs.len());
            let scope_len = ctx.scope.len();
            for x in xs {
                let sx = encode_temporal_bool_in_ctx(ctx, x, allow_step)?;
                ctx.scope.push(ScopeFrame::Guard(sx.clone()));
                out.push(sx);
            }
            ctx.scope.truncate(scope_len);
            Ok(smt_and(&out))
        }
        Temporal::Or(xs) => {
            let mut out = Vec::with_capacity(xs.len());
            let scope_len = ctx.scope.len();
            for x in xs {
                let sx = encode_temporal_bool_in_ctx(ctx, x, allow_step)?;
                ctx.scope.push(ScopeFrame::Guard(format!("(not {sx})")));
                out.push(sx);
            }
            ctx.scope.truncate(scope_len);
            Ok(smt_or(&out))
        }
        Temporal::Implies(a, b) => {
            let sa = encode_temporal_bool_in_ctx(ctx, a, allow_step)?;
            let scope_len = ctx.scope.len();
            ctx.scope.push(ScopeFrame::Guard(sa.clone()));
            let sb = encode_temporal_bool_in_ctx(ctx, b, allow_step)?;
            ctx.scope.truncate(scope_len);
            Ok(format!("(=> {sa} {sb})"))
        }
        Temporal::All(lid, dom, inner) | Temporal::Any(lid, dom, inner) => {
            let is_all = matches!(t, Temporal::All(..));
            let bname = ctx.enc.fresh("qb");
            let bty = ctx.locals[lid.index()].ty;
            let bsort = ctx.enc.sort(bty);
            let dom_tok = ctx.domain_binds_typeok(*lid, dom);
            let dom_bounds = ctx.domain_int_bounds(dom);
            let scope_len = ctx.scope.len();
            ctx.scope.push(ScopeFrame::Bound(bname.clone(), bsort.clone()));
            let cond = ctx.in_domain(&bname, bty, dom)?;
            if cond != "true" {
                ctx.scope.push(ScopeFrame::Guard(cond.clone()));
            }
            let prev_env = ctx.env.insert(*lid, bname.clone());
            let had_tok = if dom_tok {
                !ctx.typeok_locals.insert(*lid)
            } else {
                ctx.typeok_locals.remove(lid)
            };
            let prev_bounds = match dom_bounds {
                Some(b) => ctx.local_bounds.insert(*lid, b),
                None => ctx.local_bounds.remove(lid),
            };
            let res = encode_temporal_bool_in_ctx(ctx, inner, allow_step);
            ctx.scope.truncate(scope_len);
            match prev_env {
                Some(old) => {
                    ctx.env.insert(*lid, old);
                }
                None => {
                    ctx.env.remove(lid);
                }
            }
            if had_tok {
                ctx.typeok_locals.insert(*lid);
            } else {
                ctx.typeok_locals.remove(lid);
            }
            match prev_bounds {
                Some(old) => {
                    ctx.local_bounds.insert(*lid, old);
                }
                None => {
                    ctx.local_bounds.remove(lid);
                }
            }
            let body = res?;
            if is_all {
                let qbody = if cond == "true" { body } else { format!("(=> {cond} {body})") };
                Ok(format!("(forall (({bname} {bsort})) {qbody})"))
            } else {
                let qbody = if cond == "true" { body } else { format!("(and {cond} {body})") };
                Ok(format!("(exists (({bname} {bsort})) {qbody})"))
            }
        }
        _ => Err(EncodeError::new(
            "nested temporal operators are not supported inside a safety predicate in SMT",
            None,
        )),
    }
}

fn combine_named_preds(name: &str, preds: Vec<NamedPred>) -> NamedPred {
    if preds.is_empty() {
        return NamedPred {
            name: name.to_owned(),
            smt: "true".to_owned(),
            skolems: Vec::new(),
            axioms: Vec::new(),
            choose_defined: Vec::new(),
            eval_checks: Vec::new(),
        };
    }
    let mut parts = Vec::with_capacity(preds.len());
    let mut skolems = Vec::new();
    let mut axioms = Vec::new();
    let mut choose_defined = Vec::new();
    let mut eval_checks = Vec::new();
    for p in preds {
        if p.smt != "true" {
            parts.push(p.smt);
        }
        skolems.extend(p.skolems);
        axioms.extend(p.axioms);
        choose_defined.extend(p.choose_defined);
        eval_checks.extend(p.eval_checks);
    }
    NamedPred {
        name: name.to_owned(),
        smt: smt_and(&parts),
        skolems,
        axioms,
        choose_defined,
        eval_checks,
    }
}

/// Renames `s_cur -> s_next`, any `(pre_var -> post_var)` in `binders`, and every skolem with
/// `sk_suffix` so an invariant predicate can be safely folded into a step predicate.
fn rename_pred_to_next(
    pred: &NamedPred,
    binders: &[(String, String, String)],
    sk_suffix: &str,
) -> NamedPred {
    let apply = |mut s: String| -> String {
        s = crate::prove::replace_ident(&s, "s_cur", "s_next");
        for (pre, post, _) in binders {
            s = crate::prove::replace_ident(&s, pre, post);
        }
        for sk in &pred.skolems {
            s = crate::prove::replace_ident(&s, &sk.name, &format!("{}{sk_suffix}", sk.name));
        }
        s
    };
    NamedPred {
        name: pred.name.clone(),
        smt: apply(pred.smt.clone()),
        skolems: pred
            .skolems
            .iter()
            .map(|sk| Skolem {
                name: format!("{}{sk_suffix}", sk.name),
                args: sk.args.clone(),
                ret: sk.ret.clone(),
            })
            .collect(),
        axioms: pred.axioms.iter().map(|a| apply(a.clone())).collect(),
        choose_defined: pred.choose_defined.iter().map(|c| apply(c.clone())).collect(),
        eval_checks: pred
            .eval_checks
            .iter()
            .map(|ev| EvalCheck {
                reason: ev.reason.clone(),
                smt: apply(ev.smt.clone()),
                simple_smt: ev.simple_smt.as_ref().map(|s| apply(s.clone())),
                span: ev.span,
                uncertain_order: ev.uncertain_order,
                map_dom_fn: ev.map_dom_fn.clone(),
            })
            .collect(),
    }
}

fn build_guarantees_prop(
    name: &str,
    span: Span,
    env: SafetyParts,
    sys: SafetyParts,
) -> GuaranteesProp {
    let env_inv_next: Vec<NamedPred> = env
        .inv_preds
        .iter()
        .enumerate()
        .map(|(i, p)| rename_pred_to_next(p, &[], &format!("_geinv{i}")))
        .collect();
    let env_inv = combine_named_preds(name, env.inv_preds.clone());
    let mut env_init_list = env.init_preds;
    env_init_list.extend(env.inv_preds);
    let env_init = combine_named_preds(name, env_init_list);
    let mut env_step_list = env.step_preds;
    env_step_list.extend(env_inv_next);
    let env_step = combine_named_preds(name, env_step_list);

    let sys_inv_next: Vec<NamedPred> = sys
        .inv_preds
        .iter()
        .enumerate()
        .map(|(i, p)| rename_pred_to_next(p, &[], &format!("_gsinv{i}")))
        .collect();
    let sys_inv = combine_named_preds(name, sys.inv_preds.clone());
    let mut sys_init_list = sys.init_preds;
    sys_init_list.extend(sys.inv_preds);
    let sys_init = combine_named_preds(name, sys_init_list);
    let mut sys_step_list = sys.step_preds;
    sys_step_list.extend(sys_inv_next);
    let sys_step = combine_named_preds(name, sys_step_list);

    GuaranteesProp {
        name: name.to_owned(),
        span,
        env_init,
        env_inv,
        env_step,
        sys_init,
        sys_inv,
        sys_step,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn herbrand_analyzer_walks_define_fun_bodies_with_polarity() {
        let spec = r#"
type Node;
struct State { r: Set<(Node, Node)> }
impl State {
    action init() -> State { State { r: {} } }
    action next(self) -> State { self }
    fn every_has_peer(self) -> Bool { all a: Node { exists b: Node { (a, b) in self.r } } }
}
model every { init = State::init; next = State::next; deadlock = false; invariants = [State::every_has_peer]; }
"#;
        let prog = spock_types::load_abstract("test.spock", spec, Some("every")).unwrap();
        let enc = encode_for(&prog, crate::Solver::Z3).unwrap();
        let smt_pos = format!(
            "{}\n(declare-const s_0 {})\n(define-fun inv_helper ((s {})) Bool (forall ((a T_0)) (exists ((b T_0)) (select (T_1_f0 s) (mk_Tup_2 a b)))))\n(assert (inv_helper s_0))\n",
            enc.preamble, enc.state_sort, enc.state_sort
        );
        // Positive `forall a: Node. exists b: Node.` inside a `define-fun` has no finite Herbrand bound.
        assert_eq!(enc.abstract_crosscheck_bound(&smt_pos), None);

        let smt_neg = format!(
            "{}\n(declare-const s_0 {})\n(define-fun all_nodes ((s {})) Bool (forall ((a T_0) (b T_0) (c T_0)) (= a b)))\n(assert (not (all_nodes s_0)))\n",
            enc.preamble, enc.state_sort, enc.state_sort
        );
        // Negated `forall` with 3 `Node` binders inside a `define-fun` adds 3 existential witnesses.
        assert_eq!(enc.abstract_crosscheck_bound(&smt_neg), Some(3));
    }

    #[test]
    fn herbrand_analyzer_tracks_let_bound_array_disequalities() {
        let spec = r#"
type Node;
struct State { s: Set<Node>, t: Set<Node> }
impl State {
    action init() -> State { State { s: {}, t: {} } }
    action next(self) -> State { self }
    fn eq(self) -> Bool { self.s == self.t }
}
model every { init = State::init; next = State::next; deadlock = false; invariants = [State::eq]; }
"#;
        let prog = spock_types::load_abstract("test.spock", spec, Some("every")).unwrap();
        let enc = encode_for(&prog, crate::Solver::Z3).unwrap();
        let smt_direct = format!(
            "{}\n(declare-const s_0 {})\n(declare-const n_0 T_0)\n(declare-const n_1 T_0)\n(assert (not (= (T_1_f0 s_0) (T_1_f1 s_0))))\n",
            enc.preamble, enc.state_sort
        );
        let smt_let = format!(
            "{}\n(declare-const s_0 {})\n(declare-const n_0 T_0)\n(declare-const n_1 T_0)\n(assert (let ((a (T_1_f0 s_0))) (let ((b (T_1_f1 s_0))) (not (= a b)))))\n",
            enc.preamble, enc.state_sort
        );
        assert_eq!(
            enc.abstract_crosscheck_bound(&smt_let),
            enc.abstract_crosscheck_bound(&smt_direct)
        );
        assert_eq!(enc.abstract_crosscheck_bound(&smt_let), Some(3));
    }

    #[test]
    fn ty_within_compares_folded_range_values() {
        let spec = r#"
struct State { small: Set<0..=2>, big: Set<0..=5>, same: Set<0..=2> }
impl State {
    action init() -> State { State { small: {}, big: {}, same: {} } }
    action next(self) -> State { self }
    fn ok(self) -> Bool { true }
}
model m { init = State::init; next = State::next; deadlock = false; invariants = [State::ok]; }
"#;
        let prog = spock_types::load("test.spock", spec, Some("m")).unwrap();
        let enc = encode_for(&prog, crate::Solver::Z3).unwrap();
        let TypeDefKind::Struct(fields) = &prog.types[prog.state.index()].kind else {
            unreachable!()
        };
        let (small, big, same) = (fields[0].ty, fields[1].ty, fields[2].ty);
        assert!(ty_within(&prog, &enc.const_ints, small, big));
        assert!(ty_within(&prog, &enc.const_ints, small, same));
        assert!(!ty_within(&prog, &enc.const_ints, big, small));
    }
}
