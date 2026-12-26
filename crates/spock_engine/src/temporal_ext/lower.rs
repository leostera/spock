//! Lowering for `Temporal::Guarantees`, `Temporal::ExistsVar`, and `Temporal::ForallVar`
//! (RFD0027 Phase 1 and Phase 2).

mod integer;
pub(super) use integer::IntegerGuard;
use integer::{IntegerComparison, integer_comparison};

use std::collections::{HashMap, HashSet};

use spock_ir::{
    BinOp, Domain, Expr, ExprKind, FnId, Function, Local, LocalId, Program, Property, Temporal, Ty,
    Type, TypeDefKind, TypeId,
};

use crate::{
    hoist::Hoist,
    properties::{self, Formula, Level},
    rt::Error,
};

/// A single temporal variable binder (`pre` = current value, `post` = next value, `domain` = `Set<T>`).
#[derive(Debug, Clone)]
pub(crate) struct TemporalBinder {
    pub pre: LocalId,
    pub post: LocalId,
    pub domain: FnId,
}

/// A decomposed safety specification `Init(s) && always(Inv(s)) && always(Step(s, s'))`.
/// Predicates take `1 + property.locals.len()` (for `init`/`inv`) or `2 + property.locals.len()`
/// (for `step`) arguments.
#[derive(Debug, Clone)]
pub(crate) struct SafetySpecFns {
    pub init: Option<FnId>,
    pub inv: Option<FnId>,
    pub step: Option<FnId>,
    /// Whether `init`/`inv` transitively reads `self: State`.
    pub init_reads_state: bool,
    /// Satisfiability of the entire initial environment when known statically.
    pub initial_witness: Option<bool>,
    /// Optional 0-state `exists s: State { init(s) && inv(s) }` check for small finite `State`.
    pub init_sat: Option<FnId>,
}

/// A proof that an atom is constant, or a way to check that for fixed binder values.
#[derive(Debug)]
pub(crate) enum AtomCheck {
    Independent,
    /// Evaluate on the full state type (pairs of distinct states for step atoms).
    Finite(FnId),
    /// Usable only if every evaluation on the finite domain succeeds.
    Probe(FnId),
}

type Fields = std::collections::BTreeMap<Vec<u32>, (i128, i128)>;

#[derive(Debug, Default)]
pub(crate) struct AtomChecks {
    /// One canonical enumeration of State, shared by all atoms on both sides.
    pub domain: Option<FnId>,
    /// A speculative atom alone must not force expansion of hidden-only tables.
    pub required_domain: bool,
    pub atoms: HashMap<FnId, AtomCheck>,
    /// Total predicates that share a valuation within one label.
    pub(super) integer: HashMap<FnId, IntegerGuard>,
    pub(super) steps: HashMap<FnId, IntegerGuard>,
    pub(super) equality: HashMap<FnId, (Vec<u32>, bool)>,
    pub(super) fields: Option<Fields>,
    /// Both signs have witnesses in isolation. No independence from other guards.
    pub(super) remainder: HashSet<FnId>,
}

/// Body of a `forall_var` quantifier (evaluated on the `S x T` product graph).
#[derive(Debug)]
pub(crate) enum ForallBody {
    Safety(SafetySpecFns),
    Ltl(Formula),
    GuaranteesSafety { lhs: SafetySpecFns, rhs: SafetySpecFns },
    GuaranteesLtl { lhs: Formula, rhs: Formula, checks: Box<AtomChecks> },
    ExistsVarSafety { binders: Vec<TemporalBinder>, spec: ExistsSafety },
    ExistsVarLtl { binders: Vec<TemporalBinder>, body: ExistsLtl },
}

/// Lowered form of one extended temporal property part.
#[derive(Debug)]
pub(crate) enum ExtKind {
    GuaranteesSafety { lhs: SafetySpecFns, rhs: SafetySpecFns },
    GuaranteesLtl { lhs: Formula, rhs: Formula, checks: Box<AtomChecks> },
    ExistsVarSafety { binders: Vec<TemporalBinder>, spec: ExistsSafety },
    ExistsVarLtl { binders: Vec<TemporalBinder>, body: ExistsLtl },
    ForallVar { binders: Vec<TemporalBinder>, body: Box<ForallBody> },
}

/// One lowered extended temporal property part, possibly under outer rigid `all` binders.
#[derive(Debug)]
pub(crate) struct ExtProperty {
    pub name: String,
    pub locals: usize,
    pub outer_binders: Vec<(LocalId, FnId)>,
    pub kind: ExtKind,
}

/// All extended temporal properties lowered for a model.
#[derive(Default, Debug)]
pub(crate) struct Properties {
    pub items: Vec<ExtProperty>,
    /// All synthesized functions to compile: `(FnId, state_params, extra_params)`.
    pub fns: Vec<(FnId, usize, usize)>,
    /// Distinct property names handled here, in declaration order.
    pub names: Vec<String>,
}

impl Properties {
    pub(crate) fn is_empty(&self) -> bool {
        self.items.is_empty()
    }

    /// Safety and guarantees inspect finite prefixes. General LTL searches
    /// already enforce fairness while looking for an accepting cycle.
    pub(crate) fn needs_fair_prefixes(&self) -> bool {
        self.items.iter().any(|prop| match &prop.kind {
            ExtKind::ExistsVarLtl { .. } => false,
            ExtKind::ForallVar { body, .. } => {
                !matches!(body.as_ref(), ForallBody::Ltl(_) | ForallBody::ExistsVarLtl { .. })
            }
            _ => true,
        })
    }

    pub(crate) fn add_part(
        &mut self,
        program: &mut Program,
        property: &Property,
        outer_binders: &[(LocalId, &Domain)],
        formula: &Temporal,
    ) -> Result<(), Error> {
        let mut compiled_outer = Vec::with_capacity(outer_binders.len());
        for &(local, domain) in outer_binders {
            let f = add_domain_fn(program, property, domain, &mut self.fns);
            compiled_outer.push((local, f));
        }
        let normalized = normalize_ext(formula);
        let kind = lower_ext_kind(program, property, &normalized, &mut self.fns)?;
        self.items.push(ExtProperty {
            name: property.name.clone(),
            locals: property.locals.len(),
            outer_binders: compiled_outer,
            kind,
        });
        if !self.names.contains(&property.name) {
            self.names.push(property.name.clone());
        }
        Ok(())
    }
}

/// Pushes negations past `ExistsVar`/`ForallVar` (De Morgan duality) and strips double negations.
fn normalize_ext(formula: &Temporal) -> Temporal {
    match formula {
        Temporal::Not(inner) => match inner.as_ref() {
            Temporal::Not(p) => normalize_ext(p),
            Temporal::ExistsVar { pre, post, domain, body } => Temporal::ForallVar {
                pre: *pre,
                post: *post,
                domain: domain.clone(),
                body: Box::new(normalize_ext(&Temporal::Not(body.clone()))),
            },
            Temporal::ForallVar { pre, post, domain, body } => Temporal::ExistsVar {
                pre: *pre,
                post: *post,
                domain: domain.clone(),
                body: Box::new(normalize_ext(&Temporal::Not(body.clone()))),
            },
            _ => formula.clone(),
        },
        Temporal::ExistsVar { pre, post, domain, body } => Temporal::ExistsVar {
            pre: *pre,
            post: *post,
            domain: domain.clone(),
            body: Box::new(normalize_ext(body)),
        },
        Temporal::ForallVar { pre, post, domain, body } => Temporal::ForallVar {
            pre: *pre,
            post: *post,
            domain: domain.clone(),
            body: Box::new(normalize_ext(body)),
        },
        Temporal::Guarantees(lhs, rhs) => {
            Temporal::Guarantees(Box::new(normalize_ext(lhs)), Box::new(normalize_ext(rhs)))
        }
        _ => formula.clone(),
    }
}

/// Moving hidden variables out of a conjunction must not change what counts
/// as a stutter in the other conjuncts. Each step observes its original tuple
/// of in-scope variables, even when the predicate never reads those variables.
#[derive(Debug)]
pub(crate) struct ExistsSafety {
    pub state: SafetySpecFns,
    pub steps: Vec<(FnId, Vec<LocalId>)>,
}

#[derive(Debug)]
pub(crate) struct ExistsLtl {
    pub formula: Formula,
    pub scopes: HashMap<FnId, Vec<LocalId>>,
}

enum ExistsBody {
    Safety(ExistsSafety),
    Ltl(ExistsLtl),
}

/// Keep ordinary conjunctions together for short-circuiting and atom reuse.
fn peel_exists_vars<'a>(
    formula: &'a Temporal,
    binders: &mut Vec<(LocalId, LocalId, Domain)>,
    active: &mut Vec<LocalId>,
    parts: &mut Vec<(&'a Temporal, Vec<LocalId>)>,
) {
    match formula {
        Temporal::ExistsVar { pre, post, domain, body } => {
            binders.push((*pre, *post, domain.clone()));
            active.push(*pre);
            peel_exists_vars(body, binders, active, parts);
            active.pop();
        }
        Temporal::And(ps) if formula.contains_temporal_ext() => {
            for p in ps {
                peel_exists_vars(p, binders, active, parts);
            }
        }
        _ => parts.push((formula, active.clone())),
    }
}

fn lower_exists(
    program: &mut Program,
    property: &Property,
    formula: &Temporal,
    fns: &mut Vec<(FnId, usize, usize)>,
) -> Result<(Vec<TemporalBinder>, ExistsBody), Error> {
    let mut raw_binders = Vec::new();
    let mut parts = Vec::new();
    peel_exists_vars(formula, &mut raw_binders, &mut Vec::new(), &mut parts);
    if parts.iter().any(|(p, _)| p.contains_temporal_ext()) {
        return Err(Error::new(format!(
            "property {}: nesting `guarantees` or `forall_var` inside `exists_var` is not supported",
            property.name
        )).at(property.span));
    }
    // The source front end assigns fresh IDs, but validated IR may reuse
    // locals in sibling scopes. Combining such binders in one product would
    // overwrite one witness with the other when writing the argument tuple.
    let mut slots = HashSet::new();
    for &(pre, post, _) in &raw_binders {
        if !slots.insert(pre) || !slots.insert(post) {
            return Err(Error::new(format!(
                "property {}: existential binders in the same product need distinct local IDs",
                property.name
            ))
            .at(property.span));
        }
    }
    let binders = compile_temporal_binders(program, property, &raw_binders, fns);
    let safety = parts.iter().map(|(p, _)| decompose_safety(p)).collect::<Option<Vec<_>>>();
    let body = if let Some(specs) = safety {
        let mut state = RawSafetySpec::default();
        let mut steps = Vec::new();
        for (spec, (_, scope)) in specs.into_iter().zip(parts) {
            state.inits.extend(spec.inits);
            state.invs.extend(spec.invs);
            if let Some(f) = compile_conj(program, property, &spec.steps, 2, fns) {
                steps.push((f, scope));
            }
        }
        let state = compile_safety_spec(program, property, &state, false, fns);
        ExistsBody::Safety(ExistsSafety { state, steps })
    } else {
        let mut scopes = HashMap::new();
        let mut formulas = Vec::with_capacity(parts.len());
        for (p, scope) in parts {
            // Reuse atom IDs only within a scope. The very same predicate can
            // have different stutter semantics in a sibling conjunct.
            let start = fns.len();
            formulas.push(lower_ltl(program, property, p, fns, None));
            if scope.len() != binders.len() {
                for &(f, states, _) in &fns[start..] {
                    if states == 2 {
                        scopes.insert(f, scope.clone());
                    }
                }
            }
        }
        let formula =
            if formulas.len() == 1 { formulas.pop().unwrap() } else { Formula::And(formulas) };
        ExistsBody::Ltl(ExistsLtl { formula, scopes })
    };
    Ok((binders, body))
}

/// Peels nested `ForallVar` binders.
fn peel_forall_vars(
    formula: &Temporal,
    out_binders: &mut Vec<(LocalId, LocalId, Domain)>,
) -> Temporal {
    match formula {
        Temporal::ForallVar { pre, post, domain, body } => {
            out_binders.push((*pre, *post, domain.clone()));
            peel_forall_vars(body, out_binders)
        }
        _ => formula.clone(),
    }
}

fn lower_ext_kind(
    program: &mut Program,
    property: &Property,
    formula: &Temporal,
    fns: &mut Vec<(FnId, usize, usize)>,
) -> Result<ExtKind, Error> {
    match formula {
        Temporal::Guarantees(lhs, rhs) => {
            if lhs.contains_temporal_ext() || rhs.contains_temporal_ext() {
                return Err(Error::new(format!(
                    "property {}: nesting `guarantees`/`exists_var`/`forall_var` inside `guarantees` operands is not supported",
                    property.name
                ))
                .at(property.span));
            }
            if let (Some(lhs_spec), Some(rhs_spec)) =
                (decompose_safety(lhs), decompose_safety(rhs))
            {
                let lhs_fns = compile_safety_spec(program, property, &lhs_spec, true, fns);
                let rhs_fns = compile_safety_spec(program, property, &rhs_spec, false, fns);
                Ok(ExtKind::GuaranteesSafety { lhs: lhs_fns, rhs: rhs_fns })
            } else {
                let mut checks = Box::<AtomChecks>::default();
                let lhs_f = lower_ltl(program, property, lhs, fns, Some(&mut checks));
                let rhs_f = lower_ltl(program, property, rhs, fns, Some(&mut checks));
                Ok(ExtKind::GuaranteesLtl { lhs: lhs_f, rhs: rhs_f, checks })
            }
        }
        Temporal::ExistsVar { .. } => {
            let (binders, body) = lower_exists(program, property, formula, fns)?;
            Ok(match body {
                ExistsBody::Safety(spec) => ExtKind::ExistsVarSafety { binders, spec },
                ExistsBody::Ltl(body) => ExtKind::ExistsVarLtl { binders, body },
            })
        }
        Temporal::ForallVar { .. } => {
            let mut raw_binders = Vec::new();
            let inner = peel_forall_vars(formula, &mut raw_binders);
            let inner = normalize_ext(&inner);
            let binders = compile_temporal_binders(program, property, &raw_binders, fns);
            let body = lower_forall_body(
                program,
                property,
                &inner,
                fns,
            )?;
            Ok(ExtKind::ForallVar { binders, body: Box::new(body) })
        }
        _ => Err(Error::new(format!(
            "property {}: `guarantees`, `exists_var`, and `forall_var` must appear at the top level (or under `&&`, `all`, or `forall_var`)",
            property.name
        ))
        .at(property.span)),
    }
}

fn lower_forall_body(
    program: &mut Program,
    property: &Property,
    formula: &Temporal,
    fns: &mut Vec<(FnId, usize, usize)>,
) -> Result<ForallBody, Error> {
    match formula {
        Temporal::Guarantees(lhs, rhs) => {
            if lhs.contains_temporal_ext() || rhs.contains_temporal_ext() {
                return Err(Error::new(format!(
                    "property {}: nesting extended temporal operators inside `guarantees` operands is not supported",
                    property.name
                ))
                .at(property.span));
            }
            if let (Some(lhs_spec), Some(rhs_spec)) = (decompose_safety(lhs), decompose_safety(rhs))
            {
                let lhs_fns = compile_safety_spec(program, property, &lhs_spec, true, fns);
                let rhs_fns = compile_safety_spec(program, property, &rhs_spec, false, fns);
                Ok(ForallBody::GuaranteesSafety { lhs: lhs_fns, rhs: rhs_fns })
            } else {
                let mut checks = Box::<AtomChecks>::default();
                let lhs_f = lower_ltl(program, property, lhs, fns, Some(&mut checks));
                let rhs_f = lower_ltl(program, property, rhs, fns, Some(&mut checks));
                Ok(ForallBody::GuaranteesLtl { lhs: lhs_f, rhs: rhs_f, checks })
            }
        }
        Temporal::ExistsVar { .. } => {
            let (binders, body) = lower_exists(program, property, formula, fns)?;
            Ok(match body {
                ExistsBody::Safety(spec) => ForallBody::ExistsVarSafety { binders, spec },
                ExistsBody::Ltl(body) => ForallBody::ExistsVarLtl { binders, body },
            })
        }
        _ if formula.contains_temporal_ext() => Err(Error::new(format!(
            "property {}: unsupported nested extended temporal operator inside `forall_var`",
            property.name
        ))
        .at(property.span)),
        _ => {
            if let Some(spec) = decompose_safety(formula) {
                let spec_fns = compile_safety_spec(program, property, &spec, false, fns);
                return Ok(ForallBody::Safety(spec_fns));
            }
            let ltl = lower_ltl(program, property, formula, fns, None);
            Ok(ForallBody::Ltl(ltl))
        }
    }
}

fn compile_temporal_binders(
    program: &mut Program,
    property: &Property,
    raw: &[(LocalId, LocalId, Domain)],
    fns: &mut Vec<(FnId, usize, usize)>,
) -> Vec<TemporalBinder> {
    raw.iter()
        .map(|(pre, post, domain)| {
            let d_fn = add_domain_fn(program, property, domain, fns);
            TemporalBinder { pre: *pre, post: *post, domain: d_fn }
        })
        .collect()
}

fn add_domain_fn(
    program: &mut Program,
    property: &Property,
    domain: &Domain,
    fns: &mut Vec<(FnId, usize, usize)>,
) -> FnId {
    let name = format!("{} (a domain)", property.name);
    let f = properties::domain_function(program, name, &property.locals, domain, property.span);
    fns.push((f, 0, property.locals.len()));
    f
}

/// Decomposed AST parts of a canonical safety spec `Init && always(Inv) && always(Step)`.
#[derive(Default)]
struct RawSafetySpec {
    inits: Vec<Temporal>,
    invs: Vec<Temporal>,
    steps: Vec<Temporal>,
}

fn decompose_safety(formula: &Temporal) -> Option<RawSafetySpec> {
    let mut spec = RawSafetySpec::default();
    collect_safety(formula, &mut Vec::new(), &mut spec)?;
    Some(spec)
}

fn wrap_all(binders: &[(LocalId, Domain)], body: Temporal) -> Temporal {
    binders
        .iter()
        .rev()
        .fold(body, |acc, (local, domain)| Temporal::All(*local, domain.clone(), Box::new(acc)))
}

fn collect_safety(
    formula: &Temporal,
    binders: &mut Vec<(LocalId, Domain)>,
    out: &mut RawSafetySpec,
) -> Option<()> {
    match formula {
        Temporal::And(ps) => {
            for p in ps {
                collect_safety(p, binders, out)?;
            }
            Some(())
        }
        Temporal::All(local, domain, body) => {
            binders.push((*local, domain.clone()));
            let r = collect_safety(body, binders, out);
            binders.pop();
            r
        }
        Temporal::Always(inner) => collect_always(inner, binders, out),
        p => match properties::level_opt(p)? {
            Level::State => {
                out.inits.push(wrap_all(binders, p.clone()));
                Some(())
            }
            Level::Step | Level::Temporal => None,
        },
    }
}

fn collect_always(
    formula: &Temporal,
    binders: &mut Vec<(LocalId, Domain)>,
    out: &mut RawSafetySpec,
) -> Option<()> {
    match formula {
        // Like lower_ltl_rec, keep a mixed state/step predicate inside one
        // stutter bracket. Splitting it would impose the state conjunct on
        // stutters and could evaluate it despite a false step guard.
        Temporal::And(ps) if properties::level_opt(formula)? != Level::Step => {
            for p in ps {
                collect_always(p, binders, out)?;
            }
            Some(())
        }
        Temporal::Always(inner) => collect_always(inner, binders, out),
        Temporal::All(local, domain, body) => {
            binders.push((*local, domain.clone()));
            let r = collect_always(body, binders, out);
            binders.pop();
            r
        }
        p => match properties::level_opt(p)? {
            Level::State => {
                out.invs.push(wrap_all(binders, p.clone()));
                Some(())
            }
            Level::Step => {
                out.steps.push(wrap_all(binders, p.clone()));
                Some(())
            }
            Level::Temporal => None,
        },
    }
}

fn compile_conj(
    program: &mut Program,
    property: &Property,
    parts: &[Temporal],
    states: u32,
    fns: &mut Vec<(FnId, usize, usize)>,
) -> Option<FnId> {
    if parts.is_empty() {
        return None;
    }
    let combined = if parts.len() == 1 { parts[0].clone() } else { Temporal::And(parts.to_vec()) };
    let f = properties::function(program, property, &[], &combined, states);
    program.fns[f.index()].params += property.locals.len() as u32;
    fns.push((f, states as usize, property.locals.len()));
    Some(f)
}

fn compile_safety_spec(
    program: &mut Program,
    property: &Property,
    raw: &RawSafetySpec,
    build_sat_check: bool,
    fns: &mut Vec<(FnId, usize, usize)>,
) -> SafetySpecFns {
    let init = compile_conj(program, property, &raw.inits, 1, fns);
    let inv = compile_conj(program, property, &raw.invs, 1, fns);
    let step = compile_conj(program, property, &raw.steps, 2, fns);

    let init_reads_state = init.is_some_and(|f| fn_reads_state(program, f))
        || inv.is_some_and(|f| fn_reads_state(program, f));

    // Only the environment of a guarantee needs a witness for the
    // empty prefix. Inspect its existing conjuncts without cloning them.
    let initial_witness = if build_sat_check { initial_satisfiability(program, raw) } else { None };

    let init_sat = if build_sat_check
        && initial_witness.is_none()
        && init_reads_state
        && (init.is_some() || inv.is_some())
        && is_small_finite_state(program)
    {
        Some(build_exists_state_fn(program, property, init, inv, fns))
    } else {
        None
    };

    SafetySpecFns { init, inv, step, init_reads_state, initial_witness, init_sat }
}

/// Synthesizes `fn(locals..) -> Bool { exists s: State { init(s, locals..) && inv(s, locals..) } }`
/// for exact `InitE` satisfiability on small finite `State` types.
fn build_exists_state_fn(
    program: &mut Program,
    property: &Property,
    init: Option<FnId>,
    inv: Option<FnId>,
    fns: &mut Vec<(FnId, usize, usize)>,
) -> FnId {
    let span = property.span;
    let state_ty = program.intern(Type::Def(program.state));
    let bool_ty = program.intern(Type::Bool);
    let locals_n = property.locals.len();
    let mut locals = property.locals.clone();
    let s_local = LocalId(locals.len() as u32);
    locals.push(Local { name: "__s".to_owned(), ty: state_ty, span });

    let call = |f: FnId| -> Expr {
        let mut args = Vec::with_capacity(1 + locals_n);
        args.push(Expr { kind: ExprKind::Local(s_local), ty: state_ty, span });
        for (i, l) in property.locals.iter().enumerate() {
            args.push(Expr { kind: ExprKind::Local(LocalId(i as u32)), ty: l.ty, span });
        }
        Expr { kind: ExprKind::Call(f, args), ty: bool_ty, span }
    };

    let pred = match (init, inv) {
        (Some(a), Some(b)) => Expr {
            kind: ExprKind::Binary(BinOp::And, Box::new(call(a)), Box::new(call(b))),
            ty: bool_ty,
            span,
        },
        (Some(a), None) | (None, Some(a)) => call(a),
        (None, None) => Expr { kind: ExprKind::Bool(true), ty: bool_ty, span },
    };
    let body = Expr {
        kind: ExprKind::Quant {
            exists: true,
            binders: vec![(s_local, Domain::Type(state_ty))],
            body: Box::new(pred),
        },
        ty: bool_ty,
        span,
    };
    program.fns.push(Function {
        name: format!("{} (env init sat)", property.name),
        params: locals_n as u32,
        locals,
        ret: bool_ty,
        body,
        recursive: false,
        span,
    });
    let f = FnId(u32::try_from(program.fns.len() - 1).expect("fewer than 2^32 functions"));
    fns.push((f, 0, locals_n));
    f
}

/// Restrict speculative evaluation to scalar expressions. A finite input
/// domain does not bound the cost of recursion, actions or building collections.
fn scalar_probe(program: &Program, root: FnId) -> bool {
    let mut pending = vec![root];
    let mut seen = HashSet::new();
    while let Some(f) = pending.pop() {
        if !seen.insert(f) {
            continue;
        }
        let function = &program.fns[f.index()];
        if function.recursive {
            return false;
        }
        let mut scalar = true;
        function.body.visit(&mut |e| match &e.kind {
            ExprKind::Bool(_)
            | ExprKind::Int(_)
            | ExprKind::Atom(..)
            | ExprKind::Const(_)
            | ExprKind::Local(_)
            | ExprKind::Field(..)
            | ExprKind::Component(..)
            | ExprKind::If { .. }
            | ExprKind::Let { .. }
            | ExprKind::Unary(..) => {}
            ExprKind::Binary(..)
                if matches!(
                    program.ty(e.ty),
                    Type::Bool | Type::Nat | Type::Int | Type::Range { .. }
                ) => {}
            ExprKind::Call(g, _) => pending.push(*g),
            _ => scalar = false,
        });
        if !scalar {
            return false;
        }
    }
    true
}

/// Lower a plain LTL formula. Only `guarantees` needs unrestricted continuation checks.
fn lower_ltl(
    program: &mut Program,
    property: &Property,
    formula: &Temporal,
    fns: &mut Vec<(FnId, usize, usize)>,
    checks: Option<&mut AtomChecks>,
) -> Formula {
    let mut atoms = Vec::new();
    let result = lower_ltl_rec(program, property, formula, fns, &mut atoms);
    if let Some(checks) = checks {
        let finite = is_small_finite_state(program);
        if !finite
            && checks.fields.is_none()
            && atoms.iter().any(|(atom, _)| properties::level(atom) == Level::Step)
        {
            checks.fields = integer::fields(program);
        }
        for (atom, f) in atoms {
            // The comparison proof requires total operands, including checked negative
            // literals. Hoist treats all unary negations as potentially partial.
            let test = integer_comparison(program, &atom);
            if matches!(test, Some(IntegerComparison::Constant(_))) {
                // Even an identically true step needs a distinct successor.
                if finite && properties::level(&atom) == Level::Step {
                    checks.required_domain = true;
                    checks.domain.get_or_insert_with(|| {
                        let ty = program.intern(Type::Def(program.state));
                        add_domain_fn(program, property, &Domain::Type(ty), fns)
                    });
                }
                checks.atoms.insert(f, AtomCheck::Independent);
                continue;
            }
            let remainder = test.is_none() && integer::variable_remainder(program, &atom);
            if remainder {
                checks.remainder.insert(f);
            }
            let total = test.is_some() || remainder;
            match test {
                Some(IntegerComparison::Field(guard)) => {
                    checks.integer.insert(f, guard);
                }
                Some(IntegerComparison::Step(guard)) => {
                    checks.steps.insert(f, guard);
                }
                None if !finite => {
                    if let Some(eq) = integer::step_equality(program, &atom) {
                        checks.equality.insert(f, eq);
                        continue;
                    }
                }
                _ => {}
            }
            // A syntactically partial predicate can be total on every typed
            // input. Even hidden-only probes must cover all assignments.
            let probe = !total && Hoist::new(program).function_fails(f);
            if probe && (!finite || !scalar_probe(program, f)) {
                continue;
            }
            let step = properties::level(&atom) == Level::Step;
            if !probe && !step && !fn_reads_state(program, f) {
                checks.atoms.insert(f, AtomCheck::Independent);
                continue;
            }
            if !step && !finite {
                continue;
            }
            // A constant step can still require a distinct endpoint. Even
            // then we need to know whether the alphabet is a singleton.
            if finite {
                checks.required_domain |= !probe;
                checks.domain.get_or_insert_with(|| {
                    let ty = program.intern(Type::Def(program.state));
                    add_domain_fn(program, property, &Domain::Type(ty), fns)
                });
            }
            if step && !probe {
                // A hidden binder may change across an edge even on a visible stutter.
                let mut visiting = HashSet::new();
                if !(0..program.fns[f.index()].params)
                    .any(|i| fn_reads_param(program, f, LocalId(i), &mut visiting))
                {
                    checks.atoms.insert(f, AtomCheck::Independent);
                    continue;
                }
                if !finite {
                    continue;
                }
            }
            // Pass the actual state argument(s) instead of reading graph nodes.
            let predicate =
                FnId(u32::try_from(program.fns.len()).expect("fewer than 2^32 functions"));
            program.fns.push(program.fns[f.index()].clone());
            fns.push((predicate, 0, (if step { 2 } else { 1 }) + property.locals.len()));
            let check =
                if probe { AtomCheck::Probe(predicate) } else { AtomCheck::Finite(predicate) };
            checks.atoms.insert(f, check);
        }
    }
    result
}

fn lower_ltl_rec(
    program: &mut Program,
    property: &Property,
    formula: &Temporal,
    fns: &mut Vec<(FnId, usize, usize)>,
    atoms: &mut Vec<(Temporal, FnId)>,
) -> Formula {
    let lvl = properties::level(formula);
    if lvl != Level::Temporal {
        let step = lvl == Level::Step;
        if let Some((_, f)) = atoms.iter().find(|(made, _)| made == formula) {
            return Formula::Atom { f: *f, step };
        }
        let states = if step { 2 } else { 1 };
        let f = properties::function(program, property, &[], formula, states);
        program.fns[f.index()].params += property.locals.len() as u32;
        fns.push((f, states as usize, property.locals.len()));
        atoms.push((formula.clone(), f));
        return Formula::Atom { f, step };
    }
    let mut go = |p: &Temporal| lower_ltl_rec(program, property, p, fns, atoms);
    match formula {
        Temporal::Not(p) => Formula::Not(Box::new(go(p))),
        Temporal::Implies(p, q) => Formula::Implies(Box::new(go(p)), Box::new(go(q))),
        Temporal::Always(p) => Formula::Always(Box::new(go(p))),
        Temporal::Eventually(p) => Formula::Eventually(Box::new(go(p))),
        Temporal::LeadsTo(p, q) => Formula::LeadsTo(Box::new(go(p)), Box::new(go(q))),
        Temporal::And(ps) => Formula::And(ps.iter().map(go).collect()),
        Temporal::Or(ps) => Formula::Or(ps.iter().map(go).collect()),
        Temporal::All(local, domain, body) | Temporal::Any(local, domain, body) => {
            let exists = matches!(formula, Temporal::Any(..));
            let domain = add_domain_fn(program, property, domain, fns);
            let body = Box::new(lower_ltl_rec(program, property, body, fns, atoms));
            Formula::Quant { exists, local: *local, domain, body }
        }
        _ => unreachable!("handled by level != Temporal or rejected before lower_ltl"),
    }
}

/// Checks whether function `f` transitively reads its parameter `LocalId(0)` (`self: State`).
pub(crate) fn fn_reads_state(program: &Program, f: FnId) -> bool {
    let mut visiting = HashSet::new();
    fn_reads_param(program, f, LocalId(0), &mut visiting)
}

fn fn_reads_param(
    program: &Program,
    f: FnId,
    param: LocalId,
    visiting: &mut HashSet<(FnId, LocalId)>,
) -> bool {
    if !visiting.insert((f, param)) {
        return true; // Conservative on recursion.
    }
    let result = expr_reads_param(program, &program.fns[f.index()].body, param, visiting);
    visiting.remove(&(f, param));
    result
}

fn expr_reads_param(
    program: &Program,
    expr: &Expr,
    param: LocalId,
    visiting: &mut HashSet<(FnId, LocalId)>,
) -> bool {
    match &expr.kind {
        ExprKind::Local(l) => *l == param,
        ExprKind::Call(callee, args) => args.iter().enumerate().any(|(i, arg)| {
            expr_reads_param(program, arg, param, visiting)
                && fn_reads_param(program, *callee, LocalId(i as u32), visiting)
        }),
        ExprKind::Bool(_)
        | ExprKind::Int(_)
        | ExprKind::BitVec(_)
        | ExprKind::Float(_)
        | ExprKind::Rational(_)
        | ExprKind::Char(_)
        | ExprKind::Str(_)
        | ExprKind::Atom(..)
        | ExprKind::Const(_) => false,
        ExprKind::Field(a, _) | ExprKind::Component(a, _) | ExprKind::Unary(_, a) => {
            expr_reads_param(program, a, param, visiting)
        }
        ExprKind::Index(a, b) | ExprKind::Binary(_, a, b) => {
            expr_reads_param(program, a, param, visiting)
                || expr_reads_param(program, b, param, visiting)
        }
        ExprKind::Builtin(_, args)
        | ExprKind::Struct(_, args)
        | ExprKind::Ctor(_, _, args)
        | ExprKind::Tuple(args)
        | ExprKind::Set(args)
        | ExprKind::Seq(args)
        | ExprKind::Enabled(_, args) => {
            args.iter().any(|a| expr_reads_param(program, a, param, visiting))
        }
        ExprKind::If { cond, then, otherwise } => {
            expr_reads_param(program, cond, param, visiting)
                || expr_reads_param(program, then, param, visiting)
                || expr_reads_param(program, otherwise, param, visiting)
        }
        ExprKind::Match { scrutinee, arms } => {
            expr_reads_param(program, scrutinee, param, visiting)
                || arms.iter().any(|(_, arm)| expr_reads_param(program, arm, param, visiting))
        }
        ExprKind::Let { value, body, .. } => {
            expr_reads_param(program, value, param, visiting)
                || expr_reads_param(program, body, param, visiting)
        }
        ExprKind::Map(pairs) => pairs.iter().any(|(k, v)| {
            expr_reads_param(program, k, param, visiting)
                || expr_reads_param(program, v, param, visiting)
        }),
        ExprKind::Update { base, updates } => {
            expr_reads_param(program, base, param, visiting)
                || updates.iter().any(|(path, v)| {
                    expr_reads_param(program, v, param, visiting)
                        || path.iter().any(|step| match step {
                            spock_ir::PathStep::Index(k) => {
                                expr_reads_param(program, k, param, visiting)
                            }
                            spock_ir::PathStep::Field(_) | spock_ir::PathStep::Component(_) => {
                                false
                            }
                        })
                })
        }
        ExprKind::Quant { binders, body, .. } => {
            binders.iter().any(|(_, d)| domain_reads_param(program, d, param, visiting))
                || expr_reads_param(program, body, param, visiting)
        }
        ExprKind::SetOf { binders, filter, value } => {
            binders.iter().any(|(_, d)| domain_reads_param(program, d, param, visiting))
                || filter.as_ref().is_some_and(|f| expr_reads_param(program, f, param, visiting))
                || expr_reads_param(program, value, param, visiting)
        }
        ExprKind::Choose { domain, body, .. } => {
            domain_reads_param(program, domain, param, visiting)
                || expr_reads_param(program, body, param, visiting)
        }
        ExprKind::MapOf { domain, value, .. } => {
            domain_reads_param(program, domain, param, visiting)
                || expr_reads_param(program, value, param, visiting)
        }
    }
}

fn domain_reads_param(
    program: &Program,
    domain: &Domain,
    param: LocalId,
    visiting: &mut HashSet<(FnId, LocalId)>,
) -> bool {
    match domain {
        Domain::Set(set) => expr_reads_param(program, set, param, visiting),
        Domain::Type(_) => false,
    }
}

/// The environment must have one common typed initial valuation. A
/// satisfiable subset says nothing about a remaining unsupported conjunct.
fn initial_satisfiability(program: &Program, raw: &RawSafetySpec) -> Option<bool> {
    let mut flat = Vec::new();
    for p in raw.inits.iter().chain(&raw.invs) {
        flatten_and(p, &mut flat);
    }
    let mut guards = Vec::new();
    let mut complete = true;
    for p in &flat {
        match integer_comparison(program, p) {
            Some(IntegerComparison::Constant(false)) => return Some(false),
            Some(IntegerComparison::Constant(true)) => {}
            Some(IntegerComparison::Field(guard)) => guards.push(guard),
            _ if flat.len() == 1 && integer::variable_remainder(program, p) => {}
            _ => {
                if let Temporal::Not(inner) = p
                    && flat.iter().any(|q| *q == inner.as_ref())
                {
                    return Some(false);
                }
                complete = false;
            }
        }
    }
    if guards.len() > 1 && !IntegerGuard::compatible(guards.iter().map(|g| (g, true))) {
        return Some(false);
    }
    complete.then_some(true)
}

fn flatten_and<'a>(formula: &'a Temporal, out: &mut Vec<&'a Temporal>) {
    match formula {
        Temporal::And(ps) => {
            for p in ps {
                flatten_and(p, out);
            }
        }
        _ => out.push(formula),
    }
}

/// Conservative static check: is `State` guaranteed finite and enumerable with at most 256 states?
fn is_small_finite_state(program: &Program) -> bool {
    let state_ty = program.types_iter_find_state();
    let Some(ty) = state_ty else { return false };
    let mut visiting = HashSet::new();
    small_type_card(program, ty, &mut visiting).is_some_and(|c| c <= 256)
}

trait ProgramStateTy {
    fn types_iter_find_state(&self) -> Option<Ty>;
}

impl ProgramStateTy for Program {
    fn types_iter_find_state(&self) -> Option<Ty> {
        let state = self.state;
        // Find the already-interned `Type::Def(self.state)` if present.
        self.tys
            .iter()
            .enumerate()
            .find_map(|(i, t)| matches!(t, Type::Def(id) if *id == state).then_some(Ty(i as u32)))
    }
}

// The front end represents an exclusive upper bound as a subtraction
// from a constant. Only admit sizes known before the engine runs.
fn range_bound(program: &Program, id: spock_ir::ConstId) -> Option<i64> {
    let mut expr = program.consts[id.index()].value.as_ref()?;
    let mut offset = 0i64;
    let mut remaining = program.consts.len();
    loop {
        match &expr.kind {
            ExprKind::Const(id) => {
                remaining = remaining.checked_sub(1)?;
                expr = program.consts[id.index()].value.as_ref()?;
            }
            ExprKind::Binary(BinOp::Sub, x, y) if matches!(y.kind, ExprKind::Int(1)) => {
                offset = offset.checked_add(1)?;
                expr = x;
            }
            ExprKind::Int(k) => return k.checked_sub(offset),
            ExprKind::Unary(spock_ir::UnOp::Neg, x) => {
                let ExprKind::Int(k) = x.kind else {
                    return None;
                };
                return k.checked_neg()?.checked_sub(offset);
            }
            _ => return None,
        }
    }
}

fn small_type_card(program: &Program, ty: Ty, visiting: &mut HashSet<TypeId>) -> Option<usize> {
    const CAP: usize = 256;
    match program.ty(ty) {
        Type::Bool => Some(2),
        Type::Range { lo, hi } => {
            let lo = range_bound(program, *lo)?;
            let hi = range_bound(program, *hi)?;
            let size = usize::try_from(hi.checked_sub(lo)?.checked_add(1)?).ok()?;
            (size <= CAP).then_some(size)
        }
        Type::Def(id) => {
            if !visiting.insert(*id) {
                return None;
            }
            let res = match &program.def(*id).kind {
                TypeDefKind::Atoms(atoms) => (atoms.len() <= CAP).then_some(atoms.len()),
                TypeDefKind::Abstract => None,
                TypeDefKind::Struct(fields) => {
                    let mut prod = 1usize;
                    for f in fields {
                        let c = small_type_card(program, f.ty, visiting)?;
                        prod = prod.checked_mul(c)?;
                        if prod > CAP {
                            return None;
                        }
                    }
                    Some(prod)
                }
                TypeDefKind::Variant(ctors) => {
                    let mut sum = 0usize;
                    for ctor in ctors {
                        let mut prod = 1usize;
                        for f in &ctor.fields {
                            let c = small_type_card(program, f.ty, visiting)?;
                            prod = prod.checked_mul(c)?;
                            if prod > CAP {
                                return None;
                            }
                        }
                        sum = sum.checked_add(prod)?;
                        if sum > CAP {
                            return None;
                        }
                    }
                    Some(sum)
                }
            };
            visiting.remove(id);
            res
        }
        Type::Tuple(tys) => {
            let mut prod = 1usize;
            for &t in tys {
                let c = small_type_card(program, t, visiting)?;
                prod = prod.checked_mul(c)?;
                if prod > CAP {
                    return None;
                }
            }
            Some(prod)
        }
        Type::Set(t) => {
            let c = small_type_card(program, *t, visiting)?;
            if c > 8 {
                return None;
            }
            let pow = 1usize << c;
            (pow <= CAP).then_some(pow)
        }
        _ => None,
    }
}
