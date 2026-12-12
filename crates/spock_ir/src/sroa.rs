//! Scalar Replacement of Aggregates (SROA) for linear opaque `any Trait` fields on `State`.
//!
//! Because `spock_types` statically enforces that `any Trait` fields on `State` are opaque,
//! linear, non-aliased structs that never escape into sets, maps, sequences, or variant payloads,
//! flattening them into top-level scalar/map/set fields on `State` and beta-reducing inlined
//! trait method calls is a semantics-preserving isomorphism:
//!
//! - `spock_engine` gets flat per-key map slots inside trait impls (zero `Store` struct/map
//!   interning churn) and subfield-granular `Fields` bitmasks for invariant skipping.
//! - `spock_gpu` discovers `TotalMap` fields inside trait impls, avoids `>32`-bit nested struct
//!   rejections, and packs tighter bit layouts.
//! - `spock_smt` discovers `total_map_candidates` inside trait impls, prunes VCs per subfield,
//!   and keeps trait-refactored relational specs in the microsecond in-process EPR prover.

use std::collections::{HashMap, HashSet};

use crate::{
    ActionId, Domain, Expr, ExprKind, Field, FnId, Local, LocalId, PathStep, Pattern, Program,
    Span, Step, Ty, Type, TypeDefKind, TypeId, Value,
};

/// Maximum flattened `State` fields so `spock_engine`'s 64-bit `Fields` mask stays exact.
const MAX_FLAT_FIELDS: usize = 64;
/// Maximum step nodes allowed when inlining one trait `Step::Bind` into a caller.
const MAX_INLINE_BIND_NODES: usize = 8_192;
/// Maximum total step nodes in one action body after inlining.
const MAX_ACTION_NODES: usize = 32_768;
/// Maximum expression nodes when inlining one non-recursive trait `ExprKind::Call`.
const MAX_INLINE_CALL_NODES: usize = 4_096;

/// How one original `State` field maps into the flattened `State` struct.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FieldMap {
    /// Original field maps 1:1 to flat field index `flat_idx`.
    Leaf { flat_idx: u32 },
    /// Original field was struct `type_id` whose fields map recursively.
    Struct { type_id: TypeId, fields: Vec<FieldMap> },
}

/// Mapping from a flattened `State` back to the original `State` struct shape, used when
/// decoding counterexample traces, witnesses, CTIs, and TypeOK violation labels.
#[derive(Clone, Debug)]
pub struct UnflattenPlan {
    pub orig_state: TypeId,
    pub orig_state_name: String,
    pub orig_field_names: Vec<String>,
    pub orig_field_type_names: Vec<String>,
    pub fields: Vec<FieldMap>,
    /// For each flat field index, the original top-level `State` field index it came from.
    pub flat_to_orig_field: Vec<usize>,
    /// Original flat field names (e.g. `db$inner$rows`) for mapping TypeOK violation strings back.
    pub flat_field_names: Vec<String>,
}

impl UnflattenPlan {
    /// Reconstructs the original nested `State` field values from a flattened state's field values.
    pub fn unflatten_fields(&self, flat: &[Value]) -> Vec<Value> {
        self.fields.iter().map(|fm| unflatten_one(fm, flat)).collect()
    }

    /// Maps a `TypeChecks` violation name like `"State.store$primary: Map<...>"` back to the
    /// original top-level field's violation label `"State.store: ReplicatedKv"` when applicable.
    pub fn remap_type_violation(&self, name: &str) -> String {
        let prefix = format!("{}.", self.orig_state_name);
        let Some(rest) = name.strip_prefix(&prefix) else {
            return name.to_owned();
        };
        let Some((fname, _)) = rest.split_once(':') else {
            return name.to_owned();
        };
        let Some(flat_idx) = self.flat_field_names.iter().position(|n| n == fname) else {
            return name.to_owned();
        };
        let orig_idx = self.flat_to_orig_field[flat_idx];
        if matches!(self.fields[orig_idx], FieldMap::Leaf { .. }) {
            return name.to_owned();
        }
        format!(
            "{}.{}: {}",
            self.orig_state_name,
            self.orig_field_names[orig_idx],
            self.orig_field_type_names[orig_idx]
        )
    }
}

fn unflatten_one(fm: &FieldMap, flat: &[Value]) -> Value {
    match fm {
        FieldMap::Leaf { flat_idx } => flat[*flat_idx as usize].clone(),
        FieldMap::Struct { type_id, fields } => {
            Value::Struct(*type_id, fields.iter().map(|f| unflatten_one(f, flat)).collect())
        }
    }
}

/// Output of [`flatten_opaque_fields`].
#[derive(Clone, Debug)]
pub struct FlattenedProgram {
    pub program: Program,
    pub unflatten: UnflattenPlan,
}

/// Flattens eligible linear opaque `any Trait` struct fields of `State` into top-level fields,
/// inlines trait method calls on those structs, and beta-reduces struct/tuple/match overhead.
///
/// Returns `None` if the program has no flattenable opaque trait fields or exceeds safety caps.
pub fn flatten_opaque_fields(program: &Program) -> Option<FlattenedProgram> {
    if program.opaque_fields.is_empty() {
        return None;
    }
    if program.state.index() >= program.types.len() {
        return None;
    }
    let TypeDefKind::Struct(orig_fields) = &program.def(program.state).kind else {
        return None;
    };
    if orig_fields.is_empty() {
        return None;
    }
    // Conservative guard: skip if `State` itself is enumerated as a finite domain type or
    // destructured with a struct pattern (whose positional subpattern count matches the unflattened
    // `State` fields).
    if state_used_as_domain_type(program) || state_pattern_matched(program) {
        return None;
    }

    let opaque_map: HashMap<u32, u32> = program.opaque_fields.iter().copied().collect();

    // Plan recursive flattening of opaque struct fields.
    let mut flat_fields: Vec<Field> = Vec::new();
    let mut flat_opaque: Vec<(u32, u32)> = Vec::new();
    let mut flat_to_orig_field: Vec<usize> = Vec::new();
    let mut field_maps: Vec<FieldMap> = Vec::with_capacity(orig_fields.len());
    let mut flattened_structs: HashSet<TypeId> = HashSet::new();
    let mut any_flattened = false;

    for (orig_idx, field) in orig_fields.iter().enumerate() {
        if let Some(&trait_idx) = opaque_map.get(&(orig_idx as u32)) {
            let mut open = vec![program.state];
            if let Some(fm) = plan_struct_flatten(
                program,
                &field.name,
                field.ty,
                trait_idx,
                orig_idx,
                &mut open,
                &mut flat_fields,
                &mut flat_opaque,
                &mut flat_to_orig_field,
                &mut flattened_structs,
            ) {
                any_flattened = true;
                field_maps.push(fm);
                continue;
            }
        }
        let flat_idx = flat_fields.len() as u32;
        flat_fields.push(field.clone());
        flat_to_orig_field.push(orig_idx);
        if let Some(&trait_idx) = opaque_map.get(&(orig_idx as u32)) {
            flat_opaque.push((flat_idx, trait_idx));
        }
        field_maps.push(FieldMap::Leaf { flat_idx });
    }

    if !any_flattened || flat_fields.len() > MAX_FLAT_FIELDS {
        return None;
    }

    let orig_state_name = program.def(program.state).name.clone();
    let orig_field_names: Vec<String> = orig_fields.iter().map(|f| f.name.clone()).collect();
    let orig_field_type_names: Vec<String> =
        orig_fields.iter().map(|f| type_display_name(program, f.ty)).collect();
    let flat_field_names: Vec<String> = flat_fields.iter().map(|f| f.name.clone()).collect();

    let unflatten = UnflattenPlan {
        orig_state: program.state,
        orig_state_name,
        orig_field_names,
        orig_field_type_names,
        fields: field_maps,
        flat_to_orig_field,
        flat_field_names,
    };

    let mut out = program.clone();

    // 1. Replace `State`'s struct fields and `opaque_fields` metadata.
    out.types[out.state.index()].kind = TypeDefKind::Struct(flat_fields);
    out.opaque_fields = flat_opaque;

    // 2. Rewrite every `State` field access / struct literal / struct update across all bodies.
    rewrite_state_accesses(&mut out, &unflatten);

    // 3. Inline non-recursive trait calls (`ExprKind::Call`) and non-tail trait `Step::Bind`s
    //    operating on flattened structs, then beta-reduce struct/tuple/update/match projections.
    inline_and_reduce(&mut out, &flattened_structs);

    // Recompute `total_actions` after inlining/simplification.
    out.total_actions = out.compute_total_actions();

    // Defensive check: never return an invalid IR program.
    if out.validate().is_err() {
        return None;
    }

    Some(FlattenedProgram { program: out, unflatten })
}

fn type_display_name(program: &Program, ty: Ty) -> String {
    match program.ty(ty) {
        Type::Def(id) => program.def(*id).name.clone(),
        Type::Bool => "Bool".into(),
        Type::Int => "Int".into(),
        Type::Nat => "Nat".into(),
        _ => format!("{:?}", program.ty(ty)),
    }
}

fn state_used_as_domain_type(program: &Program) -> bool {
    let state_id = program.state;
    let mentions_state = |ty: Ty| {
        let mut stack = vec![ty];
        let mut seen = HashSet::new();
        while let Some(t) = stack.pop() {
            if !seen.insert(t) {
                continue;
            }
            match program.ty(t) {
                Type::Def(id) if *id == state_id => return true,
                Type::Def(id) => match &program.def(*id).kind {
                    TypeDefKind::Struct(fs) => stack.extend(fs.iter().map(|f| f.ty)),
                    TypeDefKind::Variant(cs) => {
                        stack.extend(cs.iter().flat_map(|c| c.fields.iter().map(|f| f.ty)));
                    }
                    TypeDefKind::Atoms(_) | TypeDefKind::Abstract => {}
                },
                Type::Set(a) | Type::Seq(a) => stack.push(*a),
                Type::Map(k, v) => {
                    stack.push(*k);
                    stack.push(*v);
                }
                Type::Tuple(ts) => stack.extend(ts.iter().copied()),
                Type::Bool
                | Type::Int
                | Type::Nat
                | Type::Range { .. }
                | Type::BitVec(_)
                | Type::Float(_)
                | Type::Rational
                | Type::Char
                | Type::String => {}
            }
        }
        false
    };
    let mut found = false;
    {
        let mut check_expr = |e: &Expr| match &e.kind {
            ExprKind::Quant { binders, .. } | ExprKind::SetOf { binders, .. } => {
                for (_, d) in binders {
                    if let Domain::Type(ty) = d
                        && mentions_state(*ty)
                    {
                        found = true;
                    }
                }
            }
            ExprKind::Choose { domain, .. } | ExprKind::MapOf { domain, .. } => {
                if let Domain::Type(ty) = domain.as_ref()
                    && mentions_state(*ty)
                {
                    found = true;
                }
            }
            _ => {}
        };
        for c in &program.consts {
            if let Some(v) = &c.value {
                v.visit(&mut check_expr);
            }
        }
        for f in &program.fns {
            f.body.visit(&mut check_expr);
        }
        for a in &program.actions {
            a.body.visit(&mut check_expr, &mut |_| {});
        }
    }
    for a in &program.actions {
        for s in a.body.nodes() {
            if let Step::OneOf { domain: Domain::Type(ty), .. }
            | Step::Random { domain: Domain::Type(ty), .. } = s
                && mentions_state(*ty)
            {
                found = true;
            }
        }
    }
    found
}

#[allow(clippy::too_many_arguments)]
fn plan_struct_flatten(
    program: &Program,
    prefix: &str,
    ty: Ty,
    trait_idx: u32,
    orig_idx: usize,
    open: &mut Vec<TypeId>,
    flat_fields: &mut Vec<Field>,
    flat_opaque: &mut Vec<(u32, u32)>,
    flat_to_orig_field: &mut Vec<usize>,
    flattened_structs: &mut HashSet<TypeId>,
) -> Option<FieldMap> {
    let Type::Def(struct_id) = *program.ty(ty) else {
        return None;
    };
    if open.contains(&struct_id) {
        return None;
    }
    let TypeDefKind::Struct(subfields) = &program.def(struct_id).kind else {
        return None;
    };
    if subfields.is_empty() {
        return None;
    }
    open.push(struct_id);
    flattened_structs.insert(struct_id);
    let mut sub_maps = Vec::with_capacity(subfields.len());
    for sf in subfields {
        let name = format!("{prefix}${}", sf.name);
        if let Some(nested) = plan_struct_flatten(
            program,
            &name,
            sf.ty,
            trait_idx,
            orig_idx,
            open,
            flat_fields,
            flat_opaque,
            flat_to_orig_field,
            flattened_structs,
        ) {
            sub_maps.push(nested);
        } else {
            let flat_idx = flat_fields.len() as u32;
            flat_fields.push(Field { name, ty: sf.ty, span: sf.span });
            flat_opaque.push((flat_idx, trait_idx));
            flat_to_orig_field.push(orig_idx);
            sub_maps.push(FieldMap::Leaf { flat_idx });
        }
    }
    open.pop();
    Some(FieldMap::Struct { type_id: struct_id, fields: sub_maps })
}

/// Rewrites every expression and step in `program` so `State` reads/writes/updates use the
/// flattened `State` layout.
fn rewrite_state_accesses(program: &mut Program, plan: &UnflattenPlan) {
    let state_id = program.state;
    let state_ty = program.intern(Type::Def(state_id));
    let tys = program.tys.clone();
    let types = program.types.clone();

    let ctx = StateRewriteCtx { state_id, state_ty, tys: &tys, types: &types, plan };

    for c in &mut program.consts {
        if let Some(mut v) = c.value.take() {
            v = ctx.expr(v, &mut c.locals);
            c.value = Some(v);
        }
    }
    for f in &mut program.fns {
        let body = std::mem::replace(&mut f.body, dummy_expr());
        f.body = ctx.expr(body, &mut f.locals);
    }
    for a in &mut program.actions {
        let body = std::mem::replace(&mut a.body, Step::Stop);
        a.body = ctx.step(body, &mut a.locals);
    }
    for prop in &mut program.model.properties {
        ctx.temporal(&mut prop.formula, &mut prop.locals);
    }
    for fair in &mut program.model.fairness {
        for (_, d) in &mut fair.binders {
            ctx.domain(d, &mut fair.locals);
        }
        for arg in &mut fair.args {
            let e = std::mem::replace(arg, dummy_expr());
            *arg = ctx.expr(e, &mut fair.locals);
        }
    }
}

struct StateRewriteCtx<'a> {
    state_id: TypeId,
    state_ty: Ty,
    tys: &'a [Type],
    types: &'a [crate::TypeDef],
    plan: &'a UnflattenPlan,
}

impl<'a> StateRewriteCtx<'a> {
    fn ty_of_def(&self, id: TypeId) -> Ty {
        self.tys
            .iter()
            .position(|t| *t == Type::Def(id))
            .map(|i| Ty(i as u32))
            .expect("def type exists in Program::tys")
    }

    fn field_ty_of_struct(&self, id: TypeId, fidx: u32) -> Ty {
        let TypeDefKind::Struct(fs) = &self.types[id.index()].kind else {
            panic!("expected struct");
        };
        fs[fidx as usize].ty
    }

    fn alloc_local(&self, locals: &mut Vec<Local>, name: &str, ty: Ty, span: Span) -> LocalId {
        let id = LocalId(locals.len() as u32);
        locals.push(Local { name: name.to_owned(), ty, span });
        id
    }

    fn reconstruct_from_state(&self, fm: &FieldMap, base_local: LocalId, span: Span) -> Expr {
        match fm {
            FieldMap::Leaf { flat_idx } => {
                let fty = self.field_ty_of_struct(self.state_id, *flat_idx);
                Expr {
                    kind: ExprKind::Field(
                        Box::new(Expr {
                            kind: ExprKind::Local(base_local),
                            ty: self.state_ty,
                            span,
                        }),
                        *flat_idx,
                    ),
                    ty: fty,
                    span,
                }
            }
            FieldMap::Struct { type_id, fields } => {
                let args = fields
                    .iter()
                    .map(|sf| self.reconstruct_from_state(sf, base_local, span))
                    .collect();
                Expr { kind: ExprKind::Struct(*type_id, args), ty: self.ty_of_def(*type_id), span }
            }
        }
    }

    fn project_leaves(&self, fm: &FieldMap, base: Expr, span: Span, out: &mut Vec<Expr>) {
        match fm {
            FieldMap::Leaf { .. } => out.push(base),
            FieldMap::Struct { type_id, fields } => {
                for (i, sf) in fields.iter().enumerate() {
                    let fty = self.field_ty_of_struct(*type_id, i as u32);
                    let proj = Expr {
                        kind: ExprKind::Field(Box::new(base.clone()), i as u32),
                        ty: fty,
                        span,
                    };
                    self.project_leaves(sf, proj, span, out);
                }
            }
        }
    }

    fn emit_leaf_updates(
        &self,
        fm: &FieldMap,
        val: Expr,
        span: Span,
        out: &mut Vec<(Vec<PathStep>, Expr)>,
    ) {
        match fm {
            FieldMap::Leaf { flat_idx } => {
                out.push((vec![PathStep::Field(*flat_idx)], val));
            }
            FieldMap::Struct { type_id, fields } => {
                for (i, sf) in fields.iter().enumerate() {
                    let fty = self.field_ty_of_struct(*type_id, i as u32);
                    let proj = Expr {
                        kind: ExprKind::Field(Box::new(val.clone()), i as u32),
                        ty: fty,
                        span,
                    };
                    self.emit_leaf_updates(sf, proj, span, out);
                }
            }
        }
    }

    fn domain(&self, d: &mut Domain, locals: &mut Vec<Local>) {
        if let Domain::Set(e) = d {
            let old = std::mem::replace(e, dummy_expr());
            *e = self.expr(old, locals);
        }
    }

    fn temporal(&self, t: &mut crate::Temporal, locals: &mut Vec<Local>) {
        use crate::Temporal as T;
        match t {
            T::State(_, args) | T::Step(_, args) => {
                for a in args {
                    let old = std::mem::replace(a, dummy_expr());
                    *a = self.expr(old, locals);
                }
            }
            T::Not(a) | T::Always(a) | T::Eventually(a) => self.temporal(a, locals),
            T::And(xs) | T::Or(xs) => xs.iter_mut().for_each(|x| self.temporal(x, locals)),
            T::Implies(a, b) | T::LeadsTo(a, b) => {
                self.temporal(a, locals);
                self.temporal(b, locals);
            }
            T::All(_, d, a) | T::Any(_, d, a) => {
                self.domain(d, locals);
                self.temporal(a, locals);
            }
            T::Branch(_) | T::Past(_) | T::Probability(_, _) => {}
        }
    }

    fn step(&self, step: Step, locals: &mut Vec<Local>) -> Step {
        match step {
            Step::Yield(e) => Step::Yield(self.expr(e, locals)),
            Step::Stop => Step::Stop,
            Step::Let { local, value, then } => Step::Let {
                local,
                value: self.expr(value, locals),
                then: Box::new(self.step(*then, locals)),
            },
            Step::OneOf { local, mut domain, then } => {
                self.domain(&mut domain, locals);
                Step::OneOf { local, domain, then: Box::new(self.step(*then, locals)) }
            }
            Step::Random { local, mut domain, outcome } => {
                self.domain(&mut domain, locals);
                Step::Random { local, domain, outcome: self.expr(outcome, locals) }
            }
            Step::Any(bs) => Step::Any(bs.into_iter().map(|b| self.step(b, locals)).collect()),
            Step::If { cond, then, otherwise } => Step::If {
                cond: self.expr(cond, locals),
                then: Box::new(self.step(*then, locals)),
                otherwise: Box::new(self.step(*otherwise, locals)),
            },
            Step::Match { scrutinee, arms } => Step::Match {
                scrutinee: self.expr(scrutinee, locals),
                arms: arms.into_iter().map(|(p, b)| (p, self.step(b, locals))).collect(),
            },
            Step::Bind { local, action, args, then } => Step::Bind {
                local,
                action,
                args: args.into_iter().map(|a| self.expr(a, locals)).collect(),
                then: Box::new(self.step(*then, locals)),
            },
        }
    }

    fn expr(&self, e: Expr, locals: &mut Vec<Local>) -> Expr {
        let ty = e.ty;
        let span = e.span;
        match e.kind {
            ExprKind::Field(base, fidx) => {
                let base = self.expr(*base, locals);
                if base.ty == self.state_ty {
                    let fm = &self.plan.fields[fidx as usize];
                    match fm {
                        FieldMap::Leaf { flat_idx } => {
                            Expr { kind: ExprKind::Field(Box::new(base), *flat_idx), ty, span }
                        }
                        FieldMap::Struct { .. } => {
                            if let ExprKind::Local(lid) = base.kind {
                                self.reconstruct_from_state(fm, lid, span)
                            } else {
                                let tmp = self.alloc_local(locals, "$sroa_s", self.state_ty, span);
                                let body = self.reconstruct_from_state(fm, tmp, span);
                                Expr {
                                    kind: ExprKind::Let {
                                        local: tmp,
                                        value: Box::new(base),
                                        body: Box::new(body),
                                    },
                                    ty,
                                    span,
                                }
                            }
                        }
                    }
                } else {
                    Expr { kind: ExprKind::Field(Box::new(base), fidx), ty, span }
                }
            }
            ExprKind::Struct(tid, args) => {
                let args: Vec<Expr> = args.into_iter().map(|a| self.expr(a, locals)).collect();
                if tid != self.state_id {
                    return Expr { kind: ExprKind::Struct(tid, args), ty, span };
                }
                // Bind every expanded (and subsequent) argument in order if needed so evaluation
                // order & errors stay exact.
                let mut lets: Vec<(LocalId, Expr)> = Vec::new();
                let mut flat_args: Vec<Expr> = Vec::new();
                for (arg, fm) in args.into_iter().zip(&self.plan.fields) {
                    match fm {
                        FieldMap::Leaf { .. } => {
                            if lets.is_empty() || matches!(arg.kind, ExprKind::Local(_)) {
                                flat_args.push(arg);
                            } else {
                                let tmp = self.alloc_local(locals, "$sroa_a", arg.ty, arg.span);
                                let aty = arg.ty;
                                let aspan = arg.span;
                                lets.push((tmp, arg));
                                flat_args.push(Expr {
                                    kind: ExprKind::Local(tmp),
                                    ty: aty,
                                    span: aspan,
                                });
                            }
                        }
                        FieldMap::Struct { .. } => {
                            let val_ref = if matches!(arg.kind, ExprKind::Local(_)) {
                                arg
                            } else {
                                let tmp = self.alloc_local(locals, "$sroa_f", arg.ty, arg.span);
                                let aty = arg.ty;
                                let aspan = arg.span;
                                lets.push((tmp, arg));
                                Expr { kind: ExprKind::Local(tmp), ty: aty, span: aspan }
                            };
                            self.project_leaves(fm, val_ref, span, &mut flat_args);
                        }
                    }
                }
                let mut res = Expr { kind: ExprKind::Struct(self.state_id, flat_args), ty, span };
                for (lid, val) in lets.into_iter().rev() {
                    res = Expr {
                        kind: ExprKind::Let {
                            local: lid,
                            value: Box::new(val),
                            body: Box::new(res),
                        },
                        ty,
                        span,
                    };
                }
                res
            }
            ExprKind::Update { base, updates } => {
                let base = self.expr(*base, locals);
                let updates: Vec<(Vec<PathStep>, Expr)> = updates
                    .into_iter()
                    .map(|(path, val)| {
                        let path = path
                            .into_iter()
                            .map(|ps| match ps {
                                PathStep::Index(ix) => PathStep::Index(self.expr(ix, locals)),
                                other => other,
                            })
                            .collect();
                        (path, self.expr(val, locals))
                    })
                    .collect();
                if base.ty != self.state_ty {
                    return Expr {
                        kind: ExprKind::Update { base: Box::new(base), updates },
                        ty,
                        span,
                    };
                }
                let mut lets: Vec<(LocalId, Expr)> = Vec::new();
                let mut new_updates: Vec<(Vec<PathStep>, Expr)> = Vec::new();
                for (path, val) in updates {
                    let Some(&PathStep::Field(fidx)) = path.first() else {
                        new_updates.push((path, val));
                        continue;
                    };
                    let mut cur_fm = &self.plan.fields[fidx as usize];
                    let mut consumed = 1usize;
                    while consumed < path.len() {
                        let PathStep::Field(sub) = path[consumed] else { break };
                        let FieldMap::Struct { fields, .. } = cur_fm else { break };
                        cur_fm = &fields[sub as usize];
                        consumed += 1;
                    }
                    let rest = &path[consumed..];
                    match cur_fm {
                        FieldMap::Leaf { flat_idx } => {
                            let mut np = Vec::with_capacity(1 + rest.len());
                            np.push(PathStep::Field(*flat_idx));
                            np.extend_from_slice(rest);
                            if lets.is_empty() || matches!(val.kind, ExprKind::Local(_)) {
                                new_updates.push((np, val));
                            } else {
                                let tmp = self.alloc_local(locals, "$sroa_u", val.ty, val.span);
                                let vty = val.ty;
                                let vspan = val.span;
                                lets.push((tmp, val));
                                new_updates.push((
                                    np,
                                    Expr { kind: ExprKind::Local(tmp), ty: vty, span: vspan },
                                ));
                            }
                        }
                        FieldMap::Struct { .. } => {
                            debug_assert!(rest.is_empty(), "non-field path on flattened struct");
                            let val_ref = if matches!(val.kind, ExprKind::Local(_)) {
                                val
                            } else {
                                let tmp = self.alloc_local(locals, "$sroa_u", val.ty, val.span);
                                let vty = val.ty;
                                let vspan = val.span;
                                lets.push((tmp, val));
                                Expr { kind: ExprKind::Local(tmp), ty: vty, span: vspan }
                            };
                            self.emit_leaf_updates(cur_fm, val_ref, span, &mut new_updates);
                        }
                    }
                }
                let mut res = Expr {
                    kind: ExprKind::Update { base: Box::new(base), updates: new_updates },
                    ty,
                    span,
                };
                for (lid, val) in lets.into_iter().rev() {
                    res = Expr {
                        kind: ExprKind::Let {
                            local: lid,
                            value: Box::new(val),
                            body: Box::new(res),
                        },
                        ty,
                        span,
                    };
                }
                res
            }
            ExprKind::Component(a, i) => {
                Expr { kind: ExprKind::Component(Box::new(self.expr(*a, locals)), i), ty, span }
            }
            ExprKind::Index(a, b) => Expr {
                kind: ExprKind::Index(
                    Box::new(self.expr(*a, locals)),
                    Box::new(self.expr(*b, locals)),
                ),
                ty,
                span,
            },
            ExprKind::Unary(op, a) => {
                Expr { kind: ExprKind::Unary(op, Box::new(self.expr(*a, locals))), ty, span }
            }
            ExprKind::Binary(op, a, b) => Expr {
                kind: ExprKind::Binary(
                    op,
                    Box::new(self.expr(*a, locals)),
                    Box::new(self.expr(*b, locals)),
                ),
                ty,
                span,
            },
            ExprKind::Builtin(b, args) => Expr {
                kind: ExprKind::Builtin(
                    b,
                    args.into_iter().map(|a| self.expr(a, locals)).collect(),
                ),
                ty,
                span,
            },
            ExprKind::Call(fid, args) => Expr {
                kind: ExprKind::Call(fid, args.into_iter().map(|a| self.expr(a, locals)).collect()),
                ty,
                span,
            },
            ExprKind::If { cond, then, otherwise } => Expr {
                kind: ExprKind::If {
                    cond: Box::new(self.expr(*cond, locals)),
                    then: Box::new(self.expr(*then, locals)),
                    otherwise: Box::new(self.expr(*otherwise, locals)),
                },
                ty,
                span,
            },
            ExprKind::Match { scrutinee, arms } => Expr {
                kind: ExprKind::Match {
                    scrutinee: Box::new(self.expr(*scrutinee, locals)),
                    arms: arms.into_iter().map(|(p, b)| (p, self.expr(b, locals))).collect(),
                },
                ty,
                span,
            },
            ExprKind::Let { local, value, body } => Expr {
                kind: ExprKind::Let {
                    local,
                    value: Box::new(self.expr(*value, locals)),
                    body: Box::new(self.expr(*body, locals)),
                },
                ty,
                span,
            },
            ExprKind::Ctor(tid, c, args) => Expr {
                kind: ExprKind::Ctor(
                    tid,
                    c,
                    args.into_iter().map(|a| self.expr(a, locals)).collect(),
                ),
                ty,
                span,
            },
            ExprKind::Tuple(args) => Expr {
                kind: ExprKind::Tuple(args.into_iter().map(|a| self.expr(a, locals)).collect()),
                ty,
                span,
            },
            ExprKind::Set(args) => Expr {
                kind: ExprKind::Set(args.into_iter().map(|a| self.expr(a, locals)).collect()),
                ty,
                span,
            },
            ExprKind::Seq(args) => Expr {
                kind: ExprKind::Seq(args.into_iter().map(|a| self.expr(a, locals)).collect()),
                ty,
                span,
            },
            ExprKind::Map(pairs) => Expr {
                kind: ExprKind::Map(
                    pairs
                        .into_iter()
                        .map(|(k, v)| (self.expr(k, locals), self.expr(v, locals)))
                        .collect(),
                ),
                ty,
                span,
            },
            ExprKind::Quant { exists, mut binders, body } => {
                for (_, d) in &mut binders {
                    self.domain(d, locals);
                }
                Expr {
                    kind: ExprKind::Quant {
                        exists,
                        binders,
                        body: Box::new(self.expr(*body, locals)),
                    },
                    ty,
                    span,
                }
            }
            ExprKind::Choose { local, mut domain, body } => {
                self.domain(&mut domain, locals);
                Expr {
                    kind: ExprKind::Choose {
                        local,
                        domain,
                        body: Box::new(self.expr(*body, locals)),
                    },
                    ty,
                    span,
                }
            }
            ExprKind::SetOf { mut binders, filter, value } => {
                for (_, d) in &mut binders {
                    self.domain(d, locals);
                }
                Expr {
                    kind: ExprKind::SetOf {
                        binders,
                        filter: filter.map(|f| Box::new(self.expr(*f, locals))),
                        value: Box::new(self.expr(*value, locals)),
                    },
                    ty,
                    span,
                }
            }
            ExprKind::MapOf { local, mut domain, value } => {
                self.domain(&mut domain, locals);
                Expr {
                    kind: ExprKind::MapOf {
                        local,
                        domain,
                        value: Box::new(self.expr(*value, locals)),
                    },
                    ty,
                    span,
                }
            }
            ExprKind::Enabled(aid, args) => Expr {
                kind: ExprKind::Enabled(
                    aid,
                    args.into_iter().map(|a| self.expr(a, locals)).collect(),
                ),
                ty,
                span,
            },
            ExprKind::Bool(_)
            | ExprKind::Int(_)
            | ExprKind::BitVec(_)
            | ExprKind::Float(_)
            | ExprKind::Rational(_)
            | ExprKind::Char(_)
            | ExprKind::Str(_)
            | ExprKind::Atom(..)
            | ExprKind::Const(_)
            | ExprKind::Local(_) => Expr { kind: e.kind, ty, span },
        }
    }
}

/// Inlines non-recursive trait calls and non-tail trait `Step::Bind`s that touch any struct in
/// `flattened_structs`, then scalar-replaces and beta-reduces all aggregate projections and
/// constant matches so flattened trait structs vanish from the IR.
fn inline_and_reduce(program: &mut Program, flattened_structs: &HashSet<TypeId>) {
    let ty_touches_flat = |p: &Program, ty: Ty| -> bool {
        let mut stack = vec![ty];
        let mut seen = HashSet::new();
        while let Some(t) = stack.pop() {
            if !seen.insert(t) {
                continue;
            }
            match p.ty(t) {
                Type::Def(id) if flattened_structs.contains(id) => return true,
                Type::Tuple(ts) => stack.extend(ts.iter().copied()),
                _ => {}
            }
        }
        false
    };

    let inline_fns: HashSet<FnId> = program
        .fns
        .iter()
        .enumerate()
        .filter(|(_, f)| {
            !f.recursive
                && (ty_touches_flat(program, f.ret)
                    || f.locals[..f.params as usize].iter().any(|l| ty_touches_flat(program, l.ty)))
        })
        .map(|(i, _)| FnId(i as u32))
        .collect();

    let inline_actions: HashSet<ActionId> = program
        .actions
        .iter()
        .enumerate()
        .filter(|(i, a)| {
            let aid = ActionId(*i as u32);
            aid != program.model.init
                && aid != program.model.next
                && (a.locals[..a.params as usize].iter().any(|l| ty_touches_flat(program, l.ty))
                    || step_yield_touches_flat(program, &a.body, flattened_structs))
        })
        .map(|(i, _)| ActionId(i as u32))
        .collect();

    // Pass A: inline trait `ExprKind::Call` in all functions and actions (iterate to fixpoint
    // for nested wrapper impls like `FlakyDb::get` -> `MemDb::get`).
    for _ in 0..8 {
        let fns_snap = program.fns.clone();
        let mut changed = false;
        for f in &mut program.fns {
            let body = std::mem::replace(&mut f.body, dummy_expr());
            let (new_body, c) = inline_calls_expr(body, &mut f.locals, &fns_snap, &inline_fns);
            f.body = new_body;
            changed |= c;
        }
        for a in &mut program.actions {
            let body = std::mem::replace(&mut a.body, Step::Stop);
            let (new_body, c) = inline_calls_step(body, &mut a.locals, &fns_snap, &inline_fns);
            a.body = new_body;
            changed |= c;
        }
        if !changed {
            break;
        }
    }

    // Pass B: inline non-tail trait `Step::Bind`s (iterate to fixpoint for wrappers like
    // `FlakyDb::put` -> `MemDb::put`).
    for _ in 0..8 {
        let acts_snap = program.actions.clone();
        let mut changed = false;
        for a in &mut program.actions {
            let body = std::mem::replace(&mut a.body, Step::Stop);
            let cur_nodes = count_step_nodes(&body);
            let mut budget = MAX_ACTION_NODES.saturating_sub(cur_nodes);
            let (new_body, c) =
                inline_binds_step(body, &mut a.locals, &acts_snap, &inline_actions, &mut budget);
            a.body = new_body;
            changed |= c;
        }
        if !changed {
            break;
        }
    }

    // Pass C: scalar-replace `Step::Let` / `ExprKind::Let` of flattened structs & tuples,
    // beta-reduce projections, fold constant `Match`/`If`, and drop identity `State` field writes.
    let state_id = program.state;
    let state_ty = program.intern(Type::Def(state_id));
    let tys = program.tys.clone();

    for f in &mut program.fns {
        for _ in 0..4 {
            let body = std::mem::replace(&mut f.body, dummy_expr());
            let mut red = Reducer { state_ty, tys: &tys, flattened_structs, locals: &mut f.locals };
            let mut env = RedEnv::default();
            f.body = red.expr(body, &mut env);
        }
    }
    for a in &mut program.actions {
        for _ in 0..4 {
            let body = std::mem::replace(&mut a.body, Step::Stop);
            let mut red = Reducer { state_ty, tys: &tys, flattened_structs, locals: &mut a.locals };
            let mut env = RedEnv::default();
            a.body = red.step(body, &mut env);
        }
    }
}

fn step_yield_touches_flat(
    program: &Program,
    step: &Step,
    flattened_structs: &HashSet<TypeId>,
) -> bool {
    for node in step.nodes() {
        if let Step::Yield(e) = node {
            let mut stack = vec![e.ty];
            while let Some(t) = stack.pop() {
                match program.ty(t) {
                    Type::Def(id) if flattened_structs.contains(id) => return true,
                    Type::Tuple(ts) => stack.extend(ts.iter().copied()),
                    _ => {}
                }
            }
        }
    }
    false
}

fn count_expr_nodes(e: &Expr) -> usize {
    let mut n = 0usize;
    e.visit(&mut |_| n += 1);
    n
}

fn count_step_nodes(s: &Step) -> usize {
    s.nodes().count()
}

fn count_step_yields(s: &Step) -> usize {
    s.nodes().filter(|n| matches!(n, Step::Yield(_))).count()
}

fn inline_calls_step(
    step: Step,
    locals: &mut Vec<Local>,
    fns: &[crate::Function],
    inline_fns: &HashSet<FnId>,
) -> (Step, bool) {
    let mut changed = false;
    let out = match step {
        Step::Yield(e) => {
            let (e, c) = inline_calls_expr(e, locals, fns, inline_fns);
            changed |= c;
            Step::Yield(e)
        }
        Step::Stop => Step::Stop,
        Step::Let { local, value, then } => {
            let (value, c1) = inline_calls_expr(value, locals, fns, inline_fns);
            let (then, c2) = inline_calls_step(*then, locals, fns, inline_fns);
            changed |= c1 | c2;
            Step::Let { local, value, then: Box::new(then) }
        }
        Step::OneOf { local, domain, then } => {
            let (domain, c1) = inline_calls_domain(domain, locals, fns, inline_fns);
            let (then, c2) = inline_calls_step(*then, locals, fns, inline_fns);
            changed |= c1 | c2;
            Step::OneOf { local, domain, then: Box::new(then) }
        }
        Step::Random { local, domain, outcome } => {
            let (domain, c1) = inline_calls_domain(domain, locals, fns, inline_fns);
            let (outcome, c2) = inline_calls_expr(outcome, locals, fns, inline_fns);
            changed |= c1 | c2;
            Step::Random { local, domain, outcome }
        }
        Step::Any(bs) => {
            let bs = bs
                .into_iter()
                .map(|b| {
                    let (b, c) = inline_calls_step(b, locals, fns, inline_fns);
                    changed |= c;
                    b
                })
                .collect();
            Step::Any(bs)
        }
        Step::If { cond, then, otherwise } => {
            let (cond, c1) = inline_calls_expr(cond, locals, fns, inline_fns);
            let (then, c2) = inline_calls_step(*then, locals, fns, inline_fns);
            let (otherwise, c3) = inline_calls_step(*otherwise, locals, fns, inline_fns);
            changed |= c1 | c2 | c3;
            Step::If { cond, then: Box::new(then), otherwise: Box::new(otherwise) }
        }
        Step::Match { scrutinee, arms } => {
            let (scrutinee, c1) = inline_calls_expr(scrutinee, locals, fns, inline_fns);
            changed |= c1;
            let arms = arms
                .into_iter()
                .map(|(p, b)| {
                    let (b, c) = inline_calls_step(b, locals, fns, inline_fns);
                    changed |= c;
                    (p, b)
                })
                .collect();
            Step::Match { scrutinee, arms }
        }
        Step::Bind { local, action, args, then } => {
            let args = args
                .into_iter()
                .map(|a| {
                    let (a, c) = inline_calls_expr(a, locals, fns, inline_fns);
                    changed |= c;
                    a
                })
                .collect();
            let (then, c2) = inline_calls_step(*then, locals, fns, inline_fns);
            changed |= c2;
            Step::Bind { local, action, args, then: Box::new(then) }
        }
    };
    (out, changed)
}

fn inline_calls_domain(
    d: Domain,
    locals: &mut Vec<Local>,
    fns: &[crate::Function],
    inline_fns: &HashSet<FnId>,
) -> (Domain, bool) {
    match d {
        Domain::Set(e) => {
            let (e, c) = inline_calls_expr(e, locals, fns, inline_fns);
            (Domain::Set(e), c)
        }
        Domain::Type(t) => (Domain::Type(t), false),
    }
}

fn inline_calls_expr(
    e: Expr,
    locals: &mut Vec<Local>,
    fns: &[crate::Function],
    inline_fns: &HashSet<FnId>,
) -> (Expr, bool) {
    let ty = e.ty;
    let span = e.span;
    let mut changed = false;
    let kind = match e.kind {
        ExprKind::Call(fid, args) => {
            let args: Vec<Expr> = args
                .into_iter()
                .map(|a| {
                    let (a, c) = inline_calls_expr(a, locals, fns, inline_fns);
                    changed |= c;
                    a
                })
                .collect();
            if inline_fns.contains(&fid)
                && count_expr_nodes(&fns[fid.index()].body) <= MAX_INLINE_CALL_NODES
            {
                let callee = &fns[fid.index()];
                let base = locals.len() as u32;
                for l in &callee.locals {
                    locals.push(l.clone());
                }
                let mut body = remap_expr_locals(callee.body.clone(), base);
                for (i, arg) in args.into_iter().enumerate().rev() {
                    body = Expr {
                        kind: ExprKind::Let {
                            local: LocalId(base + i as u32),
                            value: Box::new(arg),
                            body: Box::new(body),
                        },
                        ty,
                        span,
                    };
                }
                return (body, true);
            }
            ExprKind::Call(fid, args)
        }
        ExprKind::Field(a, i) => {
            let (a, c) = inline_calls_expr(*a, locals, fns, inline_fns);
            changed |= c;
            ExprKind::Field(Box::new(a), i)
        }
        ExprKind::Component(a, i) => {
            let (a, c) = inline_calls_expr(*a, locals, fns, inline_fns);
            changed |= c;
            ExprKind::Component(Box::new(a), i)
        }
        ExprKind::Index(a, b) => {
            let (a, c1) = inline_calls_expr(*a, locals, fns, inline_fns);
            let (b, c2) = inline_calls_expr(*b, locals, fns, inline_fns);
            changed |= c1 | c2;
            ExprKind::Index(Box::new(a), Box::new(b))
        }
        ExprKind::Unary(op, a) => {
            let (a, c) = inline_calls_expr(*a, locals, fns, inline_fns);
            changed |= c;
            ExprKind::Unary(op, Box::new(a))
        }
        ExprKind::Binary(op, a, b) => {
            let (a, c1) = inline_calls_expr(*a, locals, fns, inline_fns);
            let (b, c2) = inline_calls_expr(*b, locals, fns, inline_fns);
            changed |= c1 | c2;
            ExprKind::Binary(op, Box::new(a), Box::new(b))
        }
        ExprKind::Builtin(b, args) => {
            let args = args
                .into_iter()
                .map(|a| {
                    let (a, c) = inline_calls_expr(a, locals, fns, inline_fns);
                    changed |= c;
                    a
                })
                .collect();
            ExprKind::Builtin(b, args)
        }
        ExprKind::If { cond, then, otherwise } => {
            let (cond, c1) = inline_calls_expr(*cond, locals, fns, inline_fns);
            let (then, c2) = inline_calls_expr(*then, locals, fns, inline_fns);
            let (otherwise, c3) = inline_calls_expr(*otherwise, locals, fns, inline_fns);
            changed |= c1 | c2 | c3;
            ExprKind::If {
                cond: Box::new(cond),
                then: Box::new(then),
                otherwise: Box::new(otherwise),
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            let (scrutinee, c1) = inline_calls_expr(*scrutinee, locals, fns, inline_fns);
            changed |= c1;
            let arms = arms
                .into_iter()
                .map(|(p, b)| {
                    let (b, c) = inline_calls_expr(b, locals, fns, inline_fns);
                    changed |= c;
                    (p, b)
                })
                .collect();
            ExprKind::Match { scrutinee: Box::new(scrutinee), arms }
        }
        ExprKind::Let { local, value, body } => {
            let (value, c1) = inline_calls_expr(*value, locals, fns, inline_fns);
            let (body, c2) = inline_calls_expr(*body, locals, fns, inline_fns);
            changed |= c1 | c2;
            ExprKind::Let { local, value: Box::new(value), body: Box::new(body) }
        }
        ExprKind::Struct(tid, args) => {
            let args = args
                .into_iter()
                .map(|a| {
                    let (a, c) = inline_calls_expr(a, locals, fns, inline_fns);
                    changed |= c;
                    a
                })
                .collect();
            ExprKind::Struct(tid, args)
        }
        ExprKind::Ctor(tid, cidx, args) => {
            let args = args
                .into_iter()
                .map(|a| {
                    let (a, c) = inline_calls_expr(a, locals, fns, inline_fns);
                    changed |= c;
                    a
                })
                .collect();
            ExprKind::Ctor(tid, cidx, args)
        }
        ExprKind::Tuple(args) => {
            let args = args
                .into_iter()
                .map(|a| {
                    let (a, c) = inline_calls_expr(a, locals, fns, inline_fns);
                    changed |= c;
                    a
                })
                .collect();
            ExprKind::Tuple(args)
        }
        ExprKind::Set(args) => {
            let args = args
                .into_iter()
                .map(|a| {
                    let (a, c) = inline_calls_expr(a, locals, fns, inline_fns);
                    changed |= c;
                    a
                })
                .collect();
            ExprKind::Set(args)
        }
        ExprKind::Seq(args) => {
            let args = args
                .into_iter()
                .map(|a| {
                    let (a, c) = inline_calls_expr(a, locals, fns, inline_fns);
                    changed |= c;
                    a
                })
                .collect();
            ExprKind::Seq(args)
        }
        ExprKind::Map(pairs) => {
            let pairs = pairs
                .into_iter()
                .map(|(k, v)| {
                    let (k, c1) = inline_calls_expr(k, locals, fns, inline_fns);
                    let (v, c2) = inline_calls_expr(v, locals, fns, inline_fns);
                    changed |= c1 | c2;
                    (k, v)
                })
                .collect();
            ExprKind::Map(pairs)
        }
        ExprKind::Update { base, updates } => {
            let (base, c1) = inline_calls_expr(*base, locals, fns, inline_fns);
            changed |= c1;
            let updates = updates
                .into_iter()
                .map(|(path, val)| {
                    let path = path
                        .into_iter()
                        .map(|ps| match ps {
                            PathStep::Index(ix) => {
                                let (ix, c) = inline_calls_expr(ix, locals, fns, inline_fns);
                                changed |= c;
                                PathStep::Index(ix)
                            }
                            other => other,
                        })
                        .collect();
                    let (val, c) = inline_calls_expr(val, locals, fns, inline_fns);
                    changed |= c;
                    (path, val)
                })
                .collect();
            ExprKind::Update { base: Box::new(base), updates }
        }
        ExprKind::Quant { exists, binders, body } => {
            let binders = binders
                .into_iter()
                .map(|(l, d)| {
                    let (d, c) = inline_calls_domain(d, locals, fns, inline_fns);
                    changed |= c;
                    (l, d)
                })
                .collect();
            let (body, c) = inline_calls_expr(*body, locals, fns, inline_fns);
            changed |= c;
            ExprKind::Quant { exists, binders, body: Box::new(body) }
        }
        ExprKind::Choose { local, domain, body } => {
            let (domain, c1) = inline_calls_domain(*domain, locals, fns, inline_fns);
            let (body, c2) = inline_calls_expr(*body, locals, fns, inline_fns);
            changed |= c1 | c2;
            ExprKind::Choose { local, domain: Box::new(domain), body: Box::new(body) }
        }
        ExprKind::SetOf { binders, filter, value } => {
            let binders = binders
                .into_iter()
                .map(|(l, d)| {
                    let (d, c) = inline_calls_domain(d, locals, fns, inline_fns);
                    changed |= c;
                    (l, d)
                })
                .collect();
            let filter = filter.map(|f| {
                let (f, c) = inline_calls_expr(*f, locals, fns, inline_fns);
                changed |= c;
                Box::new(f)
            });
            let (value, c) = inline_calls_expr(*value, locals, fns, inline_fns);
            changed |= c;
            ExprKind::SetOf { binders, filter, value: Box::new(value) }
        }
        ExprKind::MapOf { local, domain, value } => {
            let (domain, c1) = inline_calls_domain(*domain, locals, fns, inline_fns);
            let (value, c2) = inline_calls_expr(*value, locals, fns, inline_fns);
            changed |= c1 | c2;
            ExprKind::MapOf { local, domain: Box::new(domain), value: Box::new(value) }
        }
        ExprKind::Enabled(aid, args) => {
            let args = args
                .into_iter()
                .map(|a| {
                    let (a, c) = inline_calls_expr(a, locals, fns, inline_fns);
                    changed |= c;
                    a
                })
                .collect();
            ExprKind::Enabled(aid, args)
        }
        other => other,
    };
    (Expr { kind, ty, span }, changed)
}

fn inline_binds_step(
    step: Step,
    locals: &mut Vec<Local>,
    acts: &[crate::Action],
    inline_actions: &HashSet<ActionId>,
    budget: &mut usize,
) -> (Step, bool) {
    let mut changed = false;
    let out = match step {
        Step::Bind { local, action, args, then } => {
            let (then, c_then) = inline_binds_step(*then, locals, acts, inline_actions, budget);
            changed |= c_then;
            if inline_actions.contains(&action) {
                let callee = &acts[action.index()];
                let callee_nodes = count_step_nodes(&callee.body);
                let yields = count_step_yields(&callee.body).max(1);
                let then_nodes = count_step_nodes(&then);
                let extra = callee_nodes + yields.saturating_sub(1) * then_nodes;
                if extra <= MAX_INLINE_BIND_NODES && extra <= *budget {
                    *budget -= extra;
                    let base = locals.len() as u32;
                    for l in &callee.locals {
                        locals.push(l.clone());
                    }
                    let remapped = remap_step_locals(callee.body.clone(), base);
                    let mut inlined = splice_step_yields(remapped, local, &then, locals);
                    for (i, arg) in args.into_iter().enumerate().rev() {
                        inlined = Step::Let {
                            local: LocalId(base + i as u32),
                            value: arg,
                            then: Box::new(inlined),
                        };
                    }
                    return (inlined, true);
                }
            }
            Step::Bind { local, action, args, then: Box::new(then) }
        }
        Step::Let { local, value, then } => {
            let (then, c) = inline_binds_step(*then, locals, acts, inline_actions, budget);
            changed |= c;
            Step::Let { local, value, then: Box::new(then) }
        }
        Step::OneOf { local, domain, then } => {
            let (then, c) = inline_binds_step(*then, locals, acts, inline_actions, budget);
            changed |= c;
            Step::OneOf { local, domain, then: Box::new(then) }
        }
        Step::Any(bs) => {
            let bs = bs
                .into_iter()
                .map(|b| {
                    let (b, c) = inline_binds_step(b, locals, acts, inline_actions, budget);
                    changed |= c;
                    b
                })
                .collect();
            Step::Any(bs)
        }
        Step::If { cond, then, otherwise } => {
            let (then, c1) = inline_binds_step(*then, locals, acts, inline_actions, budget);
            let (otherwise, c2) =
                inline_binds_step(*otherwise, locals, acts, inline_actions, budget);
            changed |= c1 | c2;
            Step::If { cond, then: Box::new(then), otherwise: Box::new(otherwise) }
        }
        Step::Match { scrutinee, arms } => {
            let arms = arms
                .into_iter()
                .map(|(p, b)| {
                    let (b, c) = inline_binds_step(b, locals, acts, inline_actions, budget);
                    changed |= c;
                    (p, b)
                })
                .collect();
            Step::Match { scrutinee, arms }
        }
        other => other,
    };
    (out, changed)
}

/// Replaces every `Step::Yield(expr)` in `step` with `Step::Let { local: fresh_bind, value: expr, then: fresh_copy_of_then }`.
fn splice_step_yields(
    step: Step,
    bind_local: LocalId,
    then_template: &Step,
    locals: &mut Vec<Local>,
) -> Step {
    match step {
        Step::Yield(e) => {
            // Freshen any locals bound inside `then_template` (including `bind_local`) so
            // multiple yield copies never alias locals.
            let mut remap: HashMap<LocalId, LocalId> = HashMap::new();
            let mut bound = Vec::new();
            bound.push(bind_local);
            collect_bound_locals_step(then_template, &mut bound);
            bound.sort_unstable();
            bound.dedup();
            for old in bound {
                let fresh = LocalId(locals.len() as u32);
                locals.push(locals[old.index()].clone());
                remap.insert(old, fresh);
            }
            let new_bind = remap[&bind_local];
            let new_then = remap_step_map(then_template.clone(), &remap);
            Step::Let { local: new_bind, value: e, then: Box::new(new_then) }
        }
        Step::Stop => Step::Stop,
        Step::Random { .. } => step,
        Step::Let { local, value, then } => Step::Let {
            local,
            value,
            then: Box::new(splice_step_yields(*then, bind_local, then_template, locals)),
        },
        Step::OneOf { local, domain, then } => Step::OneOf {
            local,
            domain,
            then: Box::new(splice_step_yields(*then, bind_local, then_template, locals)),
        },
        Step::Any(bs) => Step::Any(
            bs.into_iter()
                .map(|b| splice_step_yields(b, bind_local, then_template, locals))
                .collect(),
        ),
        Step::If { cond, then, otherwise } => Step::If {
            cond,
            then: Box::new(splice_step_yields(*then, bind_local, then_template, locals)),
            otherwise: Box::new(splice_step_yields(*otherwise, bind_local, then_template, locals)),
        },
        Step::Match { scrutinee, arms } => Step::Match {
            scrutinee,
            arms: arms
                .into_iter()
                .map(|(p, b)| (p, splice_step_yields(b, bind_local, then_template, locals)))
                .collect(),
        },
        Step::Bind { local, action, args, then } => Step::Bind {
            local,
            action,
            args,
            then: Box::new(splice_step_yields(*then, bind_local, then_template, locals)),
        },
    }
}

fn state_pattern_matched(program: &Program) -> bool {
    let state_id = program.state;
    fn pat_matches_state(p: &Pattern, state_id: TypeId) -> bool {
        match p {
            Pattern::Struct(id, _) if *id == state_id => true,
            Pattern::Struct(_, ps)
            | Pattern::Ctor(_, _, ps)
            | Pattern::Tuple(ps)
            | Pattern::Or(ps) => ps.iter().any(|q| pat_matches_state(q, state_id)),
            _ => false,
        }
    }
    fn expr_matches_state(e: &Expr, state_id: TypeId) -> bool {
        let mut found = false;
        e.visit(&mut |n| {
            if let ExprKind::Match { arms, .. } = &n.kind
                && arms.iter().any(|(p, _)| pat_matches_state(p, state_id))
            {
                found = true;
            }
        });
        found
    }
    if program
        .consts
        .iter()
        .any(|c| c.value.as_ref().is_some_and(|e| expr_matches_state(e, state_id)))
        || program.fns.iter().any(|f| expr_matches_state(&f.body, state_id))
    {
        return true;
    }
    for a in &program.actions {
        for node in a.body.nodes() {
            match node {
                Step::Match { scrutinee, arms } => {
                    if expr_matches_state(scrutinee, state_id)
                        || arms.iter().any(|(p, _)| pat_matches_state(p, state_id))
                    {
                        return true;
                    }
                }
                Step::Let { value, .. } | Step::Yield(value) | Step::If { cond: value, .. } => {
                    if expr_matches_state(value, state_id) {
                        return true;
                    }
                }
                Step::Bind { args, .. } => {
                    if args.iter().any(|arg| expr_matches_state(arg, state_id)) {
                        return true;
                    }
                }
                Step::OneOf { domain: Domain::Set(e), .. } => {
                    if expr_matches_state(e, state_id) {
                        return true;
                    }
                }
                Step::Random { domain, outcome, .. } => {
                    if matches!(domain, Domain::Set(e) if expr_matches_state(e, state_id))
                        || expr_matches_state(outcome, state_id)
                    {
                        return true;
                    }
                }
                Step::OneOf { .. } | Step::Stop | Step::Any(_) => {}
            }
        }
    }
    false
}

fn collect_bound_locals_step(step: &Step, out: &mut Vec<LocalId>) {
    for node in step.nodes() {
        match node {
            Step::Let { local, value, .. } => {
                out.push(*local);
                collect_bound_locals_expr(value, out);
            }
            Step::OneOf { local, domain, .. } => {
                out.push(*local);
                if let Domain::Set(e) = domain {
                    collect_bound_locals_expr(e, out);
                }
            }
            Step::Random { local, domain, outcome } => {
                out.push(*local);
                if let Domain::Set(e) = domain {
                    collect_bound_locals_expr(e, out);
                }
                collect_bound_locals_expr(outcome, out);
            }
            Step::Bind { local, args, .. } => {
                out.push(*local);
                args.iter().for_each(|a| collect_bound_locals_expr(a, out));
            }
            Step::Match { scrutinee, arms } => {
                collect_bound_locals_expr(scrutinee, out);
                for (p, _) in arms {
                    collect_bound_locals_pat(p, out);
                }
            }
            Step::If { cond, .. } => collect_bound_locals_expr(cond, out),
            Step::Yield(e) => collect_bound_locals_expr(e, out),
            Step::Stop | Step::Any(_) => {}
        }
    }
}

fn collect_bound_locals_expr(e: &Expr, out: &mut Vec<LocalId>) {
    e.visit(&mut |n| match &n.kind {
        ExprKind::Let { local, .. }
        | ExprKind::Choose { local, .. }
        | ExprKind::MapOf { local, .. } => out.push(*local),
        ExprKind::Quant { binders, .. } | ExprKind::SetOf { binders, .. } => {
            binders.iter().for_each(|(l, _)| out.push(*l));
        }
        ExprKind::Match { arms, .. } => {
            arms.iter().for_each(|(p, _)| collect_bound_locals_pat(p, out));
        }
        _ => {}
    });
}

fn collect_bound_locals_pat(p: &Pattern, out: &mut Vec<LocalId>) {
    match p {
        Pattern::Bind(l) => out.push(*l),
        Pattern::Ctor(_, _, ps) | Pattern::Struct(_, ps) | Pattern::Tuple(ps) | Pattern::Or(ps) => {
            ps.iter().for_each(|q| collect_bound_locals_pat(q, out));
        }
        Pattern::Wild
        | Pattern::Bool(_)
        | Pattern::Int(_)
        | Pattern::Atom(..)
        | Pattern::BitVec(_)
        | Pattern::Float(_)
        | Pattern::Rational(_)
        | Pattern::Char(_)
        | Pattern::Str(_) => {}
    }
}

fn remap_pat(p: Pattern, f: &impl Fn(LocalId) -> LocalId) -> Pattern {
    match p {
        Pattern::Bind(l) => Pattern::Bind(f(l)),
        Pattern::Ctor(t, c, ps) => {
            Pattern::Ctor(t, c, ps.into_iter().map(|q| remap_pat(q, f)).collect())
        }
        Pattern::Struct(id, ps) => {
            Pattern::Struct(id, ps.into_iter().map(|q| remap_pat(q, f)).collect())
        }
        Pattern::Tuple(ps) => Pattern::Tuple(ps.into_iter().map(|q| remap_pat(q, f)).collect()),
        Pattern::Or(ps) => Pattern::Or(ps.into_iter().map(|q| remap_pat(q, f)).collect()),
        other => other,
    }
}

fn remap_domain(d: Domain, f: &impl Fn(LocalId) -> LocalId) -> Domain {
    match d {
        Domain::Set(e) => Domain::Set(remap_expr_fn(e, f)),
        Domain::Type(t) => Domain::Type(t),
    }
}

fn remap_expr_fn(e: Expr, f: &impl Fn(LocalId) -> LocalId) -> Expr {
    let ty = e.ty;
    let span = e.span;
    let kind = match e.kind {
        ExprKind::Local(l) => ExprKind::Local(f(l)),
        ExprKind::Field(a, i) => ExprKind::Field(Box::new(remap_expr_fn(*a, f)), i),
        ExprKind::Component(a, i) => ExprKind::Component(Box::new(remap_expr_fn(*a, f)), i),
        ExprKind::Index(a, b) => {
            ExprKind::Index(Box::new(remap_expr_fn(*a, f)), Box::new(remap_expr_fn(*b, f)))
        }
        ExprKind::Unary(op, a) => ExprKind::Unary(op, Box::new(remap_expr_fn(*a, f))),
        ExprKind::Binary(op, a, b) => {
            ExprKind::Binary(op, Box::new(remap_expr_fn(*a, f)), Box::new(remap_expr_fn(*b, f)))
        }
        ExprKind::Builtin(b, xs) => {
            ExprKind::Builtin(b, xs.into_iter().map(|x| remap_expr_fn(x, f)).collect())
        }
        ExprKind::Call(fid, xs) => {
            ExprKind::Call(fid, xs.into_iter().map(|x| remap_expr_fn(x, f)).collect())
        }
        ExprKind::If { cond, then, otherwise } => ExprKind::If {
            cond: Box::new(remap_expr_fn(*cond, f)),
            then: Box::new(remap_expr_fn(*then, f)),
            otherwise: Box::new(remap_expr_fn(*otherwise, f)),
        },
        ExprKind::Match { scrutinee, arms } => ExprKind::Match {
            scrutinee: Box::new(remap_expr_fn(*scrutinee, f)),
            arms: arms.into_iter().map(|(p, b)| (remap_pat(p, f), remap_expr_fn(b, f))).collect(),
        },
        ExprKind::Let { local, value, body } => ExprKind::Let {
            local: f(local),
            value: Box::new(remap_expr_fn(*value, f)),
            body: Box::new(remap_expr_fn(*body, f)),
        },
        ExprKind::Struct(t, xs) => {
            ExprKind::Struct(t, xs.into_iter().map(|x| remap_expr_fn(x, f)).collect())
        }
        ExprKind::Ctor(t, c, xs) => {
            ExprKind::Ctor(t, c, xs.into_iter().map(|x| remap_expr_fn(x, f)).collect())
        }
        ExprKind::Tuple(xs) => {
            ExprKind::Tuple(xs.into_iter().map(|x| remap_expr_fn(x, f)).collect())
        }
        ExprKind::Set(xs) => ExprKind::Set(xs.into_iter().map(|x| remap_expr_fn(x, f)).collect()),
        ExprKind::Seq(xs) => ExprKind::Seq(xs.into_iter().map(|x| remap_expr_fn(x, f)).collect()),
        ExprKind::Map(ps) => ExprKind::Map(
            ps.into_iter().map(|(k, v)| (remap_expr_fn(k, f), remap_expr_fn(v, f))).collect(),
        ),
        ExprKind::Update { base, updates } => ExprKind::Update {
            base: Box::new(remap_expr_fn(*base, f)),
            updates: updates
                .into_iter()
                .map(|(path, val)| {
                    let path = path
                        .into_iter()
                        .map(|ps| match ps {
                            PathStep::Index(ix) => PathStep::Index(remap_expr_fn(ix, f)),
                            other => other,
                        })
                        .collect();
                    (path, remap_expr_fn(val, f))
                })
                .collect(),
        },
        ExprKind::Quant { exists, binders, body } => ExprKind::Quant {
            exists,
            binders: binders.into_iter().map(|(l, d)| (f(l), remap_domain(d, f))).collect(),
            body: Box::new(remap_expr_fn(*body, f)),
        },
        ExprKind::Choose { local, domain, body } => ExprKind::Choose {
            local: f(local),
            domain: Box::new(remap_domain(*domain, f)),
            body: Box::new(remap_expr_fn(*body, f)),
        },
        ExprKind::SetOf { binders, filter, value } => ExprKind::SetOf {
            binders: binders.into_iter().map(|(l, d)| (f(l), remap_domain(d, f))).collect(),
            filter: filter.map(|e| Box::new(remap_expr_fn(*e, f))),
            value: Box::new(remap_expr_fn(*value, f)),
        },
        ExprKind::MapOf { local, domain, value } => ExprKind::MapOf {
            local: f(local),
            domain: Box::new(remap_domain(*domain, f)),
            value: Box::new(remap_expr_fn(*value, f)),
        },
        ExprKind::Enabled(a, xs) => {
            ExprKind::Enabled(a, xs.into_iter().map(|x| remap_expr_fn(x, f)).collect())
        }
        other => other,
    };
    Expr { kind, ty, span }
}

fn remap_step_fn(s: Step, f: &impl Fn(LocalId) -> LocalId) -> Step {
    match s {
        Step::Yield(e) => Step::Yield(remap_expr_fn(e, f)),
        Step::Stop => Step::Stop,
        Step::Let { local, value, then } => Step::Let {
            local: f(local),
            value: remap_expr_fn(value, f),
            then: Box::new(remap_step_fn(*then, f)),
        },
        Step::OneOf { local, domain, then } => Step::OneOf {
            local: f(local),
            domain: remap_domain(domain, f),
            then: Box::new(remap_step_fn(*then, f)),
        },
        Step::Random { local, domain, outcome } => Step::Random {
            local: f(local),
            domain: remap_domain(domain, f),
            outcome: remap_expr_fn(outcome, f),
        },
        Step::Any(bs) => Step::Any(bs.into_iter().map(|b| remap_step_fn(b, f)).collect()),
        Step::If { cond, then, otherwise } => Step::If {
            cond: remap_expr_fn(cond, f),
            then: Box::new(remap_step_fn(*then, f)),
            otherwise: Box::new(remap_step_fn(*otherwise, f)),
        },
        Step::Match { scrutinee, arms } => Step::Match {
            scrutinee: remap_expr_fn(scrutinee, f),
            arms: arms.into_iter().map(|(p, b)| (remap_pat(p, f), remap_step_fn(b, f))).collect(),
        },
        Step::Bind { local, action, args, then } => Step::Bind {
            local: f(local),
            action,
            args: args.into_iter().map(|a| remap_expr_fn(a, f)).collect(),
            then: Box::new(remap_step_fn(*then, f)),
        },
    }
}

fn remap_expr_locals(e: Expr, base: u32) -> Expr {
    remap_expr_fn(e, &|l| LocalId(l.0 + base))
}

fn remap_step_locals(s: Step, base: u32) -> Step {
    remap_step_fn(s, &|l| LocalId(l.0 + base))
}

fn remap_step_map(s: Step, map: &HashMap<LocalId, LocalId>) -> Step {
    remap_step_fn(s, &|l| map.get(&l).copied().unwrap_or(l))
}

/// Known pure value shape of a local variable during scalar replacement & beta reduction.
#[derive(Clone, Debug)]
enum KnownVal {
    Alias(LocalId),
    StateField { base: LocalId, field: u32 },
    Struct { type_id: TypeId, fields: Vec<(LocalId, Ty)> },
    Tuple(Vec<(LocalId, Ty)>),
    Ctor { type_id: TypeId, ctor: u32, fields: Vec<(LocalId, Ty)> },
    Bool(bool),
    Int(i64),
    Atom(TypeId, u32),
}

#[derive(Clone, Default)]
struct RedEnv {
    map: HashMap<LocalId, KnownVal>,
}

impl RedEnv {
    fn resolve(&self, mut lid: LocalId) -> (LocalId, Option<&KnownVal>) {
        let mut hops = 0;
        while hops < 32 {
            match self.map.get(&lid) {
                Some(KnownVal::Alias(next)) if *next != lid => {
                    lid = *next;
                    hops += 1;
                }
                other => return (lid, other),
            }
        }
        (lid, None)
    }
}

struct Reducer<'a> {
    state_ty: Ty,
    tys: &'a [Type],
    flattened_structs: &'a HashSet<TypeId>,
    locals: &'a mut Vec<Local>,
}

impl<'a> Reducer<'a> {
    fn alloc_local(&mut self, name: &str, ty: Ty, span: Span) -> LocalId {
        let id = LocalId(self.locals.len() as u32);
        self.locals.push(Local { name: name.to_owned(), ty, span });
        id
    }

    fn touches_flat_struct(&self, ty: Ty) -> bool {
        let mut stack = vec![ty];
        while let Some(t) = stack.pop() {
            match &self.tys[t.index()] {
                Type::Def(id) if self.flattened_structs.contains(id) => return true,
                Type::Tuple(ts) => stack.extend(ts.iter().copied()),
                _ => {}
            }
        }
        false
    }

    /// Scalar-splits `value` into `let` bindings of leaf locals if it is a flattened `Struct`,
    /// `Tuple` containing one, `Ctor`, or `Update` on a known flattened `Struct`.
    fn split_binding(
        &mut self,
        local: LocalId,
        value: Expr,
        env: &mut RedEnv,
        prefix_lets: &mut Vec<(LocalId, Expr)>,
    ) -> bool {
        let span = value.span;
        let ty = value.ty;
        match value.kind {
            ExprKind::Local(src) => {
                let (root, known) = env.resolve(src);
                if let Some(kv) = known.cloned() {
                    env.map.insert(local, kv);
                } else {
                    env.map.insert(local, KnownVal::Alias(root));
                }
                true
            }
            ExprKind::Bool(b) => {
                env.map.insert(local, KnownVal::Bool(b));
                false // keep binding in case local is referenced directly
            }
            ExprKind::Int(n) => {
                env.map.insert(local, KnownVal::Int(n));
                false
            }
            ExprKind::Atom(tid, idx) => {
                env.map.insert(local, KnownVal::Atom(tid, idx));
                false
            }
            ExprKind::Field(base, fidx) if base.ty == self.state_ty => {
                if let ExprKind::Local(base_id) = base.kind {
                    let (root, _) = env.resolve(base_id);
                    env.map.insert(local, KnownVal::StateField { base: root, field: fidx });
                    return true;
                }
                false
            }
            ExprKind::Struct(tid, args) if self.flattened_structs.contains(&tid) => {
                let mut fields = Vec::with_capacity(args.len());
                for arg in args {
                    let aty = arg.ty;
                    let aspan = arg.span;
                    let elem_lid = self.alloc_local("$sf", aty, aspan);
                    if !self.split_binding(elem_lid, arg.clone(), env, prefix_lets) {
                        prefix_lets.push((elem_lid, arg));
                    }
                    fields.push((elem_lid, aty));
                }
                env.map.insert(local, KnownVal::Struct { type_id: tid, fields });
                true
            }
            ExprKind::Tuple(args) if self.touches_flat_struct(ty) => {
                let mut elems = Vec::with_capacity(args.len());
                for arg in args {
                    let aty = arg.ty;
                    let aspan = arg.span;
                    let elem_lid = self.alloc_local("$tp", aty, aspan);
                    if !self.split_binding(elem_lid, arg.clone(), env, prefix_lets) {
                        prefix_lets.push((elem_lid, arg));
                    }
                    elems.push((elem_lid, aty));
                }
                env.map.insert(local, KnownVal::Tuple(elems));
                true
            }
            ExprKind::Ctor(tid, cidx, args) if args.is_empty() => {
                env.map
                    .insert(local, KnownVal::Ctor { type_id: tid, ctor: cidx, fields: Vec::new() });
                false
            }
            ExprKind::Update { base, updates } => {
                if let ExprKind::Local(base_id) = base.kind
                    && let (_, Some(KnownVal::Struct { type_id, fields })) = env.resolve(base_id)
                    && self.flattened_structs.contains(type_id)
                {
                    let tid = *type_id;
                    let mut new_fields = fields.clone();
                    let mut all_simple = true;
                    for (path, val) in updates {
                        match path.as_slice() {
                            [PathStep::Field(fidx)] => {
                                let vty = val.ty;
                                let vspan = val.span;
                                let elem_lid = self.alloc_local("$su", vty, vspan);
                                if !self.split_binding(elem_lid, val.clone(), env, prefix_lets) {
                                    prefix_lets.push((elem_lid, val));
                                }
                                new_fields[*fidx as usize] = (elem_lid, vty);
                            }
                            [PathStep::Field(fidx), rest @ ..] => {
                                let (old_lid, old_ty) = new_fields[*fidx as usize];
                                let upd = Expr {
                                    kind: ExprKind::Update {
                                        base: Box::new(Expr {
                                            kind: ExprKind::Local(old_lid),
                                            ty: old_ty,
                                            span,
                                        }),
                                        updates: vec![(rest.to_vec(), val)],
                                    },
                                    ty: old_ty,
                                    span,
                                };
                                let upd = self.expr(upd, env);
                                let elem_lid = self.alloc_local("$su", old_ty, span);
                                if !self.split_binding(elem_lid, upd.clone(), env, prefix_lets) {
                                    prefix_lets.push((elem_lid, upd));
                                }
                                new_fields[*fidx as usize] = (elem_lid, old_ty);
                            }
                            _ => {
                                all_simple = false;
                                break;
                            }
                        }
                    }
                    if all_simple {
                        env.map
                            .insert(local, KnownVal::Struct { type_id: tid, fields: new_fields });
                        return true;
                    }
                }
                false
            }
            _ => false,
        }
    }

    fn step(&mut self, step: Step, env: &mut RedEnv) -> Step {
        match step {
            Step::Yield(e) => Step::Yield(self.expr(e, env)),
            Step::Stop => Step::Stop,
            Step::Let { local, value, then } => {
                let value = self.expr(value, env);
                let mut prefix_lets = Vec::new();
                let elided = self.split_binding(local, value.clone(), env, &mut prefix_lets);
                let mut body = self.step(*then, env);
                if !elided {
                    body = Step::Let { local, value, then: Box::new(body) };
                }
                for (lid, val) in prefix_lets.into_iter().rev() {
                    body = Step::Let { local: lid, value: val, then: Box::new(body) };
                }
                body
            }
            Step::OneOf { local, domain, then } => {
                let domain = self.domain(domain, env);
                let mut env2 = env.clone();
                env2.map.remove(&local);
                Step::OneOf { local, domain, then: Box::new(self.step(*then, &mut env2)) }
            }
            Step::Random { local, domain, outcome } => {
                let domain = self.domain(domain, env);
                let mut env2 = env.clone();
                env2.map.remove(&local);
                let outcome = self.expr(outcome, &mut env2);
                Step::Random { local, domain, outcome }
            }
            Step::Any(bs) => Step::Any(
                bs.into_iter()
                    .map(|b| {
                        let mut e = env.clone();
                        self.step(b, &mut e)
                    })
                    .collect(),
            ),
            Step::If { cond, then, otherwise } => {
                let cond = self.expr(cond, env);
                if let ExprKind::Bool(b) = cond.kind {
                    return if b { self.step(*then, env) } else { self.step(*otherwise, env) };
                }
                let mut e1 = env.clone();
                let then = self.step(*then, &mut e1);
                let mut e2 = env.clone();
                let otherwise = self.step(*otherwise, &mut e2);
                Step::If { cond, then: Box::new(then), otherwise: Box::new(otherwise) }
            }
            Step::Match { scrutinee, arms } => {
                let scrutinee = self.expr(scrutinee, env);
                if let Some(folded) = self.try_fold_match_step(&scrutinee, &arms, env) {
                    return folded;
                }
                let arms = arms
                    .into_iter()
                    .map(|(p, b)| {
                        let mut e = env.clone();
                        let mut bound = Vec::new();
                        collect_bound_locals_pat(&p, &mut bound);
                        for l in bound {
                            e.map.remove(&l);
                        }
                        (p, self.step(b, &mut e))
                    })
                    .collect();
                Step::Match { scrutinee, arms }
            }
            Step::Bind { local, action, args, then } => {
                let args = args.into_iter().map(|a| self.expr(a, env)).collect();
                let mut env2 = env.clone();
                env2.map.remove(&local);
                Step::Bind { local, action, args, then: Box::new(self.step(*then, &mut env2)) }
            }
        }
    }

    fn try_fold_match_step(
        &mut self,
        scrutinee: &Expr,
        arms: &[(Pattern, Step)],
        env: &RedEnv,
    ) -> Option<Step> {
        // Resolve scrutinee to a statically known value (ctor/tuple/bool/int/atom).
        let known = self.expr_known(scrutinee, env)?;
        for (pat, body) in arms {
            let mut bindings = Vec::new();
            if match_known(pat, &known, env, &mut bindings) {
                let mut env2 = env.clone();
                let mut out = body.clone();
                for (lid, val_expr) in bindings.into_iter().rev() {
                    out = Step::Let { local: lid, value: val_expr, then: Box::new(out) };
                }
                return Some(self.step(out, &mut env2));
            }
        }
        None
    }

    fn try_fold_match_expr(
        &mut self,
        scrutinee: &Expr,
        arms: &[(Pattern, Expr)],
        env: &RedEnv,
    ) -> Option<Expr> {
        let known = self.expr_known(scrutinee, env)?;
        for (pat, body) in arms {
            let mut bindings = Vec::new();
            if match_known(pat, &known, env, &mut bindings) {
                let mut env2 = env.clone();
                let mut out = body.clone();
                let ty = out.ty;
                let span = out.span;
                for (lid, val_expr) in bindings.into_iter().rev() {
                    out = Expr {
                        kind: ExprKind::Let {
                            local: lid,
                            value: Box::new(val_expr),
                            body: Box::new(out),
                        },
                        ty,
                        span,
                    };
                }
                return Some(self.expr(out, &mut env2));
            }
        }
        None
    }

    fn expr_known(&self, e: &Expr, env: &RedEnv) -> Option<KnownVal> {
        match &e.kind {
            ExprKind::Bool(b) => Some(KnownVal::Bool(*b)),
            ExprKind::Int(n) => Some(KnownVal::Int(*n)),
            ExprKind::Atom(t, i) => Some(KnownVal::Atom(*t, *i)),
            ExprKind::Ctor(t, c, args) if args.is_empty() => {
                Some(KnownVal::Ctor { type_id: *t, ctor: *c, fields: Vec::new() })
            }
            ExprKind::Local(lid) => env.resolve(*lid).1.cloned(),
            _ => None,
        }
    }

    fn domain(&mut self, d: Domain, env: &mut RedEnv) -> Domain {
        match d {
            Domain::Set(e) => Domain::Set(self.expr(e, env)),
            Domain::Type(t) => Domain::Type(t),
        }
    }

    fn expr(&mut self, e: Expr, env: &mut RedEnv) -> Expr {
        let ty = e.ty;
        let span = e.span;
        match e.kind {
            ExprKind::Local(lid) => {
                let (root, known) = env.resolve(lid);
                match known {
                    Some(KnownVal::StateField { base, field, .. }) => Expr {
                        kind: ExprKind::Field(
                            Box::new(Expr {
                                kind: ExprKind::Local(*base),
                                ty: self.state_ty,
                                span,
                            }),
                            *field,
                        ),
                        ty,
                        span,
                    },
                    Some(KnownVal::Bool(b)) => Expr { kind: ExprKind::Bool(*b), ty, span },
                    Some(KnownVal::Int(n)) => Expr { kind: ExprKind::Int(*n), ty, span },
                    Some(KnownVal::Atom(t, i)) => Expr { kind: ExprKind::Atom(*t, *i), ty, span },
                    Some(KnownVal::Ctor { type_id, ctor, fields }) if fields.is_empty() => {
                        Expr { kind: ExprKind::Ctor(*type_id, *ctor, Vec::new()), ty, span }
                    }
                    Some(KnownVal::Struct { type_id, fields }) => {
                        let fields = fields.clone();
                        let type_id = *type_id;
                        let args = fields
                            .into_iter()
                            .map(|(l, fty)| {
                                self.expr(Expr { kind: ExprKind::Local(l), ty: fty, span }, env)
                            })
                            .collect();
                        Expr { kind: ExprKind::Struct(type_id, args), ty, span }
                    }
                    Some(KnownVal::Tuple(elems)) => {
                        let elems = elems.clone();
                        let args = elems
                            .into_iter()
                            .map(|(l, ety)| {
                                self.expr(Expr { kind: ExprKind::Local(l), ty: ety, span }, env)
                            })
                            .collect();
                        Expr { kind: ExprKind::Tuple(args), ty, span }
                    }
                    _ => Expr { kind: ExprKind::Local(root), ty, span },
                }
            }
            ExprKind::Field(base, fidx) => {
                // Direct lookup on local bound to known Struct before materializing it!
                if let ExprKind::Local(lid) = base.kind
                    && let (_, Some(KnownVal::Struct { fields, .. })) = env.resolve(lid)
                {
                    let (flid, fty) = fields[fidx as usize];
                    return self.expr(Expr { kind: ExprKind::Local(flid), ty: fty, span }, env);
                }
                let mut base = self.expr(*base, env);
                if let ExprKind::Struct(_, ref mut args) = base.kind
                    && args.iter().enumerate().all(|(i, a)| i == fidx as usize || expr_is_pure(a))
                {
                    return args.swap_remove(fidx as usize);
                }
                Expr { kind: ExprKind::Field(Box::new(base), fidx), ty, span }
            }
            ExprKind::Component(base, cidx) => {
                if let ExprKind::Local(lid) = base.kind
                    && let (_, Some(KnownVal::Tuple(elems))) = env.resolve(lid)
                {
                    let (elid, ety) = elems[cidx as usize];
                    return self.expr(Expr { kind: ExprKind::Local(elid), ty: ety, span }, env);
                }
                let mut base = self.expr(*base, env);
                if let ExprKind::Tuple(ref mut args) = base.kind
                    && args.iter().enumerate().all(|(i, a)| i == cidx as usize || expr_is_pure(a))
                {
                    return args.swap_remove(cidx as usize);
                }
                Expr { kind: ExprKind::Component(Box::new(base), cidx), ty, span }
            }
            ExprKind::Let { local, value, body } => {
                let value = self.expr(*value, env);
                let mut prefix_lets = Vec::new();
                let mut env2 = env.clone();
                let elided = self.split_binding(local, value.clone(), &mut env2, &mut prefix_lets);
                let mut out = self.expr(*body, &mut env2);
                if !elided {
                    out = Expr {
                        kind: ExprKind::Let { local, value: Box::new(value), body: Box::new(out) },
                        ty,
                        span,
                    };
                }
                for (lid, val) in prefix_lets.into_iter().rev() {
                    out = Expr {
                        kind: ExprKind::Let {
                            local: lid,
                            value: Box::new(val),
                            body: Box::new(out),
                        },
                        ty,
                        span,
                    };
                }
                out
            }
            ExprKind::Update { base, updates } => {
                let base_expr = self.expr(*base, env);
                let base_local = match base_expr.kind {
                    ExprKind::Local(l) => Some(env.resolve(l).0),
                    _ => None,
                };
                let mut new_updates = Vec::with_capacity(updates.len());
                for (path, val) in updates {
                    let path: Vec<PathStep> = path
                        .into_iter()
                        .map(|ps| match ps {
                            PathStep::Index(ix) => PathStep::Index(self.expr(ix, env)),
                            other => other,
                        })
                        .collect();
                    let val = self.expr(val, env);
                    // Drop pure identity writes: `Self { ..self, f: self.f }` (including via local copy).
                    if let (Some(blid), [PathStep::Field(fidx)]) = (base_local, path.as_slice())
                        && self.is_same_state_field(&val, blid, *fidx, env)
                    {
                        continue;
                    }
                    new_updates.push((path, val));
                }
                if new_updates.is_empty() {
                    return base_expr;
                }
                let mut base_expr = base_expr;
                if let ExprKind::Struct(tid, ref mut sfields) = base_expr.kind
                    && new_updates
                        .iter()
                        .all(|(p, _)| matches!(p.first(), Some(PathStep::Field(_))))
                {
                    for (path, val) in new_updates {
                        let [PathStep::Field(fidx), rest @ ..] = path.as_slice() else {
                            unreachable!();
                        };
                        let idx = *fidx as usize;
                        if rest.is_empty() {
                            sfields[idx] = val;
                        } else {
                            let old = std::mem::replace(
                                &mut sfields[idx],
                                Expr { kind: ExprKind::Bool(false), ty: val.ty, span },
                            );
                            let fty = old.ty;
                            sfields[idx] = Expr {
                                kind: ExprKind::Update {
                                    base: Box::new(old),
                                    updates: vec![(rest.to_vec(), val)],
                                },
                                ty: fty,
                                span,
                            };
                        }
                    }
                    return Expr { kind: ExprKind::Struct(tid, std::mem::take(sfields)), ty, span };
                }
                Expr {
                    kind: ExprKind::Update { base: Box::new(base_expr), updates: new_updates },
                    ty,
                    span,
                }
            }
            ExprKind::If { cond, then, otherwise } => {
                let cond = self.expr(*cond, env);
                if let ExprKind::Bool(b) = cond.kind {
                    return if b { self.expr(*then, env) } else { self.expr(*otherwise, env) };
                }
                let mut e1 = env.clone();
                let then = self.expr(*then, &mut e1);
                let mut e2 = env.clone();
                let otherwise = self.expr(*otherwise, &mut e2);
                Expr {
                    kind: ExprKind::If {
                        cond: Box::new(cond),
                        then: Box::new(then),
                        otherwise: Box::new(otherwise),
                    },
                    ty,
                    span,
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                let scrutinee = self.expr(*scrutinee, env);
                if let Some(folded) = self.try_fold_match_expr(&scrutinee, &arms, env) {
                    return folded;
                }
                let arms = arms
                    .into_iter()
                    .map(|(p, b)| {
                        let mut e = env.clone();
                        let mut bound = Vec::new();
                        collect_bound_locals_pat(&p, &mut bound);
                        for l in bound {
                            e.map.remove(&l);
                        }
                        (p, self.expr(b, &mut e))
                    })
                    .collect();
                Expr { kind: ExprKind::Match { scrutinee: Box::new(scrutinee), arms }, ty, span }
            }
            ExprKind::Index(a, b) => Expr {
                kind: ExprKind::Index(Box::new(self.expr(*a, env)), Box::new(self.expr(*b, env))),
                ty,
                span,
            },
            ExprKind::Unary(op, a) => {
                Expr { kind: ExprKind::Unary(op, Box::new(self.expr(*a, env))), ty, span }
            }
            ExprKind::Binary(op, a, b) => Expr {
                kind: ExprKind::Binary(
                    op,
                    Box::new(self.expr(*a, env)),
                    Box::new(self.expr(*b, env)),
                ),
                ty,
                span,
            },
            ExprKind::Builtin(b, xs) => Expr {
                kind: ExprKind::Builtin(b, xs.into_iter().map(|x| self.expr(x, env)).collect()),
                ty,
                span,
            },
            ExprKind::Call(fid, xs) => Expr {
                kind: ExprKind::Call(fid, xs.into_iter().map(|x| self.expr(x, env)).collect()),
                ty,
                span,
            },
            ExprKind::Struct(tid, xs) => Expr {
                kind: ExprKind::Struct(tid, xs.into_iter().map(|x| self.expr(x, env)).collect()),
                ty,
                span,
            },
            ExprKind::Ctor(tid, c, xs) => Expr {
                kind: ExprKind::Ctor(tid, c, xs.into_iter().map(|x| self.expr(x, env)).collect()),
                ty,
                span,
            },
            ExprKind::Tuple(xs) => Expr {
                kind: ExprKind::Tuple(xs.into_iter().map(|x| self.expr(x, env)).collect()),
                ty,
                span,
            },
            ExprKind::Set(xs) => Expr {
                kind: ExprKind::Set(xs.into_iter().map(|x| self.expr(x, env)).collect()),
                ty,
                span,
            },
            ExprKind::Seq(xs) => Expr {
                kind: ExprKind::Seq(xs.into_iter().map(|x| self.expr(x, env)).collect()),
                ty,
                span,
            },
            ExprKind::Map(ps) => Expr {
                kind: ExprKind::Map(
                    ps.into_iter().map(|(k, v)| (self.expr(k, env), self.expr(v, env))).collect(),
                ),
                ty,
                span,
            },
            ExprKind::Quant { exists, binders, body } => {
                let mut env2 = env.clone();
                let binders = binders
                    .into_iter()
                    .map(|(l, d)| {
                        let d = self.domain(d, &mut env2);
                        env2.map.remove(&l);
                        (l, d)
                    })
                    .collect();
                let body = self.expr(*body, &mut env2);
                Expr { kind: ExprKind::Quant { exists, binders, body: Box::new(body) }, ty, span }
            }
            ExprKind::Choose { local, domain, body } => {
                let domain = self.domain(*domain, env);
                let mut env2 = env.clone();
                env2.map.remove(&local);
                let body = self.expr(*body, &mut env2);
                Expr {
                    kind: ExprKind::Choose {
                        local,
                        domain: Box::new(domain),
                        body: Box::new(body),
                    },
                    ty,
                    span,
                }
            }
            ExprKind::SetOf { binders, filter, value } => {
                let mut env2 = env.clone();
                let binders = binders
                    .into_iter()
                    .map(|(l, d)| {
                        let d = self.domain(d, &mut env2);
                        env2.map.remove(&l);
                        (l, d)
                    })
                    .collect();
                let filter = filter.map(|f| Box::new(self.expr(*f, &mut env2)));
                let value = self.expr(*value, &mut env2);
                Expr { kind: ExprKind::SetOf { binders, filter, value: Box::new(value) }, ty, span }
            }
            ExprKind::MapOf { local, domain, value } => {
                let domain = self.domain(*domain, env);
                let mut env2 = env.clone();
                env2.map.remove(&local);
                let value = self.expr(*value, &mut env2);
                Expr {
                    kind: ExprKind::MapOf {
                        local,
                        domain: Box::new(domain),
                        value: Box::new(value),
                    },
                    ty,
                    span,
                }
            }
            ExprKind::Enabled(a, xs) => Expr {
                kind: ExprKind::Enabled(a, xs.into_iter().map(|x| self.expr(x, env)).collect()),
                ty,
                span,
            },
            ExprKind::Bool(_)
            | ExprKind::Int(_)
            | ExprKind::BitVec(_)
            | ExprKind::Float(_)
            | ExprKind::Rational(_)
            | ExprKind::Char(_)
            | ExprKind::Str(_)
            | ExprKind::Atom(..)
            | ExprKind::Const(_) => Expr { kind: e.kind, ty, span },
        }
    }

    fn is_same_state_field(
        &self,
        val: &Expr,
        base_local: LocalId,
        fidx: u32,
        env: &RedEnv,
    ) -> bool {
        match &val.kind {
            ExprKind::Field(inner, fi) if *fi == fidx => {
                matches!(inner.kind, ExprKind::Local(l) if env.resolve(l).0 == base_local)
            }
            ExprKind::Local(l) => matches!(
                env.resolve(*l).1,
                Some(KnownVal::StateField { base, field, .. })
                    if *base == base_local && *field == fidx
            ),
            _ => false,
        }
    }
}

fn match_known(
    pat: &Pattern,
    known: &KnownVal,
    env: &RedEnv,
    bindings: &mut Vec<(LocalId, Expr)>,
) -> bool {
    let span = Span::default();
    match (pat, known) {
        (Pattern::Wild, _) => true,
        (Pattern::Bool(a), KnownVal::Bool(b)) => a == b,
        (Pattern::Int(a), KnownVal::Int(b)) => a == b,
        (Pattern::Atom(t1, i1), KnownVal::Atom(t2, i2)) => t1 == t2 && i1 == i2,
        (Pattern::Ctor(t1, c1, ps), KnownVal::Ctor { type_id, ctor, fields })
            if t1 == type_id && c1 == ctor && ps.len() == fields.len() =>
        {
            for (p, &(flid, fty)) in ps.iter().zip(fields) {
                match p {
                    Pattern::Wild => {}
                    Pattern::Bind(bl) => {
                        bindings.push((*bl, Expr { kind: ExprKind::Local(flid), ty: fty, span }));
                    }
                    _ => {
                        let Some(sub_k) = env.resolve(flid).1 else {
                            return false;
                        };
                        if !match_known(p, sub_k, env, bindings) {
                            return false;
                        }
                    }
                }
            }
            true
        }
        (Pattern::Tuple(ps), KnownVal::Tuple(elems)) if ps.len() == elems.len() => {
            for (p, &(elid, ety)) in ps.iter().zip(elems) {
                match p {
                    Pattern::Wild => {}
                    Pattern::Bind(bl) => {
                        bindings.push((*bl, Expr { kind: ExprKind::Local(elid), ty: ety, span }));
                    }
                    _ => {
                        let Some(sub_k) = env.resolve(elid).1 else {
                            return false;
                        };
                        if !match_known(p, sub_k, env, bindings) {
                            return false;
                        }
                    }
                }
            }
            true
        }
        (Pattern::Or(alts), k) => {
            for alt in alts {
                let saved = bindings.len();
                if match_known(alt, k, env, bindings) {
                    return true;
                }
                bindings.truncate(saved);
            }
            false
        }
        _ => false,
    }
}

/// Conservative check that `e` cannot produce a runtime evaluation error.
fn expr_is_pure(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Bool(_)
        | ExprKind::Int(_)
        | ExprKind::BitVec(_)
        | ExprKind::Float(_)
        | ExprKind::Char(_)
        | ExprKind::Str(_)
        | ExprKind::Atom(..)
        | ExprKind::Const(_)
        | ExprKind::Local(_) => true,
        ExprKind::Field(a, _) | ExprKind::Component(a, _) => expr_is_pure(a),
        ExprKind::Struct(_, xs) | ExprKind::Tuple(xs) | ExprKind::Ctor(_, _, xs) => {
            xs.iter().all(expr_is_pure)
        }
        _ => false,
    }
}

fn dummy_expr() -> Expr {
    Expr { kind: ExprKind::Bool(false), ty: Ty(0), span: Span::default() }
}
