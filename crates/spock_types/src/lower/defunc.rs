//! Defunctionalization of first-class higher-order functions (`fn(A, ..) -> R`) and closures
//! (`|x| body`, `|x: T| body`, `|| body`) into ordinary `spock_ir` tagged variants and `match`
//! dispatch functions.
//!
//! Because every closure site and named function reference in a `.spock` program is statically
//! known, each distinct function signature `fn(P0, .., Pk) -> R` lowers to:
//! 1. A synthetic variant type `__Fn_N` whose constructors represent each closure site (with its
//!    captured environment as positional fields) and each referenced named function (0 fields).
//! 2. A synthetic dispatch function `__apply_N(f: __Fn_N, p0: P0, .., pk: Pk) -> R` whose body
//!    matches on `f` and evaluates the corresponding closure/function body.
//!
//! This gives decidable structural equality & hashing for closures (so closures can live in
//! `State`, `Set`, `Map`, `Seq`), zero changes to Cranelift JIT / BFS / GPU, and full first-order
//! compatibility with `spock prove` (Z3 / cvc5).

use std::collections::HashMap;

use spock_ir::{self as ir, FnId, LocalId, Ty, Type, TypeDefKind, TypeId};
use spock_syntax::{
    Span,
    ast::{self, Expr},
};

use super::{Body, Ctx, Lowerer, R, err};

/// Canonical key for a function type `fn(params..) -> ret`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) struct FnSig {
    pub(super) params: Vec<Ty>,
    pub(super) ret: Ty,
}

/// One closure or named-function arm lowered into a defunctionalized `__Fn_N` variant.
pub(super) struct ClosureArm {
    pub(super) ctor_idx: u32,
    pub(super) param_count: usize,
    pub(super) capture_count: usize,
    pub(super) locals: Vec<ir::Local>,
    pub(super) body: ir::Expr,
}

/// Metadata for one defunctionalized function type `fn(params..) -> ret`.
pub(super) struct FnTypeEntry {
    pub(super) sig: FnSig,
    pub(super) type_id: TypeId,
    pub(super) ty: Ty,
    pub(super) apply_fn: FnId,
    pub(super) arms: Vec<ClosureArm>,
    /// Deduplicates named function references (`double` referenced twice yields the same ctor!).
    pub(super) fn_ref_ctors: HashMap<FnId, u32>,
}

impl<'a> Lowerer<'a> {
    /// Interns a defunctionalized `fn(params..) -> ret` type, allocating its synthetic variant
    /// `__Fn_N` and placeholder dispatch function `__apply_N` if not yet seen.
    pub(super) fn intern_fn_type(&mut self, params: Vec<Ty>, ret: Ty, span: Span) -> Ty {
        let sig = FnSig { params: params.clone(), ret };
        if let Some(&idx) = self.fn_type_by_sig.get(&sig) {
            return self.fn_types[idx].ty;
        }

        let idx = self.fn_types.len();
        let ir_span = self.sp(span);
        let type_id = TypeId(self.program.types.len() as u32);
        self.program.types.push(ir::TypeDef {
            name: format!("__Fn_{idx}"),
            kind: TypeDefKind::Variant(Vec::new()),
            span: ir_span,
        });
        let ty = self.intern(Type::Def(type_id));

        let mut apply_locals = Vec::with_capacity(1 + params.len());
        apply_locals.push(ir::Local { name: "__fn".to_owned(), ty, span: ir_span });
        for (i, &pt) in params.iter().enumerate() {
            apply_locals.push(ir::Local { name: format!("__p{i}"), ty: pt, span: ir_span });
        }
        let placeholder_body =
            ir::Expr { kind: ir::ExprKind::Local(LocalId(0)), ty: ret, span: ir_span };
        let apply_fn = FnId(self.program.fns.len() as u32);
        self.program.fns.push(ir::Function {
            name: format!("__apply_{idx}"),
            params: (1 + params.len()) as u32,
            locals: apply_locals,
            ret,
            body: placeholder_body,
            recursive: false,
            span: ir_span,
        });

        self.fn_types.push(FnTypeEntry {
            sig: sig.clone(),
            type_id,
            ty,
            apply_fn,
            arms: Vec::new(),
            fn_ref_ctors: HashMap::new(),
        });
        self.fn_type_by_sig.insert(sig, idx);
        self.fn_type_by_ty.insert(ty, idx);
        ty
    }

    /// Returns the index in `self.fn_types` if `ty` is a defunctionalized function type.
    pub(super) fn fn_type_index(&self, ty: Ty) -> Option<usize> {
        self.fn_type_by_ty.get(&ty).copied()
    }

    /// Returns `true` if `ty` is a defunctionalized function type or contains one anywhere inside
    /// a compound type. Function types cannot be enumerated as unguarded type domains (`all f: T`,
    /// `any f: T`, etc.) because their synthetic `__Fn_N` variant only holds closure sites present
    /// in the current program.
    pub(super) fn ty_contains_fn(&self, ty: Ty) -> bool {
        fn go(this: &Lowerer<'_>, ty: Ty, seen: &mut std::collections::HashSet<Ty>) -> bool {
            if !seen.insert(ty) {
                return false;
            }
            if this.fn_type_index(ty).is_some() {
                return true;
            }
            match this.program.ty(ty).clone() {
                Type::Set(e) | Type::Seq(e) => go(this, e, seen),
                Type::Map(k, v) => go(this, k, seen) || go(this, v, seen),
                Type::Tuple(es) => es.into_iter().any(|e| go(this, e, seen)),
                Type::Def(id) => match this.program.types[id.index()].kind.clone() {
                    TypeDefKind::Struct(fields) => fields.into_iter().any(|f| go(this, f.ty, seen)),
                    TypeDefKind::Variant(ctors) => ctors
                        .into_iter()
                        .any(|c| c.fields.into_iter().any(|f| go(this, f.ty, seen))),
                    TypeDefKind::Atoms(_) | TypeDefKind::Abstract => false,
                },
                _ => false,
            }
        }
        go(self, ty, &mut std::collections::HashSet::new())
    }

    /// Lowers a first-class closure expression `|p0, p1| body` or `fn(p0: T) -> R { body }`
    /// into a constructor of its defunctionalized variant `__Fn_N`.
    pub(super) fn lower_closure_expr(
        &mut self,
        b: &mut Body,
        params: &[ast::ClosureParam],
        ret: Option<&ast::TypeExpr>,
        body: &Expr,
        want: Option<Ty>,
        span: Span,
    ) -> R<ir::Expr> {
        let want_sig =
            want.and_then(|w| self.fn_type_index(w)).map(|i| self.fn_types[i].sig.clone());
        let param_hints = want_sig.as_ref().map(|s| s.params.as_slice());
        let ret_hint = want_sig.as_ref().map(|s| s.ret);
        self.lower_closure_expr_hints(b, params, ret, body, param_hints, ret_hint, span)
    }

    /// Lowers a closure with optional parameter-type hints (even when the return type is not yet
    /// known, as in `xs.map(fn(x) { x + 1 })` or generic `fn` inference).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_closure_expr_hints(
        &mut self,
        b: &mut Body,
        params: &[ast::ClosureParam],
        ret: Option<&ast::TypeExpr>,
        body: &Expr,
        param_hints: Option<&[Ty]>,
        ret_hint: Option<Ty>,
        span: Span,
    ) -> R<ir::Expr> {
        if let Some(hints) = param_hints
            && hints.len() != params.len()
        {
            return err(
                span,
                format!(
                    "expected a function of {} parameter(s), found {}",
                    hints.len(),
                    params.len()
                ),
            );
        }

        // Resolve each closure parameter's type from its explicit annotation or `param_hints`.
        let mut param_tys = Vec::with_capacity(params.len());
        for (i, p) in params.iter().enumerate() {
            let pty = match (&p.ty, param_hints.and_then(|s| s.get(i).copied())) {
                (Some(ann), Some(expected)) => {
                    let t = self.ty(ann)?;
                    self.expect_ty(t, expected, ann.span)?;
                    t
                }
                (Some(ann), None) => self.ty(ann)?,
                (None, Some(expected)) => expected,
                (None, None) => {
                    let hint = p
                        .as_ident()
                        .map(|id| format!("parameter `{}`", id.text))
                        .unwrap_or_else(|| "this closure parameter".to_owned());
                    return err(
                        p.span,
                        format!(
                            "{hint} needs a type annotation here (e.g. `fn(x: Int) {{ ... }}`)"
                        ),
                    );
                }
            };
            param_tys.push(pty);
        }

        // Collect captured outer locals, excluding names shadowed by the closure's own parameters.
        let mut param_names: std::collections::HashSet<&str> = std::collections::HashSet::new();
        for p in params {
            pattern_bound_names(&p.pattern, &mut param_names);
        }
        let mut raw_captures: Vec<(String, LocalId)> = self
            .captures(b, body)
            .into_iter()
            .filter(|(name, _)| !param_names.contains(name.as_str()))
            .collect();
        // Also capture `self` if referenced via `SelfValue` inside a method body.
        let mut names = std::collections::HashSet::new();
        super::names_in(body, &mut names);
        if b.has_self
            && !param_names.contains("self")
            && !raw_captures.iter().any(|(n, _)| n == "self")
            && names.contains("self")
        {
            raw_captures.push(("self".to_owned(), LocalId(0)));
        }

        // Build inner Body: [p0, .., pk, cap0, .., capm]
        let mut inner = self.body(Ctx::Fn);
        inner.owner = b.owner;
        let mut destructure_params: Vec<(usize, LocalId, Ty)> = Vec::new();
        for (i, (p, &pty)) in params.iter().zip(&param_tys).enumerate() {
            if let Some(id) = p.as_ident() {
                inner.bind(&id.text, pty, id.span);
            } else {
                let raw = inner.bind(&format!("__arg_{i}"), pty, p.span);
                destructure_params.push((i, raw, pty));
            }
        }
        let mut capture_tys = Vec::with_capacity(raw_captures.len());
        let mut capture_args = Vec::with_capacity(raw_captures.len());
        for (cap_name, outer_id) in &raw_captures {
            let cap_ty = b.ty(*outer_id);
            let inner_id = inner.bind(cap_name, cap_ty, span);
            if cap_name == "self" {
                inner.self_capture = Some(inner_id);
            }
            capture_tys.push(cap_ty);
            capture_args.push(self.mk(ir::ExprKind::Local(*outer_id), cap_ty, span));
        }

        let mut param_lets = Vec::new();
        for (i, raw_id, pty) in destructure_params {
            let p = &params[i];
            let val = self.mk(ir::ExprKind::Local(raw_id), pty, p.span);
            param_lets.extend(self.let_pattern(&mut inner, &p.pattern, val, p.span)?);
        }

        let explicit_ret = match ret {
            Some(r) => Some(self.ty(r)?),
            None => None,
        };
        let want_ret = match (explicit_ret, ret_hint) {
            (Some(exp), Some(expected)) => {
                self.expect_ty(exp, expected, ret.unwrap().span)?;
                Some(expected)
            }
            (Some(exp), None) => Some(exp),
            (None, Some(expected)) => Some(expected),
            (None, None) => None,
        };
        let lowered_body = if super::try_op::expr_has_try(body) {
            let Some(rt) = want_ret else {
                return err(
                    body.span,
                    "`?` in a closure requires an explicit or inferred `Result`/`Option` return type",
                );
            };
            self.lower_try_fn_body(&mut inner, body, rt)?
        } else {
            self.expr(&mut inner, body, want_ret)?
        };
        let mut lowered_body = super::with_lets(param_lets, lowered_body);
        let ret_ty = match want_ret {
            Some(expected) => {
                self.expect_ty(lowered_body.ty, expected, body.span)?;
                expected
            }
            None => lowered_body.ty,
        };

        // Prune candidate captures that were shadowed inside the body (e.g. `let x = ...`,
        // `match`, quantifiers, or nested closures) and never referenced in `lowered_body`.
        if !capture_tys.is_empty() {
            let mut used = std::collections::HashSet::new();
            collect_used_locals(&lowered_body, &mut used);
            let p_cnt = params.len();
            let c_cnt = capture_tys.len();
            if (0..c_cnt).any(|j| !used.contains(&LocalId((p_cnt + j) as u32))) {
                let old_locals = std::mem::take(&mut inner.locals);
                let mut new_locals = Vec::with_capacity(old_locals.len());
                let mut new_cap_tys = Vec::with_capacity(c_cnt);
                let mut new_cap_args = Vec::with_capacity(c_cnt);
                let mut map = vec![LocalId(0); old_locals.len()];
                for (old_idx, loc) in old_locals.into_iter().enumerate() {
                    if old_idx >= p_cnt && old_idx < p_cnt + c_cnt {
                        let j = old_idx - p_cnt;
                        if !used.contains(&LocalId(old_idx as u32)) {
                            continue;
                        }
                        new_cap_tys.push(capture_tys[j]);
                        new_cap_args.push(capture_args[j].clone());
                    }
                    map[old_idx] = LocalId(new_locals.len() as u32);
                    new_locals.push(loc);
                }
                inner.locals = new_locals;
                capture_tys = new_cap_tys;
                capture_args = new_cap_args;
                remap_expr(&mut lowered_body, &map);
            }
        }

        let fn_ty = self.intern_fn_type(param_tys, ret_ty, span);
        let idx = self.fn_type_index(fn_ty).expect("interned fn type");
        let type_id = self.fn_types[idx].type_id;
        let ctor_idx = self.fn_types[idx].arms.len() as u32;
        let ir_span = self.sp(span);

        let ctor_fields: Vec<ir::Field> = capture_tys
            .iter()
            .enumerate()
            .map(|(i, &ty)| ir::Field { name: i.to_string(), ty, span: ir_span })
            .collect();
        let TypeDefKind::Variant(ctors) = &mut self.program.types[type_id.index()].kind else {
            unreachable!("fn type is a variant");
        };
        ctors.push(ir::Ctor {
            name: format!("__Closure_{ctor_idx}"),
            fields: ctor_fields,
            span: ir_span,
        });

        self.fn_types[idx].arms.push(ClosureArm {
            ctor_idx,
            param_count: params.len(),
            capture_count: capture_tys.len(),
            locals: inner.locals,
            body: lowered_body,
        });

        Ok(self.mk(ir::ExprKind::Ctor(type_id, ctor_idx, capture_args), fn_ty, span))
    }

    /// Lowers a first-class reference to a named pure function `f` (e.g. passing `double` to
    /// `apply(double, 5)`) into a 0-payload constructor of its defunctionalized variant `__Fn_N`.
    /// Deduplicates by `FnId`, so `double == double` is always `true`.
    pub(super) fn lower_fn_ref_expr(
        &mut self,
        fn_id: FnId,
        params: Vec<Ty>,
        ret: Ty,
        span: Span,
    ) -> ir::Expr {
        let fn_ty = self.intern_fn_type(params.clone(), ret, span);
        let idx = self.fn_type_index(fn_ty).expect("interned fn type");
        let type_id = self.fn_types[idx].type_id;

        if let Some(&existing_ctor) = self.fn_types[idx].fn_ref_ctors.get(&fn_id) {
            return self.mk(ir::ExprKind::Ctor(type_id, existing_ctor, Vec::new()), fn_ty, span);
        }

        let ctor_idx = self.fn_types[idx].arms.len() as u32;
        let ir_span = self.sp(span);
        let fn_name = self.program.fns[fn_id.index()].name.clone();

        let TypeDefKind::Variant(ctors) = &mut self.program.types[type_id.index()].kind else {
            unreachable!("fn type is a variant");
        };
        ctors.push(ir::Ctor {
            name: format!("__FnRef_{ctor_idx}_{}", fn_name.replace("::", "_")),
            fields: Vec::new(),
            span: ir_span,
        });

        // Build arm locals [p0..pk] and body `Call(fn_id, [Local(0)..Local(k-1)])`.
        let mut arm_locals = Vec::with_capacity(params.len());
        let mut call_args = Vec::with_capacity(params.len());
        for (i, &pty) in params.iter().enumerate() {
            let lid = LocalId(i as u32);
            arm_locals.push(ir::Local { name: format!("__p{i}"), ty: pty, span: ir_span });
            call_args.push(ir::Expr { kind: ir::ExprKind::Local(lid), ty: pty, span: ir_span });
        }
        let body = ir::Expr { kind: ir::ExprKind::Call(fn_id, call_args), ty: ret, span: ir_span };

        self.fn_types[idx].fn_ref_ctors.insert(fn_id, ctor_idx);
        self.fn_types[idx].arms.push(ClosureArm {
            ctor_idx,
            param_count: params.len(),
            capture_count: 0,
            locals: arm_locals,
            body,
        });

        self.mk(ir::ExprKind::Ctor(type_id, ctor_idx, Vec::new()), fn_ty, span)
    }

    /// Lowers a call `callee_ir(args..)` where `callee_ir` evaluates to a defunctionalized
    /// function value `__Fn_N`, emitting `Call(__apply_N, [callee_ir, arg0, ..])`.
    pub(super) fn lower_fn_value_call(
        &mut self,
        b: &mut Body,
        callee_ir: ir::Expr,
        args: &[ast::Arg],
        span: Span,
    ) -> R<ir::Expr> {
        let Some(idx) = self.fn_type_index(callee_ir.ty) else {
            return err(span, "only a function can be called");
        };
        let (apply_fn, params, ret) = {
            let entry = &self.fn_types[idx];
            (entry.apply_fn, entry.sig.params.clone(), entry.sig.ret)
        };
        let mut lowered = Vec::with_capacity(1 + args.len());
        lowered.push(callee_ir);
        lowered.extend(self.call_args(b, args, &params, "function value", span)?);
        Ok(self.mk(ir::ExprKind::Call(apply_fn, lowered), ret, span))
    }

    /// Emits `Call(__apply_N, [callee_ir, arg_irs..])` for already-lowered IR arguments.
    pub(super) fn lower_fn_value_call_ir(
        &self,
        callee_ir: ir::Expr,
        arg_irs: Vec<ir::Expr>,
        span: Span,
    ) -> ir::Expr {
        let idx = self.fn_type_index(callee_ir.ty).expect("fn value");
        let entry = &self.fn_types[idx];
        let mut lowered = Vec::with_capacity(1 + arg_irs.len());
        lowered.push(callee_ir);
        lowered.extend(arg_irs);
        self.mk(ir::ExprKind::Call(entry.apply_fn, lowered), entry.sig.ret, span)
    }

    /// Lowers a callable argument (a closure `fn(x) { ... }` / `|x| ...`, a named function
    /// `double`, a monomorphized generic function `id::<Int>`, or a local/field of function type)
    /// given expected parameter types `param_tys` and optional return type `ret_hint`.
    /// Returns `(fn_value_expr, return_ty)`.
    pub(super) fn lower_callable_arg(
        &mut self,
        b: &mut Body,
        arg: &Expr,
        param_tys: &[Ty],
        ret_hint: Option<Ty>,
    ) -> R<(ir::Expr, Ty)> {
        let span = arg.span;
        let lowered = match &arg.kind {
            ast::ExprKind::Closure { style, params, ret, body } => {
                if *style == ast::ClosureStyle::Pipe {
                    return err(span, super::PIPE_CLOSURE_ERR);
                }
                self.lower_closure_expr_hints(
                    b,
                    params,
                    ret.as_ref(),
                    body,
                    Some(param_tys),
                    ret_hint,
                    span,
                )?
            }
            ast::ExprKind::Path(path) => {
                // First check locals (could hold a `fn(...) -> ...` value).
                if let [name] = path.segments.as_slice()
                    && let Some(local) = b.lookup(&name.text)
                {
                    let ty = b.ty(local);
                    self.mk(ir::ExprKind::Local(local), ty, span)
                } else {
                    // Check named pure functions even when `ret_hint` is `None`.
                    let key = self.qualify(path);
                    if let Some(super::Callable::Fn { id, params, ret }) =
                        self.callables.get(&key).cloned()
                    {
                        self.lower_fn_ref_expr(id, params, ret, span)
                    } else if self.generic_fns.contains_key(&key) {
                        // Try to instantiate generic `fn` from `param_tys` + `ret_hint`!
                        self.instantiate_generic_fn_as_value(&key, param_tys, ret_hint, span)?
                    } else {
                        let want =
                            ret_hint.map(|r| self.intern_fn_type(param_tys.to_vec(), r, span));
                        self.expr(b, arg, want)?
                    }
                }
            }
            _ => {
                let want = ret_hint.map(|r| self.intern_fn_type(param_tys.to_vec(), r, span));
                self.expr(b, arg, want)?
            }
        };
        let Some(idx) = self.fn_type_index(lowered.ty) else {
            return err(span, format!("expected a function, found {}", self.show(lowered.ty)));
        };
        let sig = self.fn_types[idx].sig.clone();
        if sig.params.len() != param_tys.len() {
            return err(
                span,
                format!(
                    "expected a function of {} parameter(s), found {}",
                    param_tys.len(),
                    sig.params.len()
                ),
            );
        }
        for (&got, &want_p) in sig.params.iter().zip(param_tys.iter()) {
            self.expect_ty(got, want_p, span)?;
        }
        if let Some(rh) = ret_hint {
            self.expect_ty(sig.ret, rh, span)?;
        }
        Ok((lowered, sig.ret))
    }

    /// Populates every synthetic `__apply_N` function body with a `match` over all lowered
    /// closures & function references of that signature. Must run BEFORE `mark_recursion()`.
    pub(super) fn finalize_fn_types(&mut self) {
        let entries = std::mem::take(&mut self.fn_types);
        for mut entry in entries {
            let type_id = entry.type_id;
            let apply_fn = entry.apply_fn;
            let ret_ty = entry.sig.ret;
            let param_count = entry.sig.params.len();
            let ir_span = self.program.fns[apply_fn.index()].span;

            let mut locals = std::mem::take(&mut self.program.fns[apply_fn.index()].locals);

            let func_body = if entry.arms.len() == 1 && entry.arms[0].capture_count == 0 {
                // Single-constructor, zero-capture function type: skip the `Match` tag dispatch
                // completely and inline the lone closure body directly as `__apply_N`'s body.
                let mut arm = entry.arms.pop().unwrap();
                let mut map = Vec::with_capacity(arm.locals.len());
                for i in 0..arm.param_count {
                    map.push(LocalId((1 + i) as u32));
                }
                for loc in arm.locals.into_iter().skip(arm.param_count) {
                    let new_id = LocalId(locals.len() as u32);
                    locals.push(loc);
                    map.push(new_id);
                }
                remap_expr(&mut arm.body, &map);
                arm.body
            } else {
                let arms = if entry.arms.is_empty() {
                    // Signature was declared (e.g. in an unused helper) with zero constructed values.
                    // Give the variant a single uninhabited constructor and an unreachable self-call
                    // so `Program::validate()` sees a valid non-empty variant and exhaustive match.
                    if let TypeDefKind::Variant(ctors) =
                        &mut self.program.types[type_id.index()].kind
                    {
                        ctors.push(ir::Ctor {
                            name: "__Empty".to_owned(),
                            fields: Vec::new(),
                            span: ir_span,
                        });
                    }
                    let self_args: Vec<ir::Expr> = (0..=param_count)
                        .map(|i| ir::Expr {
                            kind: ir::ExprKind::Local(LocalId(i as u32)),
                            ty: locals[i].ty,
                            span: ir_span,
                        })
                        .collect();
                    vec![(
                        ir::Pattern::Ctor(type_id, 0, Vec::new()),
                        ir::Expr {
                            kind: ir::ExprKind::Call(apply_fn, self_args),
                            ty: ret_ty,
                            span: ir_span,
                        },
                    )]
                } else {
                    let mut match_arms = Vec::with_capacity(entry.arms.len());
                    for mut arm in entry.arms {
                        // Build LocalId remap table for this arm:
                        //   0..arm.param_count               -> 1..(1 + arm.param_count) (apply_fn params)
                        //   arm.param_count..arm.locals.len() -> fresh locals appended to `locals`
                        let mut map = Vec::with_capacity(arm.locals.len());
                        for i in 0..arm.param_count {
                            map.push(LocalId((1 + i) as u32));
                        }
                        let mut cap_patterns = Vec::with_capacity(arm.capture_count);
                        for (offset, loc) in
                            arm.locals.into_iter().skip(arm.param_count).enumerate()
                        {
                            let new_id = LocalId(locals.len() as u32);
                            locals.push(loc);
                            map.push(new_id);
                            if offset < arm.capture_count {
                                cap_patterns.push(ir::Pattern::Bind(new_id));
                            }
                        }
                        remap_expr(&mut arm.body, &map);
                        let pat = ir::Pattern::Ctor(type_id, arm.ctor_idx, cap_patterns);
                        match_arms.push((pat, arm.body));
                    }
                    match_arms
                };

                let scrutinee =
                    ir::Expr { kind: ir::ExprKind::Local(LocalId(0)), ty: entry.ty, span: ir_span };
                ir::Expr {
                    kind: ir::ExprKind::Match { scrutinee: Box::new(scrutinee), arms },
                    ty: ret_ty,
                    span: ir_span,
                }
            };

            let func = &mut self.program.fns[apply_fn.index()];
            func.locals = locals;
            func.body = func_body;
        }
    }
}

fn collect_used_locals(e: &ir::Expr, out: &mut std::collections::HashSet<LocalId>) {
    e.visit(&mut |node| {
        if let ir::ExprKind::Local(id) = node.kind {
            out.insert(id);
        }
    });
}

fn remap_expr(e: &mut ir::Expr, map: &[LocalId]) {
    use ir::ExprKind as K;
    match &mut e.kind {
        K::Bool(_)
        | K::Int(_)
        | K::Atom(_, _)
        | K::Const(_)
        | K::BitVec(_)
        | K::Float(_)
        | K::Rational(_)
        | K::Char(_)
        | K::Str(_) => {}
        K::Local(id) => *id = map[id.index()],
        K::Field(x, _) | K::Component(x, _) | K::Unary(_, x) => remap_expr(x, map),
        K::Index(a, b) | K::Binary(_, a, b) => {
            remap_expr(a, map);
            remap_expr(b, map);
        }
        K::Builtin(_, xs)
        | K::Call(_, xs)
        | K::Struct(_, xs)
        | K::Ctor(_, _, xs)
        | K::Tuple(xs)
        | K::Set(xs)
        | K::Seq(xs)
        | K::Enabled(_, xs) => {
            for x in xs {
                remap_expr(x, map);
            }
        }
        K::Map(ps) => {
            for (k, v) in ps {
                remap_expr(k, map);
                remap_expr(v, map);
            }
        }
        K::If { cond, then, otherwise } => {
            remap_expr(cond, map);
            remap_expr(then, map);
            remap_expr(otherwise, map);
        }
        K::Match { scrutinee, arms } => {
            remap_expr(scrutinee, map);
            for (pat, body) in arms {
                remap_pattern(pat, map);
                remap_expr(body, map);
            }
        }
        K::Let { local, value, body } => {
            *local = map[local.index()];
            remap_expr(value, map);
            remap_expr(body, map);
        }
        K::Update { base, updates } => {
            remap_expr(base, map);
            for (steps, val) in updates {
                for step in steps {
                    if let ir::PathStep::Index(idx) = step {
                        remap_expr(idx, map);
                    }
                }
                remap_expr(val, map);
            }
        }
        K::Quant { binders, body, .. } => {
            for (lid, dom) in binders {
                *lid = map[lid.index()];
                remap_domain(dom, map);
            }
            remap_expr(body, map);
        }
        K::Choose { local, domain, body } => {
            *local = map[local.index()];
            remap_domain(domain, map);
            remap_expr(body, map);
        }
        K::SetOf { binders, filter, value } => {
            for (lid, dom) in binders {
                *lid = map[lid.index()];
                remap_domain(dom, map);
            }
            if let Some(f) = filter {
                remap_expr(f, map);
            }
            remap_expr(value, map);
        }
        K::MapOf { local, domain, value } => {
            *local = map[local.index()];
            remap_domain(domain, map);
            remap_expr(value, map);
        }
    }
}

fn remap_domain(d: &mut ir::Domain, map: &[LocalId]) {
    if let ir::Domain::Set(e) = d {
        remap_expr(e, map);
    }
}

fn remap_pattern(p: &mut ir::Pattern, map: &[LocalId]) {
    use ir::Pattern as P;
    match p {
        P::Wild
        | P::Bool(_)
        | P::Int(_)
        | P::Atom(_, _)
        | P::BitVec(_)
        | P::Float(_)
        | P::Rational(_)
        | P::Char(_)
        | P::Str(_) => {}
        P::Bind(id) => *id = map[id.index()],
        P::Ctor(_, _, ps) | P::Struct(_, ps) | P::Tuple(ps) | P::Or(ps) => {
            for sub in ps {
                remap_pattern(sub, map);
            }
        }
    }
}

/// Collects all identifier names bound by an AST pattern (used to avoid capturing shadowed locals).
pub(super) fn pattern_bound_names<'a>(
    p: &'a ast::Pattern,
    out: &mut std::collections::HashSet<&'a str>,
) {
    match &p.kind {
        ast::PatternKind::Path(path) if path.segments.len() == 1 => {
            out.insert(path.segments[0].text.as_str());
        }
        ast::PatternKind::Tuple(ps) | ast::PatternKind::Or(ps) => {
            for sub in ps {
                pattern_bound_names(sub, out);
            }
        }
        ast::PatternKind::Positional(_, items) => {
            for sub in items {
                pattern_bound_names(sub, out);
            }
        }
        ast::PatternKind::Named { fields, .. } => {
            for (ident, sub) in fields {
                match sub {
                    Some(sub) => pattern_bound_names(sub, out),
                    None => {
                        out.insert(ident.text.strip_prefix('#').unwrap_or(ident.text.as_str()));
                    }
                }
            }
        }
        _ => {}
    }
}
