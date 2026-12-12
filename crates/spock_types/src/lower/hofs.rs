//! Built-in higher-order collection methods (`.map`, `.filter`, `.fold`, `.flat_map`, `.any`,
//! `.all`, `.find`, `.count`, `.map_values`), `Option`/`Result` combinators, and relational /
//! transitive-closure operations on `Set<(A, B)>` / `Set<(A, A)>` (`.domain`, `.range`,
//! `.transpose`, `.join`, `.closure`, `.rclosure`, `.reachable`).
//!
//! Everything lowers cleanly to existing `spock_ir` primitives (`SetOf`, `MapOf`, `Quant`,
//! `Match`, and cached recursive helper `ir::Function`s), requiring zero IR/VM/JIT/SMT changes.

use spock_ir::{
    self as ir, BinOp, Builtin as B, ExprKind as K, FnId, LocalId, Pattern as P, Ty, Type, TypeId,
};
use spock_syntax::{Span, ast};

use super::{Body, Ctx, Lowerer, R, err};

/// Result of lowering a HOF callback application.
///
/// When the callback is a literal `fn(...) { ... }` closure eligible for beta-reduction, `prelude`
/// is `None` and `expr` is the directly inlined IR body (zero `__Fn_N` allocation / `__apply_N`
/// dispatch). Otherwise `prelude` holds the hoisted `let __hof_f = <fn_val>` binding evaluated
/// once outside the comprehension/quantifier/match.
struct HofCall {
    prelude: Option<(LocalId, ir::Expr)>,
    expr: ir::Expr,
    ret_ty: Ty,
}

impl<'a> Lowerer<'a> {
    /// Applies a HOF callback AST expression `callee` to already-lowered IR arguments `arg_irs`.
    ///
    /// **Beta-reduction optimization**: literal `fn(...) { body }` closures (without `?` inside
    /// `body` and without a parameter shadowing `self`) are inlined directly by binding each
    /// parameter pattern to its corresponding `arg_ir` (strict call-by-value, left-to-right,
    /// inside a pure `Ctx::Fn` scope). All other callables (named functions, locals, complex
    /// expressions, or closures containing `?`) fall back to defunctionalized calls.
    fn lower_hof_call(
        &mut self,
        b: &mut Body,
        callee: &ast::Expr,
        param_tys: &[Ty],
        ret_hint: Option<Ty>,
        arg_irs: Vec<ir::Expr>,
        span: Span,
    ) -> R<HofCall> {
        if let ast::ExprKind::Closure { style, params, ret, body } = &callee.kind {
            if *style == ast::ClosureStyle::Pipe {
                return err(callee.span, super::PIPE_CLOSURE_ERR);
            }
            let mut param_names = std::collections::HashSet::new();
            for p in params {
                super::defunc::pattern_bound_names(&p.pattern, &mut param_names);
            }
            let shadows_self = b.has_self && param_names.contains("self");
            if !super::try_op::expr_has_try(body) && !shadows_self {
                if params.len() != param_tys.len() {
                    return err(
                        callee.span,
                        format!(
                            "expected a function of {} parameter(s), found {}",
                            param_tys.len(),
                            params.len()
                        ),
                    );
                }
                for (p, &want_ty) in params.iter().zip(param_tys) {
                    if let Some(t) = &p.ty {
                        let got = self.ty(t)?;
                        self.expect_ty(got, want_ty, p.span)?;
                    }
                }
                let explicit_ret = match ret {
                    Some(r) => Some(self.ty(r)?),
                    None => None,
                };
                let want_ret = match (explicit_ret, ret_hint) {
                    (Some(exp), Some(expected)) => {
                        self.expect_ty(exp, expected, ret.as_ref().unwrap().span)?;
                        Some(expected)
                    }
                    (Some(exp), None) => Some(exp),
                    (None, Some(expected)) => Some(expected),
                    (None, None) => None,
                };

                b.enter();
                let saved_ctx = b.ctx;
                b.ctx = Ctx::Fn;
                let res = (|| -> R<(ir::Expr, Ty)> {
                    let mut param_lets = Vec::new();
                    for ((p, &pty), arg_ir) in params.iter().zip(param_tys).zip(arg_irs) {
                        let arg_ir = self.coerce_expr(b, arg_ir, pty);
                        param_lets.extend(self.let_pattern(b, &p.pattern, arg_ir, p.span)?);
                    }
                    let lowered_body = self.expr(b, body, want_ret)?;
                    let lowered_body = super::with_lets(param_lets, lowered_body);
                    let ret_ty = match want_ret {
                        Some(expected) => {
                            self.expect_ty(lowered_body.ty, expected, body.span)?;
                            expected
                        }
                        None => lowered_body.ty,
                    };
                    let coerced = self.coerce_expr(b, lowered_body, ret_ty);
                    Ok((coerced, ret_ty))
                })();
                b.ctx = saved_ctx;
                b.leave();
                let (expr, ret_ty) = res?;
                return Ok(HofCall { prelude: None, expr, ret_ty });
            }
        }

        let (f_val, ret_ty) = self.lower_callable_arg(b, callee, param_tys, ret_hint)?;
        let f_local = b.fresh("__hof_f", f_val.ty, span);
        let applied =
            self.lower_fn_value_call_ir(self.mk(K::Local(f_local), f_val.ty, span), arg_irs, span);
        Ok(HofCall { prelude: Some((f_local, f_val)), expr: applied, ret_ty })
    }

    fn wrap_hof_prelude(
        &self,
        prelude: Option<(LocalId, ir::Expr)>,
        body: ir::Expr,
        span: Span,
    ) -> ir::Expr {
        match prelude {
            Some((local, value)) => {
                let ty = body.ty;
                self.mk(K::Let { local, value: Box::new(value), body: Box::new(body) }, ty, span)
            }
            None => body,
        }
    }

    /// Evaluates `recv` strictly before `prelude` (if any) to preserve left-to-right
    /// receiver-then-argument evaluation order. Zero overhead when `prelude` is `None`.
    fn with_hof_recv(
        &self,
        b: &mut Body,
        recv: ir::Expr,
        prelude: Option<(LocalId, ir::Expr)>,
        span: Span,
        build: impl FnOnce(ir::Expr) -> ir::Expr,
    ) -> ir::Expr {
        match prelude {
            None => build(recv),
            Some((f_local, f_val)) => {
                let recv_ty = recv.ty;
                let recv_local = b.fresh("__hof_recv", recv_ty, span);
                let body = build(self.mk(K::Local(recv_local), recv_ty, span));
                let ty = body.ty;
                let inner = self.mk(
                    K::Let { local: f_local, value: Box::new(f_val), body: Box::new(body) },
                    ty,
                    span,
                );
                self.mk(
                    K::Let { local: recv_local, value: Box::new(recv), body: Box::new(inner) },
                    ty,
                    span,
                )
            }
        }
    }

    /// Built-in methods on `Option<T>`.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn option_method(
        &mut self,
        b: &mut Body,
        recv: ir::Expr,
        opt_id: TypeId,
        inner: Ty,
        method: &ast::Ident,
        args: &[ast::Arg],
        span: Span,
    ) -> R<Option<ir::Expr>> {
        let bool_ty = self.bool_ty();
        match method.text.as_str() {
            "is_some" => {
                if !args.is_empty() {
                    return err(span, "`is_some` takes no arguments");
                }
                let arms = vec![
                    (P::Ctor(opt_id, 0, vec![]), self.mk(K::Bool(false), bool_ty, span)),
                    (P::Ctor(opt_id, 1, vec![P::Wild]), self.mk(K::Bool(true), bool_ty, span)),
                ];
                Ok(Some(self.mk(K::Match { scrutinee: Box::new(recv), arms }, bool_ty, span)))
            }
            "is_none" => {
                if !args.is_empty() {
                    return err(span, "`is_none` takes no arguments");
                }
                let arms = vec![
                    (P::Ctor(opt_id, 0, vec![]), self.mk(K::Bool(true), bool_ty, span)),
                    (P::Ctor(opt_id, 1, vec![P::Wild]), self.mk(K::Bool(false), bool_ty, span)),
                ];
                Ok(Some(self.mk(K::Match { scrutinee: Box::new(recv), arms }, bool_ty, span)))
            }
            "unwrap_or" => {
                let mut lowered = self.call_args(b, args, &[inner], "unwrap_or", span)?;
                let default = lowered.pop().expect("one arg");
                let v = b.fresh("__opt_v", inner, span);
                let arms = vec![
                    (P::Ctor(opt_id, 0, vec![]), default),
                    (P::Ctor(opt_id, 1, vec![P::Bind(v)]), self.mk(K::Local(v), inner, span)),
                ];
                Ok(Some(self.mk(K::Match { scrutinee: Box::new(recv), arms }, inner, span)))
            }
            "map" => {
                self.positional(args)?;
                let [arg] = args else { return err(span, "`map` takes one function argument") };
                let v = b.fresh("__opt_v", inner, span);
                let call = self.lower_hof_call(
                    b,
                    &arg.value,
                    &[inner],
                    None,
                    vec![self.mk(K::Local(v), inner, span)],
                    span,
                )?;
                let out_ty = self.option(call.ret_ty);
                let Type::Def(out_id) = *self.program.ty(out_ty) else { unreachable!() };
                let arms = vec![
                    (P::Ctor(opt_id, 0, vec![]), self.mk(K::Ctor(out_id, 0, vec![]), out_ty, span)),
                    (
                        P::Ctor(opt_id, 1, vec![P::Bind(v)]),
                        self.mk(K::Ctor(out_id, 1, vec![call.expr]), out_ty, span),
                    ),
                ];
                Ok(Some(self.with_hof_recv(b, recv, call.prelude, span, |r| {
                    self.mk(K::Match { scrutinee: Box::new(r), arms }, out_ty, span)
                })))
            }
            "and_then" => {
                self.positional(args)?;
                let [arg] = args else {
                    return err(span, "`and_then` takes one function argument");
                };
                let v = b.fresh("__opt_v", inner, span);
                let call = self.lower_hof_call(
                    b,
                    &arg.value,
                    &[inner],
                    None,
                    vec![self.mk(K::Local(v), inner, span)],
                    span,
                )?;
                let out_ty = call.ret_ty;
                let Type::Def(out_id) = *self.program.ty(out_ty) else {
                    return err(
                        arg.value.span,
                        format!(
                            "`and_then` callback must return `Option<U>`, found {}",
                            self.show(out_ty)
                        ),
                    );
                };
                if !self.option_inner.contains_key(&out_id) {
                    return err(
                        arg.value.span,
                        format!(
                            "`and_then` callback must return `Option<U>`, found {}",
                            self.show(out_ty)
                        ),
                    );
                }
                let arms = vec![
                    (P::Ctor(opt_id, 0, vec![]), self.mk(K::Ctor(out_id, 0, vec![]), out_ty, span)),
                    (P::Ctor(opt_id, 1, vec![P::Bind(v)]), call.expr),
                ];
                Ok(Some(self.with_hof_recv(b, recv, call.prelude, span, |r| {
                    self.mk(K::Match { scrutinee: Box::new(r), arms }, out_ty, span)
                })))
            }
            "filter" => {
                self.positional(args)?;
                let [arg] = args else { return err(span, "`filter` takes one predicate argument") };
                let opt_ty = recv.ty;
                let v = b.fresh("__opt_v", inner, span);
                let v_ref = self.mk(K::Local(v), inner, span);
                let call = self.lower_hof_call(
                    b,
                    &arg.value,
                    &[inner],
                    Some(bool_ty),
                    vec![v_ref.clone()],
                    span,
                )?;
                let none_e = self.mk(K::Ctor(opt_id, 0, vec![]), opt_ty, span);
                let some_e = self.mk(K::Ctor(opt_id, 1, vec![v_ref]), opt_ty, span);
                let body = self.mk(
                    K::If {
                        cond: Box::new(call.expr),
                        then: Box::new(some_e),
                        otherwise: Box::new(none_e.clone()),
                    },
                    opt_ty,
                    span,
                );
                let arms = vec![
                    (P::Ctor(opt_id, 0, vec![]), none_e),
                    (P::Ctor(opt_id, 1, vec![P::Bind(v)]), body),
                ];
                Ok(Some(self.with_hof_recv(b, recv, call.prelude, span, |r| {
                    self.mk(K::Match { scrutinee: Box::new(r), arms }, opt_ty, span)
                })))
            }
            _ => Ok(None),
        }
    }

    /// Built-in methods on `Result<T, E>`.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn result_method(
        &mut self,
        b: &mut Body,
        recv: ir::Expr,
        res_id: TypeId,
        ok_ty: Ty,
        err_ty: Ty,
        method: &ast::Ident,
        args: &[ast::Arg],
        span: Span,
    ) -> R<Option<ir::Expr>> {
        let bool_ty = self.bool_ty();
        match method.text.as_str() {
            "is_ok" => {
                if !args.is_empty() {
                    return err(span, "`is_ok` takes no arguments");
                }
                let arms = vec![
                    (P::Ctor(res_id, 0, vec![P::Wild]), self.mk(K::Bool(true), bool_ty, span)),
                    (P::Ctor(res_id, 1, vec![P::Wild]), self.mk(K::Bool(false), bool_ty, span)),
                ];
                Ok(Some(self.mk(K::Match { scrutinee: Box::new(recv), arms }, bool_ty, span)))
            }
            "is_err" => {
                if !args.is_empty() {
                    return err(span, "`is_err` takes no arguments");
                }
                let arms = vec![
                    (P::Ctor(res_id, 0, vec![P::Wild]), self.mk(K::Bool(false), bool_ty, span)),
                    (P::Ctor(res_id, 1, vec![P::Wild]), self.mk(K::Bool(true), bool_ty, span)),
                ];
                Ok(Some(self.mk(K::Match { scrutinee: Box::new(recv), arms }, bool_ty, span)))
            }
            "unwrap_or" => {
                let mut lowered = self.call_args(b, args, &[ok_ty], "unwrap_or", span)?;
                let default = lowered.pop().expect("one arg");
                let v = b.fresh("__res_v", ok_ty, span);
                let arms = vec![
                    (P::Ctor(res_id, 0, vec![P::Bind(v)]), self.mk(K::Local(v), ok_ty, span)),
                    (P::Ctor(res_id, 1, vec![P::Wild]), default),
                ];
                Ok(Some(self.mk(K::Match { scrutinee: Box::new(recv), arms }, ok_ty, span)))
            }
            "map" => {
                self.positional(args)?;
                let [arg] = args else { return err(span, "`map` takes one function argument") };
                let v = b.fresh("__res_v", ok_ty, span);
                let e = b.fresh("__res_e", err_ty, span);
                let call = self.lower_hof_call(
                    b,
                    &arg.value,
                    &[ok_ty],
                    None,
                    vec![self.mk(K::Local(v), ok_ty, span)],
                    span,
                )?;
                let out_ty = self.result(call.ret_ty, err_ty);
                let Type::Def(out_id) = *self.program.ty(out_ty) else { unreachable!() };
                let arms = vec![
                    (
                        P::Ctor(res_id, 0, vec![P::Bind(v)]),
                        self.mk(K::Ctor(out_id, 0, vec![call.expr]), out_ty, span),
                    ),
                    (
                        P::Ctor(res_id, 1, vec![P::Bind(e)]),
                        self.mk(
                            K::Ctor(out_id, 1, vec![self.mk(K::Local(e), err_ty, span)]),
                            out_ty,
                            span,
                        ),
                    ),
                ];
                Ok(Some(self.with_hof_recv(b, recv, call.prelude, span, |r| {
                    self.mk(K::Match { scrutinee: Box::new(r), arms }, out_ty, span)
                })))
            }
            "map_err" => {
                self.positional(args)?;
                let [arg] = args else { return err(span, "`map_err` takes one function argument") };
                let v = b.fresh("__res_v", ok_ty, span);
                let e = b.fresh("__res_e", err_ty, span);
                let call = self.lower_hof_call(
                    b,
                    &arg.value,
                    &[err_ty],
                    None,
                    vec![self.mk(K::Local(e), err_ty, span)],
                    span,
                )?;
                let out_ty = self.result(ok_ty, call.ret_ty);
                let Type::Def(out_id) = *self.program.ty(out_ty) else { unreachable!() };
                let arms = vec![
                    (
                        P::Ctor(res_id, 0, vec![P::Bind(v)]),
                        self.mk(
                            K::Ctor(out_id, 0, vec![self.mk(K::Local(v), ok_ty, span)]),
                            out_ty,
                            span,
                        ),
                    ),
                    (
                        P::Ctor(res_id, 1, vec![P::Bind(e)]),
                        self.mk(K::Ctor(out_id, 1, vec![call.expr]), out_ty, span),
                    ),
                ];
                Ok(Some(self.with_hof_recv(b, recv, call.prelude, span, |r| {
                    self.mk(K::Match { scrutinee: Box::new(r), arms }, out_ty, span)
                })))
            }
            "and_then" => {
                self.positional(args)?;
                let [arg] = args else {
                    return err(span, "`and_then` takes one function argument");
                };
                let v = b.fresh("__res_v", ok_ty, span);
                let e = b.fresh("__res_e", err_ty, span);
                let call = self.lower_hof_call(
                    b,
                    &arg.value,
                    &[ok_ty],
                    None,
                    vec![self.mk(K::Local(v), ok_ty, span)],
                    span,
                )?;
                let out_ty = call.ret_ty;
                let Type::Def(out_id) = *self.program.ty(out_ty) else {
                    return err(
                        arg.value.span,
                        format!(
                            "`and_then` callback must return `Result<U, {}>`, found {}",
                            self.show(err_ty),
                            self.show(out_ty)
                        ),
                    );
                };
                let Some(&(_, got_err)) = self.result_types.get(&out_id) else {
                    return err(
                        arg.value.span,
                        format!(
                            "`and_then` callback must return `Result<U, {}>`, found {}",
                            self.show(err_ty),
                            self.show(out_ty)
                        ),
                    );
                };
                if got_err != err_ty {
                    return err(
                        arg.value.span,
                        format!(
                            "`and_then` callback error type {} doesn't match {}",
                            self.show(got_err),
                            self.show(err_ty)
                        ),
                    );
                }
                let arms = vec![
                    (P::Ctor(res_id, 0, vec![P::Bind(v)]), call.expr),
                    (
                        P::Ctor(res_id, 1, vec![P::Bind(e)]),
                        self.mk(
                            K::Ctor(out_id, 1, vec![self.mk(K::Local(e), err_ty, span)]),
                            out_ty,
                            span,
                        ),
                    ),
                ];
                Ok(Some(self.with_hof_recv(b, recv, call.prelude, span, |r| {
                    self.mk(K::Match { scrutinee: Box::new(r), arms }, out_ty, span)
                })))
            }
            _ => Ok(None),
        }
    }

    /// Higher-order and relational methods on `Set<T>`.
    pub(super) fn set_hof_or_rel_method(
        &mut self,
        b: &mut Body,
        recv: ir::Expr,
        elem: Ty,
        method: &ast::Ident,
        args: &[ast::Arg],
        span: Span,
    ) -> R<Option<ir::Expr>> {
        let bool_ty = self.bool_ty();
        let int_ty = self.int_ty();
        match method.text.as_str() {
            "map" => {
                self.positional(args)?;
                let [arg] = args else { return err(span, "`map` takes one function argument") };
                // Fuse `s.filter(p).map(f)` / `{ x for x: T }.map(f)` into a single `SetOf`
                // so chained HOF pipelines allocate zero intermediate sets.
                let can_fuse = matches!(arg.value.kind, ast::ExprKind::Closure { .. });
                let fused = if can_fuse {
                    match &recv.kind {
                        K::SetOf { value, binders, filter }
                            if binders.len() == 1
                                && matches!(value.kind, K::Local(v) if v == binders[0].0) =>
                        {
                            Some((binders[0].0, filter.is_some()))
                        }
                        _ => None,
                    }
                } else {
                    None
                };
                let x = fused.map(|(v, _)| v).unwrap_or_else(|| b.fresh("__set_x", elem, span));
                let call = self.lower_hof_call(
                    b,
                    &arg.value,
                    &[elem],
                    None,
                    vec![self.mk(K::Local(x), elem, span)],
                    span,
                )?;
                let out_ty = self.intern(Type::Set(call.ret_ty));
                if fused.is_some() && call.prelude.is_none() {
                    let K::SetOf { binders, filter, .. } = recv.kind else { unreachable!() };
                    return Ok(Some(self.mk(
                        K::SetOf { value: Box::new(call.expr), binders, filter },
                        out_ty,
                        span,
                    )));
                }
                let outer_x = if fused.is_some() { b.fresh("__set_x", elem, span) } else { x };
                let body = if outer_x != x {
                    self.mk(
                        K::Let {
                            local: x,
                            value: Box::new(self.mk(K::Local(outer_x), elem, span)),
                            body: Box::new(call.expr),
                        },
                        call.ret_ty,
                        span,
                    )
                } else {
                    call.expr
                };
                Ok(Some(self.with_hof_recv(b, recv, call.prelude, span, |r| {
                    self.mk(
                        K::SetOf {
                            value: Box::new(body),
                            binders: vec![(outer_x, ir::Domain::Set(r))],
                            filter: None,
                        },
                        out_ty,
                        span,
                    )
                })))
            }
            "filter" => {
                self.positional(args)?;
                let [arg] = args else { return err(span, "`filter` takes one predicate argument") };
                let can_fuse = matches!(arg.value.kind, ast::ExprKind::Closure { .. });
                let fused = if can_fuse {
                    match &recv.kind {
                        K::SetOf { value, binders, .. }
                            if binders.len() == 1
                                && matches!(value.kind, K::Local(v) if v == binders[0].0) =>
                        {
                            Some(binders[0].0)
                        }
                        _ => None,
                    }
                } else {
                    None
                };
                let x = fused.unwrap_or_else(|| b.fresh("__set_x", elem, span));
                let call = self.lower_hof_call(
                    b,
                    &arg.value,
                    &[elem],
                    Some(bool_ty),
                    vec![self.mk(K::Local(x), elem, span)],
                    span,
                )?;
                let out_ty = recv.ty;
                if fused.is_some() && call.prelude.is_none() {
                    let K::SetOf { value, binders, filter } = recv.kind else { unreachable!() };
                    let combined = match filter {
                        Some(prev) => self.mk(
                            K::Binary(ir::BinOp::And, prev, Box::new(call.expr)),
                            bool_ty,
                            span,
                        ),
                        None => call.expr,
                    };
                    return Ok(Some(self.mk(
                        K::SetOf { value, binders, filter: Some(Box::new(combined)) },
                        out_ty,
                        span,
                    )));
                }
                let outer_x = if fused.is_some() { b.fresh("__set_x", elem, span) } else { x };
                let pred = if outer_x != x {
                    self.mk(
                        K::Let {
                            local: x,
                            value: Box::new(self.mk(K::Local(outer_x), elem, span)),
                            body: Box::new(call.expr),
                        },
                        bool_ty,
                        span,
                    )
                } else {
                    call.expr
                };
                Ok(Some(self.with_hof_recv(b, recv, call.prelude, span, |r| {
                    self.mk(
                        K::SetOf {
                            value: Box::new(self.mk(K::Local(outer_x), elem, span)),
                            binders: vec![(outer_x, ir::Domain::Set(r))],
                            filter: Some(Box::new(pred)),
                        },
                        out_ty,
                        span,
                    )
                })))
            }
            "flat_map" => {
                self.positional(args)?;
                let [arg] = args else {
                    return err(span, "`flat_map` takes one function argument");
                };
                let x = b.fresh("__set_x", elem, span);
                let call = self.lower_hof_call(
                    b,
                    &arg.value,
                    &[elem],
                    None,
                    vec![self.mk(K::Local(x), elem, span)],
                    span,
                )?;
                let out_ty = call.ret_ty;
                let Type::Set(out_elem) = *self.program.ty(out_ty) else {
                    return err(
                        arg.value.span,
                        format!(
                            "`flat_map` on a `Set` must return a `Set<U>`, found {}",
                            self.show(out_ty)
                        ),
                    );
                };
                let y = b.fresh("__set_y", out_elem, span);
                Ok(Some(self.with_hof_recv(b, recv, call.prelude, span, |r| {
                    self.mk(
                        K::SetOf {
                            value: Box::new(self.mk(K::Local(y), out_elem, span)),
                            binders: vec![(x, ir::Domain::Set(r)), (y, ir::Domain::Set(call.expr))],
                            filter: None,
                        },
                        out_ty,
                        span,
                    )
                })))
            }
            "any" | "all" => {
                self.positional(args)?;
                let [arg] = args else {
                    return err(span, format!("`{}` takes one predicate argument", method.text));
                };
                // Fuse `{ x for x: T }.all(p)` / `{ x for x in s }.any(p)` directly into `Quant`.
                let can_fuse = matches!(arg.value.kind, ast::ExprKind::Closure { .. });
                let fused = if can_fuse {
                    match &recv.kind {
                        K::SetOf { value, binders, filter: None }
                            if binders.len() == 1
                                && matches!(value.kind, K::Local(v) if v == binders[0].0) =>
                        {
                            Some(binders[0].0)
                        }
                        _ => None,
                    }
                } else {
                    None
                };
                let x = fused.unwrap_or_else(|| b.fresh("__set_x", elem, span));
                let call = self.lower_hof_call(
                    b,
                    &arg.value,
                    &[elem],
                    Some(bool_ty),
                    vec![self.mk(K::Local(x), elem, span)],
                    span,
                )?;
                let exists = method.text == "any";
                if fused.is_some() && call.prelude.is_none() {
                    let K::SetOf { binders, .. } = recv.kind else { unreachable!() };
                    return Ok(Some(self.mk(
                        K::Quant { exists, binders, body: Box::new(call.expr) },
                        bool_ty,
                        span,
                    )));
                }
                let outer_x = if fused.is_some() { b.fresh("__set_x", elem, span) } else { x };
                let body = if outer_x != x {
                    self.mk(
                        K::Let {
                            local: x,
                            value: Box::new(self.mk(K::Local(outer_x), elem, span)),
                            body: Box::new(call.expr),
                        },
                        bool_ty,
                        span,
                    )
                } else {
                    call.expr
                };
                Ok(Some(self.with_hof_recv(b, recv, call.prelude, span, |r| {
                    self.mk(
                        K::Quant {
                            exists,
                            binders: vec![(outer_x, ir::Domain::Set(r))],
                            body: Box::new(body),
                        },
                        bool_ty,
                        span,
                    )
                })))
            }
            "count" => {
                let filtered = self
                    .set_hof_or_rel_method(
                        b,
                        recv,
                        elem,
                        &ast::Ident { text: "filter".into(), span: method.span },
                        args,
                        span,
                    )?
                    .expect("filter");
                Ok(Some(self.mk(K::Builtin(B::Len, vec![filtered]), int_ty, span)))
            }
            // Relational & transitive closure ops on `Set<(A, B)>` / `Set<(A, A)>`.
            "domain" => {
                if !args.is_empty() {
                    return err(span, "`domain` takes no arguments");
                }
                let (a, _) = self.expect_pair_elem(elem, "domain", method.span)?;
                let p = b.fresh("__rel_p", elem, span);
                let out_ty = self.intern(Type::Set(a));
                let proj =
                    self.mk(K::Component(Box::new(self.mk(K::Local(p), elem, span)), 0), a, span);
                Ok(Some(self.mk(
                    K::SetOf {
                        value: Box::new(proj),
                        binders: vec![(p, ir::Domain::Set(recv))],
                        filter: None,
                    },
                    out_ty,
                    span,
                )))
            }
            "range" => {
                if !args.is_empty() {
                    return err(span, "`range` takes no arguments");
                }
                let (_, b_ty) = self.expect_pair_elem(elem, "range", method.span)?;
                let p = b.fresh("__rel_p", elem, span);
                let out_ty = self.intern(Type::Set(b_ty));
                let proj = self.mk(
                    K::Component(Box::new(self.mk(K::Local(p), elem, span)), 1),
                    b_ty,
                    span,
                );
                Ok(Some(self.mk(
                    K::SetOf {
                        value: Box::new(proj),
                        binders: vec![(p, ir::Domain::Set(recv))],
                        filter: None,
                    },
                    out_ty,
                    span,
                )))
            }
            "transpose" => {
                if !args.is_empty() {
                    return err(span, "`transpose` takes no arguments");
                }
                let (a, b_ty) = self.expect_pair_elem(elem, "transpose", method.span)?;
                let p = b.fresh("__rel_p", elem, span);
                let swapped_elem = self.intern(Type::Tuple(vec![b_ty, a]));
                let out_ty = self.intern(Type::Set(swapped_elem));
                let p_ref = self.mk(K::Local(p), elem, span);
                let p1 = self.mk(K::Component(Box::new(p_ref.clone()), 1), b_ty, span);
                let p0 = self.mk(K::Component(Box::new(p_ref), 0), a, span);
                let pair = self.mk(K::Tuple(vec![p1, p0]), swapped_elem, span);
                Ok(Some(self.mk(
                    K::SetOf {
                        value: Box::new(pair),
                        binders: vec![(p, ir::Domain::Set(recv))],
                        filter: None,
                    },
                    out_ty,
                    span,
                )))
            }
            "join" => {
                let (a, b_ty) = self.expect_pair_elem(elem, "join", method.span)?;
                self.positional(args)?;
                let [arg] = args else { return err(span, "`join` takes one relation argument") };
                let rhs = self.expr(b, &arg.value, None)?;
                let Type::Set(rhs_elem) = *self.program.ty(rhs.ty) else {
                    return err(
                        arg.value.span,
                        format!("`join` expects a `Set<(_, _)>`, found {}", self.show(rhs.ty)),
                    );
                };
                let (b2, c) = self.expect_pair_elem(rhs_elem, "join", arg.value.span)?;
                self.expect_ty(b2, b_ty, arg.value.span)?;
                let out_elem = self.intern(Type::Tuple(vec![a, c]));
                let out_ty = self.intern(Type::Set(out_elem));
                let p = b.fresh("__rel_p", elem, span);
                let q = b.fresh("__rel_q", rhs_elem, span);
                let p_ref = self.mk(K::Local(p), elem, span);
                let q_ref = self.mk(K::Local(q), rhs_elem, span);
                let p0 = self.mk(K::Component(Box::new(p_ref.clone()), 0), a, span);
                let p1 = self.mk(K::Component(Box::new(p_ref), 1), b_ty, span);
                let q0 = self.mk(K::Component(Box::new(q_ref.clone()), 0), b2, span);
                let q1 = self.mk(K::Component(Box::new(q_ref), 1), c, span);
                let cond = self.mk(K::Binary(BinOp::Eq, Box::new(p1), Box::new(q0)), bool_ty, span);
                let pair = self.mk(K::Tuple(vec![p0, q1]), out_elem, span);
                Ok(Some(self.mk(
                    K::SetOf {
                        value: Box::new(pair),
                        binders: vec![(p, ir::Domain::Set(recv)), (q, ir::Domain::Set(rhs))],
                        filter: Some(Box::new(cond)),
                    },
                    out_ty,
                    span,
                )))
            }
            "closure" => {
                if !args.is_empty() {
                    return err(span, "`closure` takes no arguments");
                }
                let (a, b_ty) = self.expect_pair_elem(elem, "closure", method.span)?;
                self.expect_ty(b_ty, a, method.span)?;
                let rel_ty = recv.ty;
                let helper = self.intern_rel_closure_fn(a, elem, rel_ty, span);
                Ok(Some(self.mk(K::Call(helper, vec![recv]), rel_ty, span)))
            }
            "rclosure" => {
                let (a, b_ty) = self.expect_pair_elem(elem, "rclosure", method.span)?;
                self.expect_ty(b_ty, a, method.span)?;
                let set_a = self.intern(Type::Set(a));
                let mut lowered = self.call_args(b, args, &[set_a], "rclosure", span)?;
                let nodes = lowered.pop().expect("nodes arg");
                let rel_ty = recv.ty;
                let helper = self.intern_rel_closure_fn(a, elem, rel_ty, span);
                let tc = self.mk(K::Call(helper, vec![recv]), rel_ty, span);
                let n = b.fresh("__rel_n", a, span);
                let n_ref = self.mk(K::Local(n), a, span);
                let diag = self.mk(
                    K::SetOf {
                        value: Box::new(self.mk(K::Tuple(vec![n_ref.clone(), n_ref]), elem, span)),
                        binders: vec![(n, ir::Domain::Set(nodes))],
                        filter: None,
                    },
                    rel_ty,
                    span,
                );
                Ok(Some(self.mk(
                    K::Binary(BinOp::Union, Box::new(diag), Box::new(tc)),
                    rel_ty,
                    span,
                )))
            }
            "reachable" => {
                let (a, b_ty) = self.expect_pair_elem(elem, "reachable", method.span)?;
                self.expect_ty(b_ty, a, method.span)?;
                self.positional(args)?;
                let [arg] = args else {
                    return err(span, "`reachable` takes one starting node or set of nodes");
                };
                let set_a = self.intern(Type::Set(a));
                let expected_start =
                    matches!(&arg.value.kind, ast::ExprKind::Set(xs) if xs.is_empty())
                        .then_some(set_a);
                let start_ir = self.expr(b, &arg.value, expected_start)?;
                let frontier = if self.compatible(start_ir.ty, set_a) {
                    self.coerce_expr(b, start_ir, set_a)
                } else {
                    self.expect_ty(start_ir.ty, a, arg.value.span)?;
                    let single = self.coerce_expr(b, start_ir, a);
                    self.mk(K::Set(vec![single]), set_a, span)
                };
                let helper = self.intern_rel_reachable_fn(a, elem, recv.ty, set_a, span);
                Ok(Some(self.mk(K::Call(helper, vec![recv, frontier]), set_a, span)))
            }
            _ => Ok(None),
        }
    }

    /// Higher-order methods on `Seq<T>`.
    pub(super) fn seq_hof_method(
        &mut self,
        b: &mut Body,
        recv: ir::Expr,
        elem: Ty,
        method: &ast::Ident,
        args: &[ast::Arg],
        span: Span,
    ) -> R<Option<ir::Expr>> {
        let bool_ty = self.bool_ty();
        let int_ty = self.int_ty();
        match method.text.as_str() {
            "map" => {
                self.positional(args)?;
                let [arg] = args else { return err(span, "`map` takes one function argument") };
                let (f_val, out_elem) = self.lower_callable_arg(b, &arg.value, &[elem], None)?;
                let out_seq = self.intern(Type::Seq(out_elem));
                let helper = self.intern_seq_map_fn(recv.ty, elem, out_seq, f_val.ty, span);
                let xs_local = b.fresh("__seq_xs", recv.ty, span);
                let xs_ref = self.mk(K::Local(xs_local), recv.ty, span);
                let n = self.mk(K::Builtin(B::Len, vec![xs_ref.clone()]), int_ty, span);
                let zero = self.mk(K::Int(0), int_ty, span);
                let empty = self.mk(K::Seq(vec![]), out_seq, span);
                let call =
                    self.mk(K::Call(helper, vec![xs_ref, zero, n, empty, f_val]), out_seq, span);
                Ok(Some(self.mk(
                    K::Let { local: xs_local, value: Box::new(recv), body: Box::new(call) },
                    out_seq,
                    span,
                )))
            }
            "filter" => {
                self.positional(args)?;
                let [arg] = args else { return err(span, "`filter` takes one predicate argument") };
                let (pred, _) = self.lower_callable_arg(b, &arg.value, &[elem], Some(bool_ty))?;
                let seq_ty = recv.ty;
                let helper = self.intern_seq_filter_fn(seq_ty, elem, pred.ty, span);
                let xs_local = b.fresh("__seq_xs", seq_ty, span);
                let xs_ref = self.mk(K::Local(xs_local), seq_ty, span);
                let n = self.mk(K::Builtin(B::Len, vec![xs_ref.clone()]), int_ty, span);
                let zero = self.mk(K::Int(0), int_ty, span);
                let empty = self.mk(K::Seq(vec![]), seq_ty, span);
                let call =
                    self.mk(K::Call(helper, vec![xs_ref, zero, n, empty, pred]), seq_ty, span);
                Ok(Some(self.mk(
                    K::Let { local: xs_local, value: Box::new(recv), body: Box::new(call) },
                    seq_ty,
                    span,
                )))
            }
            "fold" => {
                self.positional(args)?;
                let [init_arg, f_arg] = args else {
                    return err(span, "`fold` takes two arguments: `(init, fn(acc, x) { ... })`");
                };
                let init_ir = self.expr(b, &init_arg.value, None)?;
                let acc_ty = self.sibling_ty(init_ir.ty);
                let init_ir = self.coerce_expr(b, init_ir, acc_ty);
                let (f_val, _) =
                    self.lower_callable_arg(b, &f_arg.value, &[acc_ty, elem], Some(acc_ty))?;
                let helper = self.intern_seq_fold_fn(recv.ty, elem, acc_ty, f_val.ty, span);
                let xs_local = b.fresh("__seq_xs", recv.ty, span);
                let xs_ref = self.mk(K::Local(xs_local), recv.ty, span);
                let n = self.mk(K::Builtin(B::Len, vec![xs_ref.clone()]), int_ty, span);
                let zero = self.mk(K::Int(0), int_ty, span);
                let call =
                    self.mk(K::Call(helper, vec![xs_ref, zero, n, init_ir, f_val]), acc_ty, span);
                Ok(Some(self.mk(
                    K::Let { local: xs_local, value: Box::new(recv), body: Box::new(call) },
                    acc_ty,
                    span,
                )))
            }
            "flat_map" => {
                self.positional(args)?;
                let [arg] = args else {
                    return err(span, "`flat_map` takes one function argument");
                };
                let (f_val, out_seq) = self.lower_callable_arg(b, &arg.value, &[elem], None)?;
                if !matches!(self.program.ty(out_seq), Type::Seq(_)) {
                    return err(
                        arg.value.span,
                        format!(
                            "`flat_map` on a `Seq` must return a `Seq<U>`, found {}",
                            self.show(out_seq)
                        ),
                    );
                }
                let helper = self.intern_seq_flat_map_fn(recv.ty, elem, out_seq, f_val.ty, span);
                let xs_local = b.fresh("__seq_xs", recv.ty, span);
                let xs_ref = self.mk(K::Local(xs_local), recv.ty, span);
                let n = self.mk(K::Builtin(B::Len, vec![xs_ref.clone()]), int_ty, span);
                let zero = self.mk(K::Int(0), int_ty, span);
                let empty = self.mk(K::Seq(vec![]), out_seq, span);
                let call =
                    self.mk(K::Call(helper, vec![xs_ref, zero, n, empty, f_val]), out_seq, span);
                Ok(Some(self.mk(
                    K::Let { local: xs_local, value: Box::new(recv), body: Box::new(call) },
                    out_seq,
                    span,
                )))
            }
            "find" => {
                self.positional(args)?;
                let [arg] = args else { return err(span, "`find` takes one predicate argument") };
                let (pred, _) = self.lower_callable_arg(b, &arg.value, &[elem], Some(bool_ty))?;
                let opt_ty = self.option(elem);
                let helper = self.intern_seq_find_fn(recv.ty, elem, opt_ty, pred.ty, span);
                let xs_local = b.fresh("__seq_xs", recv.ty, span);
                let xs_ref = self.mk(K::Local(xs_local), recv.ty, span);
                let n = self.mk(K::Builtin(B::Len, vec![xs_ref.clone()]), int_ty, span);
                let zero = self.mk(K::Int(0), int_ty, span);
                let call = self.mk(K::Call(helper, vec![xs_ref, zero, n, pred]), opt_ty, span);
                Ok(Some(self.mk(
                    K::Let { local: xs_local, value: Box::new(recv), body: Box::new(call) },
                    opt_ty,
                    span,
                )))
            }
            "any" | "all" => {
                self.positional(args)?;
                let [arg] = args else {
                    return err(span, format!("`{}` takes one predicate argument", method.text));
                };
                let xs_local = b.fresh("__seq_xs", recv.ty, span);
                let i = b.fresh("__seq_i", int_ty, span);
                let xs_ref = self.mk(K::Local(xs_local), recv.ty, span);
                let n = self.mk(K::Builtin(B::Len, vec![xs_ref.clone()]), int_ty, span);
                let zero = self.mk(K::Int(0), int_ty, span);
                let set_int = self.intern(Type::Set(int_ty));
                let idx_dom = self.mk(K::Builtin(B::RangeSetExcl, vec![zero, n]), set_int, span);
                let at_i = self.mk(
                    K::Index(Box::new(xs_ref), Box::new(self.mk(K::Local(i), int_ty, span))),
                    elem,
                    span,
                );
                let call =
                    self.lower_hof_call(b, &arg.value, &[elem], Some(bool_ty), vec![at_i], span)?;
                let exists = method.text == "any";
                let q = self.mk(
                    K::Quant {
                        exists,
                        binders: vec![(i, ir::Domain::Set(idx_dom))],
                        body: Box::new(call.expr),
                    },
                    bool_ty,
                    span,
                );
                let with_f = self.wrap_hof_prelude(call.prelude, q, span);
                Ok(Some(self.mk(
                    K::Let { local: xs_local, value: Box::new(recv), body: Box::new(with_f) },
                    bool_ty,
                    span,
                )))
            }
            "count" => {
                let filtered = self
                    .seq_hof_method(
                        b,
                        recv,
                        elem,
                        &ast::Ident { text: "filter".into(), span: method.span },
                        args,
                        span,
                    )?
                    .expect("filter");
                Ok(Some(self.mk(K::Builtin(B::Len, vec![filtered]), int_ty, span)))
            }
            _ => Ok(None),
        }
    }

    /// Higher-order methods on `Map<K, V>`.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn map_hof_method(
        &mut self,
        b: &mut Body,
        recv: ir::Expr,
        k_ty: Ty,
        v_ty: Ty,
        method: &ast::Ident,
        args: &[ast::Arg],
        span: Span,
    ) -> R<Option<ir::Expr>> {
        let bool_ty = self.bool_ty();
        let set_k = self.intern(Type::Set(k_ty));
        match method.text.as_str() {
            "map_values" => {
                self.positional(args)?;
                let [arg] = args else {
                    return err(span, "`map_values` takes one function argument");
                };
                let m_local = b.fresh("__map_m", recv.ty, span);
                let k = b.fresh("__map_k", k_ty, span);
                let m_ref = self.mk(K::Local(m_local), recv.ty, span);
                let keys = self.mk(K::Builtin(B::Keys, vec![m_ref.clone()]), set_k, span);
                let val_at_k = self.mk(
                    K::Index(Box::new(m_ref), Box::new(self.mk(K::Local(k), k_ty, span))),
                    v_ty,
                    span,
                );
                let call =
                    self.lower_hof_call(b, &arg.value, &[v_ty], None, vec![val_at_k], span)?;
                let out_ty = self.intern(Type::Map(k_ty, call.ret_ty));
                let body = self.mk(
                    K::MapOf {
                        local: k,
                        domain: Box::new(ir::Domain::Set(keys)),
                        value: Box::new(call.expr),
                    },
                    out_ty,
                    span,
                );
                let with_f = self.wrap_hof_prelude(call.prelude, body, span);
                Ok(Some(self.mk(
                    K::Let { local: m_local, value: Box::new(recv), body: Box::new(with_f) },
                    out_ty,
                    span,
                )))
            }
            "filter" => {
                self.positional(args)?;
                let [arg] = args else { return err(span, "`filter` takes one predicate argument") };
                let m_local = b.fresh("__map_m", recv.ty, span);
                let k1 = b.fresh("__map_k1", k_ty, span);
                let k2 = b.fresh("__map_k2", k_ty, span);
                let m_ref = self.mk(K::Local(m_local), recv.ty, span);
                let keys = self.mk(K::Builtin(B::Keys, vec![m_ref.clone()]), set_k, span);
                let v1 = self.mk(
                    K::Index(Box::new(m_ref.clone()), Box::new(self.mk(K::Local(k1), k_ty, span))),
                    v_ty,
                    span,
                );
                let call = self.lower_hof_call(
                    b,
                    &arg.value,
                    &[k_ty, v_ty],
                    Some(bool_ty),
                    vec![self.mk(K::Local(k1), k_ty, span), v1],
                    span,
                )?;
                let kept_keys = self.mk(
                    K::SetOf {
                        value: Box::new(self.mk(K::Local(k1), k_ty, span)),
                        binders: vec![(k1, ir::Domain::Set(keys))],
                        filter: Some(Box::new(call.expr)),
                    },
                    set_k,
                    span,
                );
                let v2 = self.mk(
                    K::Index(Box::new(m_ref), Box::new(self.mk(K::Local(k2), k_ty, span))),
                    v_ty,
                    span,
                );
                let out_ty = recv.ty;
                let body = self.mk(
                    K::MapOf {
                        local: k2,
                        domain: Box::new(ir::Domain::Set(kept_keys)),
                        value: Box::new(v2),
                    },
                    out_ty,
                    span,
                );
                let with_f = self.wrap_hof_prelude(call.prelude, body, span);
                Ok(Some(self.mk(
                    K::Let { local: m_local, value: Box::new(recv), body: Box::new(with_f) },
                    out_ty,
                    span,
                )))
            }
            "any" | "all" => {
                self.positional(args)?;
                let [arg] = args else {
                    return err(span, format!("`{}` takes one predicate argument", method.text));
                };
                let m_local = b.fresh("__map_m", recv.ty, span);
                let k = b.fresh("__map_k", k_ty, span);
                let m_ref = self.mk(K::Local(m_local), recv.ty, span);
                let keys = self.mk(K::Builtin(B::Keys, vec![m_ref.clone()]), set_k, span);
                let v = self.mk(
                    K::Index(Box::new(m_ref), Box::new(self.mk(K::Local(k), k_ty, span))),
                    v_ty,
                    span,
                );
                let call = self.lower_hof_call(
                    b,
                    &arg.value,
                    &[k_ty, v_ty],
                    Some(bool_ty),
                    vec![self.mk(K::Local(k), k_ty, span), v],
                    span,
                )?;
                let exists = method.text == "any";
                let q = self.mk(
                    K::Quant {
                        exists,
                        binders: vec![(k, ir::Domain::Set(keys))],
                        body: Box::new(call.expr),
                    },
                    bool_ty,
                    span,
                );
                let with_f = self.wrap_hof_prelude(call.prelude, q, span);
                Ok(Some(self.mk(
                    K::Let { local: m_local, value: Box::new(recv), body: Box::new(with_f) },
                    bool_ty,
                    span,
                )))
            }
            _ => Ok(None),
        }
    }

    fn expect_pair_elem(&self, elem: Ty, method: &str, span: Span) -> R<(Ty, Ty)> {
        if let Type::Tuple(items) = self.program.ty(elem)
            && items.len() == 2
        {
            return Ok((items[0], items[1]));
        }
        err(
            span,
            format!(
                "`{method}` requires a relation `Set<(A, B)>`, found `Set<{}>`",
                self.show(elem)
            ),
        )
    }

    // -------------------------------------------------------------------------
    // Cached recursive IR helpers for `Seq` HOFs and relational fixed-points
    // -------------------------------------------------------------------------

    fn intern_seq_map_fn(
        &mut self,
        in_seq: Ty,
        in_elem: Ty,
        out_seq: Ty,
        fn_ty: Ty,
        span: Span,
    ) -> FnId {
        let key = format!("__seq_map_{}_{}_{}", in_seq.0, out_seq.0, fn_ty.0);
        if let Some(&id) = self.helper_fns.get(&key) {
            return id;
        }
        let int_ty = self.int_ty();
        let bool_ty = self.bool_ty();
        let sp = self.sp(span);
        let id = FnId(self.program.fns.len() as u32);
        // params: (xs: Seq<T>, i: Int, n: Int, acc: Seq<U>, f: F)
        let locals = vec![
            ir::Local { name: "xs".into(), ty: in_seq, span: sp },
            ir::Local { name: "i".into(), ty: int_ty, span: sp },
            ir::Local { name: "n".into(), ty: int_ty, span: sp },
            ir::Local { name: "acc".into(), ty: out_seq, span: sp },
            ir::Local { name: "f".into(), ty: fn_ty, span: sp },
        ];
        let xs = self.mk(K::Local(LocalId(0)), in_seq, span);
        let i = self.mk(K::Local(LocalId(1)), int_ty, span);
        let n = self.mk(K::Local(LocalId(2)), int_ty, span);
        let acc = self.mk(K::Local(LocalId(3)), out_seq, span);
        let f = self.mk(K::Local(LocalId(4)), fn_ty, span);
        let done =
            self.mk(K::Binary(BinOp::Ge, Box::new(i.clone()), Box::new(n.clone())), bool_ty, span);
        let elem_i = self.mk(K::Index(Box::new(xs.clone()), Box::new(i.clone())), in_elem, span);
        let mapped = self.lower_fn_value_call_ir(f.clone(), vec![elem_i], span);
        let next_acc = self.mk(K::Builtin(B::Push, vec![acc.clone(), mapped]), out_seq, span);
        let next_i = self.mk(
            K::Binary(BinOp::Add, Box::new(i), Box::new(self.mk(K::Int(1), int_ty, span))),
            int_ty,
            span,
        );
        let rec = self.mk(K::Call(id, vec![xs, next_i, n, next_acc, f]), out_seq, span);
        let body = self.mk(
            K::If { cond: Box::new(done), then: Box::new(acc), otherwise: Box::new(rec) },
            out_seq,
            span,
        );
        self.program.fns.push(ir::Function {
            name: key.clone(),
            params: 5,
            locals,
            ret: out_seq,
            body,
            recursive: true,
            span: sp,
        });
        self.helper_fns.insert(key, id);
        id
    }

    fn intern_seq_filter_fn(&mut self, seq_ty: Ty, elem: Ty, pred_ty: Ty, span: Span) -> FnId {
        let key = format!("__seq_filter_{}_{}", seq_ty.0, pred_ty.0);
        if let Some(&id) = self.helper_fns.get(&key) {
            return id;
        }
        let int_ty = self.int_ty();
        let bool_ty = self.bool_ty();
        let sp = self.sp(span);
        let id = FnId(self.program.fns.len() as u32);
        let locals = vec![
            ir::Local { name: "xs".into(), ty: seq_ty, span: sp },
            ir::Local { name: "i".into(), ty: int_ty, span: sp },
            ir::Local { name: "n".into(), ty: int_ty, span: sp },
            ir::Local { name: "acc".into(), ty: seq_ty, span: sp },
            ir::Local { name: "p".into(), ty: pred_ty, span: sp },
            ir::Local { name: "el".into(), ty: elem, span: sp },
        ];
        let xs = self.mk(K::Local(LocalId(0)), seq_ty, span);
        let i = self.mk(K::Local(LocalId(1)), int_ty, span);
        let n = self.mk(K::Local(LocalId(2)), int_ty, span);
        let acc = self.mk(K::Local(LocalId(3)), seq_ty, span);
        let p = self.mk(K::Local(LocalId(4)), pred_ty, span);
        let el = self.mk(K::Local(LocalId(5)), elem, span);
        let done =
            self.mk(K::Binary(BinOp::Ge, Box::new(i.clone()), Box::new(n.clone())), bool_ty, span);
        let elem_i = self.mk(K::Index(Box::new(xs.clone()), Box::new(i.clone())), elem, span);
        let keep = self.lower_fn_value_call_ir(p.clone(), vec![el.clone()], span);
        let pushed = self.mk(K::Builtin(B::Push, vec![acc.clone(), el]), seq_ty, span);
        let next_acc = self.mk(
            K::If {
                cond: Box::new(keep),
                then: Box::new(pushed),
                otherwise: Box::new(acc.clone()),
            },
            seq_ty,
            span,
        );
        let next_i = self.mk(
            K::Binary(BinOp::Add, Box::new(i), Box::new(self.mk(K::Int(1), int_ty, span))),
            int_ty,
            span,
        );
        let rec = self.mk(K::Call(id, vec![xs, next_i, n, next_acc, p]), seq_ty, span);
        let step = self.mk(
            K::Let { local: LocalId(5), value: Box::new(elem_i), body: Box::new(rec) },
            seq_ty,
            span,
        );
        let body = self.mk(
            K::If { cond: Box::new(done), then: Box::new(acc), otherwise: Box::new(step) },
            seq_ty,
            span,
        );
        self.program.fns.push(ir::Function {
            name: key.clone(),
            params: 5,
            locals,
            ret: seq_ty,
            body,
            recursive: true,
            span: sp,
        });
        self.helper_fns.insert(key, id);
        id
    }

    fn intern_seq_fold_fn(
        &mut self,
        seq_ty: Ty,
        elem: Ty,
        acc_ty: Ty,
        fn_ty: Ty,
        span: Span,
    ) -> FnId {
        let key = format!("__seq_fold_{}_{}_{}", seq_ty.0, acc_ty.0, fn_ty.0);
        if let Some(&id) = self.helper_fns.get(&key) {
            return id;
        }
        let int_ty = self.int_ty();
        let bool_ty = self.bool_ty();
        let sp = self.sp(span);
        let id = FnId(self.program.fns.len() as u32);
        let locals = vec![
            ir::Local { name: "xs".into(), ty: seq_ty, span: sp },
            ir::Local { name: "i".into(), ty: int_ty, span: sp },
            ir::Local { name: "n".into(), ty: int_ty, span: sp },
            ir::Local { name: "acc".into(), ty: acc_ty, span: sp },
            ir::Local { name: "f".into(), ty: fn_ty, span: sp },
        ];
        let xs = self.mk(K::Local(LocalId(0)), seq_ty, span);
        let i = self.mk(K::Local(LocalId(1)), int_ty, span);
        let n = self.mk(K::Local(LocalId(2)), int_ty, span);
        let acc = self.mk(K::Local(LocalId(3)), acc_ty, span);
        let f = self.mk(K::Local(LocalId(4)), fn_ty, span);
        let done =
            self.mk(K::Binary(BinOp::Ge, Box::new(i.clone()), Box::new(n.clone())), bool_ty, span);
        let elem_i = self.mk(K::Index(Box::new(xs.clone()), Box::new(i.clone())), elem, span);
        let next_acc = self.lower_fn_value_call_ir(f.clone(), vec![acc.clone(), elem_i], span);
        let next_i = self.mk(
            K::Binary(BinOp::Add, Box::new(i), Box::new(self.mk(K::Int(1), int_ty, span))),
            int_ty,
            span,
        );
        let rec = self.mk(K::Call(id, vec![xs, next_i, n, next_acc, f]), acc_ty, span);
        let body = self.mk(
            K::If { cond: Box::new(done), then: Box::new(acc), otherwise: Box::new(rec) },
            acc_ty,
            span,
        );
        self.program.fns.push(ir::Function {
            name: key.clone(),
            params: 5,
            locals,
            ret: acc_ty,
            body,
            recursive: true,
            span: sp,
        });
        self.helper_fns.insert(key, id);
        id
    }

    fn intern_seq_flat_map_fn(
        &mut self,
        in_seq: Ty,
        in_elem: Ty,
        out_seq: Ty,
        fn_ty: Ty,
        span: Span,
    ) -> FnId {
        let key = format!("__seq_flat_map_{}_{}_{}", in_seq.0, out_seq.0, fn_ty.0);
        if let Some(&id) = self.helper_fns.get(&key) {
            return id;
        }
        let int_ty = self.int_ty();
        let bool_ty = self.bool_ty();
        let sp = self.sp(span);
        let id = FnId(self.program.fns.len() as u32);
        let locals = vec![
            ir::Local { name: "xs".into(), ty: in_seq, span: sp },
            ir::Local { name: "i".into(), ty: int_ty, span: sp },
            ir::Local { name: "n".into(), ty: int_ty, span: sp },
            ir::Local { name: "acc".into(), ty: out_seq, span: sp },
            ir::Local { name: "f".into(), ty: fn_ty, span: sp },
        ];
        let xs = self.mk(K::Local(LocalId(0)), in_seq, span);
        let i = self.mk(K::Local(LocalId(1)), int_ty, span);
        let n = self.mk(K::Local(LocalId(2)), int_ty, span);
        let acc = self.mk(K::Local(LocalId(3)), out_seq, span);
        let f = self.mk(K::Local(LocalId(4)), fn_ty, span);
        let done =
            self.mk(K::Binary(BinOp::Ge, Box::new(i.clone()), Box::new(n.clone())), bool_ty, span);
        let elem_i = self.mk(K::Index(Box::new(xs.clone()), Box::new(i.clone())), in_elem, span);
        let piece = self.lower_fn_value_call_ir(f.clone(), vec![elem_i], span);
        let next_acc = self.mk(
            K::Binary(BinOp::Concat, Box::new(acc.clone()), Box::new(piece)),
            out_seq,
            span,
        );
        let next_i = self.mk(
            K::Binary(BinOp::Add, Box::new(i), Box::new(self.mk(K::Int(1), int_ty, span))),
            int_ty,
            span,
        );
        let rec = self.mk(K::Call(id, vec![xs, next_i, n, next_acc, f]), out_seq, span);
        let body = self.mk(
            K::If { cond: Box::new(done), then: Box::new(acc), otherwise: Box::new(rec) },
            out_seq,
            span,
        );
        self.program.fns.push(ir::Function {
            name: key.clone(),
            params: 5,
            locals,
            ret: out_seq,
            body,
            recursive: true,
            span: sp,
        });
        self.helper_fns.insert(key, id);
        id
    }

    fn intern_seq_find_fn(
        &mut self,
        seq_ty: Ty,
        elem: Ty,
        opt_ty: Ty,
        pred_ty: Ty,
        span: Span,
    ) -> FnId {
        let key = format!("__seq_find_{}_{}", seq_ty.0, pred_ty.0);
        if let Some(&id) = self.helper_fns.get(&key) {
            return id;
        }
        let int_ty = self.int_ty();
        let bool_ty = self.bool_ty();
        let Type::Def(opt_id) = *self.program.ty(opt_ty) else { unreachable!() };
        let sp = self.sp(span);
        let id = FnId(self.program.fns.len() as u32);
        let locals = vec![
            ir::Local { name: "xs".into(), ty: seq_ty, span: sp },
            ir::Local { name: "i".into(), ty: int_ty, span: sp },
            ir::Local { name: "n".into(), ty: int_ty, span: sp },
            ir::Local { name: "p".into(), ty: pred_ty, span: sp },
            ir::Local { name: "el".into(), ty: elem, span: sp },
        ];
        let xs = self.mk(K::Local(LocalId(0)), seq_ty, span);
        let i = self.mk(K::Local(LocalId(1)), int_ty, span);
        let n = self.mk(K::Local(LocalId(2)), int_ty, span);
        let p = self.mk(K::Local(LocalId(3)), pred_ty, span);
        let el = self.mk(K::Local(LocalId(4)), elem, span);
        let done =
            self.mk(K::Binary(BinOp::Ge, Box::new(i.clone()), Box::new(n.clone())), bool_ty, span);
        let none_e = self.mk(K::Ctor(opt_id, 0, vec![]), opt_ty, span);
        let elem_i = self.mk(K::Index(Box::new(xs.clone()), Box::new(i.clone())), elem, span);
        let hit = self.lower_fn_value_call_ir(p.clone(), vec![el.clone()], span);
        let some_el = self.mk(K::Ctor(opt_id, 1, vec![el]), opt_ty, span);
        let next_i = self.mk(
            K::Binary(BinOp::Add, Box::new(i), Box::new(self.mk(K::Int(1), int_ty, span))),
            int_ty,
            span,
        );
        let rec = self.mk(K::Call(id, vec![xs, next_i, n, p]), opt_ty, span);
        let check_el = self.mk(
            K::If { cond: Box::new(hit), then: Box::new(some_el), otherwise: Box::new(rec) },
            opt_ty,
            span,
        );
        let step = self.mk(
            K::Let { local: LocalId(4), value: Box::new(elem_i), body: Box::new(check_el) },
            opt_ty,
            span,
        );
        let body = self.mk(
            K::If { cond: Box::new(done), then: Box::new(none_e), otherwise: Box::new(step) },
            opt_ty,
            span,
        );
        self.program.fns.push(ir::Function {
            name: key.clone(),
            params: 4,
            locals,
            ret: opt_ty,
            body,
            recursive: true,
            span: sp,
        });
        self.helper_fns.insert(key, id);
        id
    }

    /// Iterative-squaring transitive closure `fn __rel_closure(acc: Set<(A, A)>) -> Set<(A, A)>`:
    /// `let next = acc | { (p.0, q.1) | p in acc, q in acc, p.1 == q.0 }; if next == acc { acc } else { __rel_closure(next) }`
    fn intern_rel_closure_fn(&mut self, a: Ty, pair_ty: Ty, rel_ty: Ty, span: Span) -> FnId {
        let key = format!("__rel_closure_{}", rel_ty.0);
        if let Some(&id) = self.helper_fns.get(&key) {
            return id;
        }
        let bool_ty = self.bool_ty();
        let sp = self.sp(span);
        let id = FnId(self.program.fns.len() as u32);
        let locals = vec![
            ir::Local { name: "acc".into(), ty: rel_ty, span: sp },
            ir::Local { name: "p".into(), ty: pair_ty, span: sp },
            ir::Local { name: "q".into(), ty: pair_ty, span: sp },
            ir::Local { name: "next".into(), ty: rel_ty, span: sp },
        ];
        let acc = self.mk(K::Local(LocalId(0)), rel_ty, span);
        let p = self.mk(K::Local(LocalId(1)), pair_ty, span);
        let q = self.mk(K::Local(LocalId(2)), pair_ty, span);
        let next = self.mk(K::Local(LocalId(3)), rel_ty, span);
        let p0 = self.mk(K::Component(Box::new(p.clone()), 0), a, span);
        let p1 = self.mk(K::Component(Box::new(p), 1), a, span);
        let q0 = self.mk(K::Component(Box::new(q.clone()), 0), a, span);
        let q1 = self.mk(K::Component(Box::new(q), 1), a, span);
        let cond = self.mk(K::Binary(BinOp::Eq, Box::new(p1), Box::new(q0)), bool_ty, span);
        let sq = self.mk(
            K::SetOf {
                value: Box::new(self.mk(K::Tuple(vec![p0, q1]), pair_ty, span)),
                binders: vec![
                    (LocalId(1), ir::Domain::Set(acc.clone())),
                    (LocalId(2), ir::Domain::Set(acc.clone())),
                ],
                filter: Some(Box::new(cond)),
            },
            rel_ty,
            span,
        );
        let grown =
            self.mk(K::Binary(BinOp::Union, Box::new(acc.clone()), Box::new(sq)), rel_ty, span);
        let fixed = self.mk(
            K::Binary(BinOp::Eq, Box::new(next.clone()), Box::new(acc.clone())),
            bool_ty,
            span,
        );
        let rec = self.mk(K::Call(id, vec![next]), rel_ty, span);
        let branch = self.mk(
            K::If { cond: Box::new(fixed), then: Box::new(acc), otherwise: Box::new(rec) },
            rel_ty,
            span,
        );
        let body = self.mk(
            K::Let { local: LocalId(3), value: Box::new(grown), body: Box::new(branch) },
            rel_ty,
            span,
        );
        self.program.fns.push(ir::Function {
            name: key.clone(),
            params: 1,
            locals,
            ret: rel_ty,
            body,
            recursive: true,
            span: sp,
        });
        self.helper_fns.insert(key, id);
        id
    }

    /// Fixed-point BFS reachability `fn __rel_reach(r: Set<(A, A)>, seen: Set<A>) -> Set<A>`:
    /// `let next = seen | { p.1 | p in r, p.0 in seen }; if next == seen { seen } else { __rel_reach(r, next) }`
    fn intern_rel_reachable_fn(
        &mut self,
        a: Ty,
        pair_ty: Ty,
        rel_ty: Ty,
        set_a: Ty,
        span: Span,
    ) -> FnId {
        let key = format!("__rel_reach_{}", rel_ty.0);
        if let Some(&id) = self.helper_fns.get(&key) {
            return id;
        }
        let bool_ty = self.bool_ty();
        let sp = self.sp(span);
        let id = FnId(self.program.fns.len() as u32);
        let locals = vec![
            ir::Local { name: "r".into(), ty: rel_ty, span: sp },
            ir::Local { name: "seen".into(), ty: set_a, span: sp },
            ir::Local { name: "p".into(), ty: pair_ty, span: sp },
            ir::Local { name: "next".into(), ty: set_a, span: sp },
        ];
        let r = self.mk(K::Local(LocalId(0)), rel_ty, span);
        let seen = self.mk(K::Local(LocalId(1)), set_a, span);
        let p = self.mk(K::Local(LocalId(2)), pair_ty, span);
        let next = self.mk(K::Local(LocalId(3)), set_a, span);
        let p0 = self.mk(K::Component(Box::new(p.clone()), 0), a, span);
        let p1 = self.mk(K::Component(Box::new(p), 1), a, span);
        let cond =
            self.mk(K::Binary(BinOp::In, Box::new(p0), Box::new(seen.clone())), bool_ty, span);
        let step = self.mk(
            K::SetOf {
                value: Box::new(p1),
                binders: vec![(LocalId(2), ir::Domain::Set(r.clone()))],
                filter: Some(Box::new(cond)),
            },
            set_a,
            span,
        );
        let grown =
            self.mk(K::Binary(BinOp::Union, Box::new(seen.clone()), Box::new(step)), set_a, span);
        let fixed = self.mk(
            K::Binary(BinOp::Eq, Box::new(next.clone()), Box::new(seen.clone())),
            bool_ty,
            span,
        );
        let rec = self.mk(K::Call(id, vec![r, next]), set_a, span);
        let branch = self.mk(
            K::If { cond: Box::new(fixed), then: Box::new(seen), otherwise: Box::new(rec) },
            set_a,
            span,
        );
        let body = self.mk(
            K::Let { local: LocalId(3), value: Box::new(grown), body: Box::new(branch) },
            set_a,
            span,
        );
        self.program.fns.push(ir::Function {
            name: key.clone(),
            params: 2,
            locals,
            ret: set_a,
            body,
            recursive: true,
            span: sp,
        });
        self.helper_fns.insert(key, id);
        id
    }
}
