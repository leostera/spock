//! Monadic lowering of the postfix `?` (`ExprKind::Try`) operator for `Result<T, E>` and
//! `Option<T>` into pure `ir::ExprKind::Match`.
//!
//! Because Spock's IR is purely expression-based (no `return` statement), any expression
//! containing `?` is lowered in two forms:
//! - **Tail / function-body position** (`lower_try_body`): returns the enclosing function's own
//!   `Result<_, E>` or `Option<_>` directly, with early exits producing `Err(e)` / `None` of that
//!   return type.
//! - **Value position** (`lower_try_value`): evaluates a subexpression `e` of value type `T` to
//!   `Result<T, E>` (or `Option<T>`), where `Ok(v)` / `Some(v)` is normal completion and `Err(e)` /
//!   `None` is a short-circuiting `?`.

use super::{Body, Lowerer, R, err, with_lets};
use spock_ir::{self as ir, ExprKind as K, LocalId, Ty, Type, TypeId};
use spock_syntax::Span;
use spock_syntax::ast::{self, BinaryOp, Expr, ExprKind, Stmt};

#[derive(Clone, Copy)]
pub(super) enum TryKind {
    /// Enclosing function returns `Result<_, err_ty>` with concrete IR `TypeId`.
    Result { ret_ty: Ty, ret_id: TypeId, err_ty: Ty },
    /// Enclosing function returns `Option<_>` with concrete IR `TypeId`.
    Option { ret_ty: Ty, ret_id: TypeId },
}

impl TryKind {
    fn ret_ty(self) -> Ty {
        match self {
            TryKind::Result { ret_ty, .. } | TryKind::Option { ret_ty, .. } => ret_ty,
        }
    }
}

/// Returns `true` if `e` contains a `?` operator outside any nested closure.
pub(super) fn expr_has_try(e: &Expr) -> bool {
    crate::grow_stack(|| match &e.kind {
        ExprKind::Try(_) => true,
        ExprKind::Closure { .. } => false,
        ExprKind::Bool(_)
        | ExprKind::Int(_)
        | ExprKind::BitVec(_)
        | ExprKind::Float(_)
        | ExprKind::Char(_)
        | ExprKind::Str(_)
        | ExprKind::Path(_)
        | ExprKind::GenericPath { .. }
        | ExprKind::SelfValue
        | ExprKind::Hole => false,
        ExprKind::Tuple(xs) | ExprKind::Set(xs) | ExprKind::Seq(xs) => xs.iter().any(expr_has_try),
        ExprKind::SetOf { value, binders, filter } => {
            expr_has_try(value)
                || binders
                    .iter()
                    .any(|b| matches!(&b.domain, ast::Domain::In(d) if expr_has_try(d)))
                || filter.as_deref().is_some_and(expr_has_try)
        }
        ExprKind::Map(pairs) => pairs.iter().any(|(k, v)| expr_has_try(k) || expr_has_try(v)),
        ExprKind::MapOf { key, value, binders } => {
            expr_has_try(key)
                || expr_has_try(value)
                || binders
                    .iter()
                    .any(|b| matches!(&b.domain, ast::Domain::In(d) if expr_has_try(d)))
        }
        ExprKind::Struct { fields, base, .. } => {
            fields.iter().any(|(_, v)| v.as_ref().is_some_and(expr_has_try))
                || base.as_deref().is_some_and(expr_has_try)
        }
        ExprKind::Call { callee, args } => {
            expr_has_try(callee) || args.iter().any(|a| expr_has_try(&a.value))
        }
        ExprKind::Method { receiver, args, .. } => {
            expr_has_try(receiver) || args.iter().any(|a| expr_has_try(&a.value))
        }
        ExprKind::Field { base, .. }
        | ExprKind::Component { base, .. }
        | ExprKind::Unary { operand: base, .. } => expr_has_try(base),
        ExprKind::Index { base: a, index: b }
        | ExprKind::Binary { lhs: a, rhs: b, .. }
        | ExprKind::Range { lo: a, hi: b, .. } => expr_has_try(a) || expr_has_try(b),
        ExprKind::If { cond, then, otherwise } => {
            expr_has_try(cond)
                || block_has_try(then)
                || otherwise.as_deref().is_some_and(expr_has_try)
        }
        ExprKind::Match { scrutinee, arms } => {
            expr_has_try(scrutinee)
                || arms
                    .iter()
                    .any(|a| a.guard.as_ref().is_some_and(expr_has_try) || expr_has_try(&a.body))
        }
        ExprKind::Block(block) | ExprKind::Within { body: block, .. } => block_has_try(block),
        ExprKind::Random { set, outcome, .. } => expr_has_try(set) || block_has_try(outcome),
        ExprKind::Quant { binders, body, .. } => {
            binders.iter().any(|b| matches!(&b.domain, ast::Domain::In(d) if expr_has_try(d)))
                || block_has_try(body)
        }
        ExprKind::Any { binders, body } => {
            binders.iter().any(|b| matches!(&b.domain, ast::Domain::In(d) if expr_has_try(d)))
                || match body {
                    ast::AnyBody::Arms(arms) => arms.iter().any(expr_has_try),
                    ast::AnyBody::Block(block) => block_has_try(block),
                }
        }
    })
}

pub(super) fn block_has_try(block: &ast::Block) -> bool {
    block.stmts.iter().any(|s| match s {
        Stmt::Let { value, .. } | Stmt::RequireLet { value, .. } => expr_has_try(value),
        Stmt::Require { cond, .. } => expr_has_try(cond),
    }) || expr_has_try(&block.tail)
}

impl<'a> Lowerer<'a> {
    /// Checks whether `ret_ty` supports `?` (`Result<_, E>` or `Option<_>`).
    pub(super) fn try_kind_for(&self, ret_ty: Ty, span: Span) -> R<TryKind> {
        if let Type::Def(id) = *self.program.ty(ret_ty) {
            if let Some(&(_, err_ty)) = self.result_types.get(&id) {
                return Ok(TryKind::Result { ret_ty, ret_id: id, err_ty });
            }
            if self.option_inner.contains_key(&id) {
                return Ok(TryKind::Option { ret_ty, ret_id: id });
            }
        }
        err(
            span,
            format!(
                "`?` requires the enclosing function to return `Result` or `Option`, not {}",
                self.show(ret_ty)
            ),
        )
    }

    /// Lowers a function/closure body expression known to contain `?`.
    pub(super) fn lower_try_fn_body(
        &mut self,
        b: &mut Body,
        body: &Expr,
        ret_ty: Ty,
    ) -> R<ir::Expr> {
        let kind = self.try_kind_for(ret_ty, body.span)?;
        self.lower_try_tail(b, body, kind)
    }

    /// Wraps a normal value `val: T` into `Result<T, E>` (`Ok(val)`) or `Option<T>` (`Some(val)`).
    fn wrap_ok(&mut self, val: ir::Expr, kind: TryKind, span: Span) -> ir::Expr {
        match kind {
            TryKind::Result { err_ty, .. } => {
                let ty = self.result(val.ty, err_ty);
                let Type::Def(id) = *self.program.ty(ty) else { unreachable!() };
                self.mk(K::Ctor(id, 0, vec![val]), ty, span)
            }
            TryKind::Option { .. } => {
                let ty = self.option(val.ty);
                let Type::Def(id) = *self.program.ty(ty) else { unreachable!() };
                self.mk(K::Ctor(id, 1, vec![val]), ty, span)
            }
        }
    }

    /// Extracts `(val_ty, wrap_id)` from a `Result<val_ty, E>` or `Option<val_ty>` expression,
    /// checking that it matches `kind` (including matching `E` for `Result`).
    fn unpack_try_operand(&self, ty: Ty, kind: TryKind, span: Span) -> R<(Ty, TypeId)> {
        match (kind, self.program.ty(ty)) {
            (TryKind::Result { err_ty, .. }, &Type::Def(id)) => {
                let Some(&(ok_ty, got_err)) = self.result_types.get(&id) else {
                    return err(
                        span,
                        format!(
                            "`?` expected a `Result<_, {}>`, found {}",
                            self.show(err_ty),
                            self.show(ty)
                        ),
                    );
                };
                if got_err != err_ty {
                    return err(
                        span,
                        format!(
                            "`?` cannot convert error type {} to {}",
                            self.show(got_err),
                            self.show(err_ty)
                        ),
                    );
                }
                Ok((ok_ty, id))
            }
            (TryKind::Option { .. }, &Type::Def(id)) => {
                let Some(&inner) = self.option_inner.get(&id) else {
                    return err(
                        span,
                        format!("`?` expected an `Option<_>`, found {}", self.show(ty)),
                    );
                };
                Ok((inner, id))
            }
            (TryKind::Result { err_ty, .. }, _) => err(
                span,
                format!(
                    "`?` expected a `Result<_, {}>`, found {}",
                    self.show(err_ty),
                    self.show(ty)
                ),
            ),
            (TryKind::Option { .. }, _) => {
                err(span, format!("`?` expected an `Option<_>`, found {}", self.show(ty)))
            }
        }
    }

    /// Builds `match scr { Ok(ok_local) => on_ok, Err(e) => Err(e) }` (or Option equivalent),
    /// where `on_ok` produces `out_ty` (which must be a `Result<_, E>` / `Option<_>` with `out_id`).
    #[allow(clippy::too_many_arguments)]
    fn match_try_branch(
        &mut self,
        b: &mut Body,
        scr: ir::Expr,
        scr_id: TypeId,
        ok_local: LocalId,
        on_ok: ir::Expr,
        out_ty: Ty,
        out_id: TypeId,
        kind: TryKind,
        span: Span,
    ) -> ir::Expr {
        match kind {
            TryKind::Result { err_ty, .. } => {
                let err_local = b.fresh("__try_err", err_ty, span);
                let err_val = self.mk(K::Local(err_local), err_ty, span);
                let err_ctor = self.mk(K::Ctor(out_id, 1, vec![err_val]), out_ty, span);
                let arms = vec![
                    (ir::Pattern::Ctor(scr_id, 0, vec![ir::Pattern::Bind(ok_local)]), on_ok),
                    (ir::Pattern::Ctor(scr_id, 1, vec![ir::Pattern::Bind(err_local)]), err_ctor),
                ];
                self.mk(K::Match { scrutinee: Box::new(scr), arms }, out_ty, span)
            }
            TryKind::Option { .. } => {
                let none_ctor = self.mk(K::Ctor(out_id, 0, vec![]), out_ty, span);
                let arms = vec![
                    (ir::Pattern::Ctor(scr_id, 1, vec![ir::Pattern::Bind(ok_local)]), on_ok),
                    (ir::Pattern::Ctor(scr_id, 0, vec![]), none_ctor),
                ];
                self.mk(K::Match { scrutinee: Box::new(scr), arms }, out_ty, span)
            }
        }
    }

    /// Lowers `e` directly in function-return position (`Result<_, E>` or `Option<_>`),
    /// avoiding redundant double-wrapping for blocks, `if`, and `match`.
    fn lower_try_tail(&mut self, b: &mut Body, e: &Expr, kind: TryKind) -> R<ir::Expr> {
        let ret_ty = kind.ret_ty();
        if !expr_has_try(e) {
            return self.expr(b, e, Some(ret_ty));
        }
        match &e.kind {
            ExprKind::Block(block) => {
                b.enter();
                let res = self.lower_try_stmts_tail(b, &block.stmts, &block.tail, kind);
                b.leave();
                res
            }
            ExprKind::If { cond, then, otherwise } => {
                let Some(otherwise) = otherwise else {
                    return err(e.span, "this `if` needs an `else`");
                };
                if expr_has_try(cond) {
                    let bool_ty = self.bool_ty();
                    let cond_w = self.lower_try_value(b, cond, Some(bool_ty), kind)?;
                    let (_, scr_id) = self.unpack_try_operand(cond_w.ty, kind, cond.span)?;
                    let c_local = b.fresh("__try_cond", bool_ty, cond.span);
                    let c_expr = self.mk(K::Local(c_local), bool_ty, cond.span);
                    let then_ir = self.lower_try_block_tail(b, then, kind)?;
                    let else_ir = self.lower_try_tail(b, otherwise, kind)?;
                    let if_ir = self.mk(
                        K::If {
                            cond: Box::new(c_expr),
                            then: Box::new(then_ir),
                            otherwise: Box::new(else_ir),
                        },
                        ret_ty,
                        e.span,
                    );
                    let out_id = match kind {
                        TryKind::Result { ret_id, .. } | TryKind::Option { ret_id, .. } => ret_id,
                    };
                    Ok(self.match_try_branch(
                        b, cond_w, scr_id, c_local, if_ir, ret_ty, out_id, kind, e.span,
                    ))
                } else {
                    let bool_ty = self.bool_ty();
                    let cond_ir = self.expr(b, cond, Some(bool_ty))?;
                    let then_ir = self.lower_try_block_tail(b, then, kind)?;
                    let else_ir = self.lower_try_tail(b, otherwise, kind)?;
                    Ok(self.mk(
                        K::If {
                            cond: Box::new(cond_ir),
                            then: Box::new(then_ir),
                            otherwise: Box::new(else_ir),
                        },
                        ret_ty,
                        e.span,
                    ))
                }
            }
            _ => {
                // Evaluate `e` as a value of type `ret_ty` wrapped in `Wrap<ret_ty>`, then flatten.
                let wrapped = self.lower_try_value(b, e, Some(ret_ty), kind)?;
                let (inner_ty, scr_id) = self.unpack_try_operand(wrapped.ty, kind, e.span)?;
                self.expect_ty(inner_ty, ret_ty, e.span)?;
                let ok_local = b.fresh("__try_ret", ret_ty, e.span);
                let ok_expr = self.mk(K::Local(ok_local), ret_ty, e.span);
                let out_id = match kind {
                    TryKind::Result { ret_id, .. } | TryKind::Option { ret_id, .. } => ret_id,
                };
                Ok(self.match_try_branch(
                    b, wrapped, scr_id, ok_local, ok_expr, ret_ty, out_id, kind, e.span,
                ))
            }
        }
    }

    fn lower_try_block_tail(
        &mut self,
        b: &mut Body,
        block: &ast::Block,
        kind: TryKind,
    ) -> R<ir::Expr> {
        b.enter();
        let res = self.lower_try_stmts_tail(b, &block.stmts, &block.tail, kind);
        b.leave();
        res
    }

    fn lower_try_stmts_tail(
        &mut self,
        b: &mut Body,
        stmts: &[Stmt],
        tail: &Expr,
        kind: TryKind,
    ) -> R<ir::Expr> {
        let Some((first, rest)) = stmts.split_first() else {
            return self.lower_try_tail(b, tail, kind);
        };
        match first {
            Stmt::Require { span, .. } | Stmt::RequireLet { span, .. } => {
                err(*span, "`require` is a guard of an action; a function has no guards")
            }
            Stmt::Let { pattern, ty, value, span } => {
                let want = match ty {
                    Some(t) => Some(self.ty(t)?),
                    None => None,
                };
                if !expr_has_try(value) {
                    let val = self.expr(b, value, want)?;
                    let lets = self.let_pattern(b, pattern, val, *span)?;
                    let body = self.lower_try_stmts_tail(b, rest, tail, kind)?;
                    return Ok(with_lets(lets, body));
                }
                let wrapped = self.lower_try_value(b, value, want, kind)?;
                let (val_ty, scr_id) = self.unpack_try_operand(wrapped.ty, kind, value.span)?;
                let ok_local = b.fresh("__try_val", val_ty, *span);
                let ok_expr = self.mk(K::Local(ok_local), val_ty, *span);
                let lets = self.let_pattern(b, pattern, ok_expr, *span)?;
                let body = self.lower_try_stmts_tail(b, rest, tail, kind)?;
                let on_ok = with_lets(lets, body);
                let out_ty = kind.ret_ty();
                let out_id = match kind {
                    TryKind::Result { ret_id, .. } | TryKind::Option { ret_id, .. } => ret_id,
                };
                Ok(self.match_try_branch(
                    b, wrapped, scr_id, ok_local, on_ok, out_ty, out_id, kind, *span,
                ))
            }
        }
    }

    /// Lowers an expression `e` of logical type `T` into an IR expression of type `Result<T, E>`
    /// (or `Option<T>`).
    fn lower_try_value(
        &mut self,
        b: &mut Body,
        e: &Expr,
        want: Option<Ty>,
        kind: TryKind,
    ) -> R<ir::Expr> {
        let span = e.span;
        if !expr_has_try(e) {
            let v = self.expr(b, e, want)?;
            return Ok(self.wrap_ok(v, kind, span));
        }
        match &e.kind {
            ExprKind::Try(inner) => {
                let inner_want = want.map(|w| match kind {
                    TryKind::Result { err_ty, .. } => self.result(w, err_ty),
                    TryKind::Option { .. } => self.option(w),
                });
                if !expr_has_try(inner) {
                    let r = self.expr(b, inner, inner_want)?;
                    let (ok_ty, _) = self.unpack_try_operand(r.ty, kind, span)?;
                    if let Some(w) = want {
                        let r = self.coerce_try_ok(b, r, ok_ty, w, kind, span)?;
                        return Ok(r);
                    }
                    return Ok(r);
                }
                // Nested `inner??`: `inner` evaluates to `Wrap<Wrap<T>>`, flatten one layer.
                let outer = self.lower_try_value(b, inner, inner_want, kind)?;
                let (mid_ty, outer_id) = self.unpack_try_operand(outer.ty, kind, span)?;
                let (ok_ty, _) = self.unpack_try_operand(mid_ty, kind, span)?;
                let target_ok = want.unwrap_or(ok_ty);
                let out_ty = self.wrap_ty(target_ok, kind);
                let Type::Def(out_id) = *self.program.ty(out_ty) else { unreachable!() };
                let mid_local = b.fresh("__try_mid", mid_ty, span);
                let mid_expr = self.mk(K::Local(mid_local), mid_ty, span);
                let mid_expr = self.coerce_try_ok(b, mid_expr, ok_ty, target_ok, kind, span)?;
                Ok(self.match_try_branch(
                    b, outer, outer_id, mid_local, mid_expr, out_ty, out_id, kind, span,
                ))
            }
            ExprKind::Block(block) => {
                b.enter();
                let res = self.lower_try_stmts_value(b, &block.stmts, &block.tail, want, kind);
                b.leave();
                res
            }
            ExprKind::If { cond, then, otherwise } => {
                let Some(otherwise) = otherwise else {
                    return err(span, "this `if` needs an `else`");
                };
                let bool_ty = self.bool_ty();
                let lower_branches =
                    |this: &mut Self, b: &mut Body| -> R<(ir::Expr, ir::Expr, Ty)> {
                        b.enter();
                        let t = this.lower_try_stmts_value(b, &then.stmts, &then.tail, want, kind);
                        b.leave();
                        let t = t?;
                        let (t_ok, _) = this.unpack_try_operand(t.ty, kind, then.span)?;
                        let e_want = want.or_else(|| Some(this.sibling_ty(t_ok)));
                        let o = this.lower_try_value(b, otherwise, e_want, kind)?;
                        let (o_ok, _) = this.unpack_try_operand(o.ty, kind, otherwise.span)?;
                        let joined_ok = if let Some(w) = want {
                            w
                        } else if t_ok == o_ok {
                            t_ok
                        } else {
                            this.expect_ty(o_ok, t_ok, otherwise.span)?;
                            t_ok
                        };
                        let t = this.coerce_try_ok(b, t, t_ok, joined_ok, kind, then.span)?;
                        let o = this.coerce_try_ok(b, o, o_ok, joined_ok, kind, otherwise.span)?;
                        let out_ty = t.ty;
                        Ok((t, o, out_ty))
                    };
                if expr_has_try(cond) {
                    let cond_w = self.lower_try_value(b, cond, Some(bool_ty), kind)?;
                    let (_, scr_id) = self.unpack_try_operand(cond_w.ty, kind, cond.span)?;
                    let c_local = b.fresh("__try_cond", bool_ty, cond.span);
                    let c_expr = self.mk(K::Local(c_local), bool_ty, cond.span);
                    let (then_ir, else_ir, out_ty) = lower_branches(self, b)?;
                    let Type::Def(out_id) = *self.program.ty(out_ty) else { unreachable!() };
                    let if_ir = self.mk(
                        K::If {
                            cond: Box::new(c_expr),
                            then: Box::new(then_ir),
                            otherwise: Box::new(else_ir),
                        },
                        out_ty,
                        span,
                    );
                    Ok(self.match_try_branch(
                        b, cond_w, scr_id, c_local, if_ir, out_ty, out_id, kind, span,
                    ))
                } else {
                    let cond_ir = self.expr(b, cond, Some(bool_ty))?;
                    let (then_ir, else_ir, out_ty) = lower_branches(self, b)?;
                    Ok(self.mk(
                        K::If {
                            cond: Box::new(cond_ir),
                            then: Box::new(then_ir),
                            otherwise: Box::new(else_ir),
                        },
                        out_ty,
                        span,
                    ))
                }
            }
            ExprKind::Binary {
                op: op @ (BinaryOp::And | BinaryOp::Or | BinaryOp::Implies),
                lhs,
                rhs,
            } => {
                // Preserve short-circuit evaluation when the RHS contains `?`.
                let bool_ty = self.bool_ty();
                let lhs_w = self.lower_try_value(b, lhs, Some(bool_ty), kind)?;
                let (_, scr_id) = self.unpack_try_operand(lhs_w.ty, kind, lhs.span)?;
                let l_local = b.fresh("__try_lhs", bool_ty, lhs.span);
                let l_expr = self.mk(K::Local(l_local), bool_ty, lhs.span);
                let rhs_w = self.lower_try_value(b, rhs, Some(bool_ty), kind)?;
                let out_ty = rhs_w.ty;
                let Type::Def(out_id) = *self.program.ty(out_ty) else { unreachable!() };
                let branch = match op {
                    BinaryOp::And => {
                        let f_val = self.mk(K::Bool(false), bool_ty, span);
                        let f_wrap = self.wrap_ok(f_val, kind, span);
                        self.mk(
                            K::If {
                                cond: Box::new(l_expr),
                                then: Box::new(rhs_w),
                                otherwise: Box::new(f_wrap),
                            },
                            out_ty,
                            span,
                        )
                    }
                    BinaryOp::Or => {
                        let t_val = self.mk(K::Bool(true), bool_ty, span);
                        let t_wrap = self.wrap_ok(t_val, kind, span);
                        self.mk(
                            K::If {
                                cond: Box::new(l_expr),
                                then: Box::new(t_wrap),
                                otherwise: Box::new(rhs_w),
                            },
                            out_ty,
                            span,
                        )
                    }
                    BinaryOp::Implies => {
                        let t_val = self.mk(K::Bool(true), bool_ty, span);
                        let t_wrap = self.wrap_ok(t_val, kind, span);
                        self.mk(
                            K::If {
                                cond: Box::new(l_expr),
                                then: Box::new(rhs_w),
                                otherwise: Box::new(t_wrap),
                            },
                            out_ty,
                            span,
                        )
                    }
                    _ => unreachable!(),
                };
                Ok(self.match_try_branch(
                    b, lhs_w, scr_id, l_local, branch, out_ty, out_id, kind, span,
                ))
            }
            _ => {
                // Hoist direct `?`-bearing subexpressions — plus any preceding fallible
                // subexpressions so left-to-right evaluation order is preserved — into
                // fresh hygienic bindings (`$try_N`, impossible to collide with user names).
                let mut hoisted: Vec<Hoisted> = Vec::new();
                let rewritten = hoist_subexprs(e, &mut self.try_tmp_counter, &mut hoisted);
                if !hoisted.iter().any(|h| h.has_try) {
                    return err(
                        span,
                        "`?` cannot be used inside this expression position; bind it with `let` first",
                    );
                }
                self.lower_hoisted_chain(b, &hoisted, &rewritten, want, kind)
            }
        }
    }

    fn lower_try_stmts_value(
        &mut self,
        b: &mut Body,
        stmts: &[Stmt],
        tail: &Expr,
        want: Option<Ty>,
        kind: TryKind,
    ) -> R<ir::Expr> {
        let Some((first, rest)) = stmts.split_first() else {
            return self.lower_try_value(b, tail, want, kind);
        };
        match first {
            Stmt::Require { span, .. } | Stmt::RequireLet { span, .. } => {
                err(*span, "`require` is a guard of an action; a function has no guards")
            }
            Stmt::Let { pattern, ty, value, span } => {
                let want_v = match ty {
                    Some(t) => Some(self.ty(t)?),
                    None => None,
                };
                if !expr_has_try(value) {
                    let val = self.expr(b, value, want_v)?;
                    let lets = self.let_pattern(b, pattern, val, *span)?;
                    let body = self.lower_try_stmts_value(b, rest, tail, want, kind)?;
                    return Ok(with_lets(lets, body));
                }
                let wrapped = self.lower_try_value(b, value, want_v, kind)?;
                let (val_ty, scr_id) = self.unpack_try_operand(wrapped.ty, kind, value.span)?;
                let ok_local = b.fresh("__try_val", val_ty, *span);
                let ok_expr = self.mk(K::Local(ok_local), val_ty, *span);
                let lets = self.let_pattern(b, pattern, ok_expr, *span)?;
                let body = self.lower_try_stmts_value(b, rest, tail, want, kind)?;
                let out_ty = body.ty;
                let Type::Def(out_id) = *self.program.ty(out_ty) else { unreachable!() };
                let on_ok = with_lets(lets, body);
                Ok(self.match_try_branch(
                    b, wrapped, scr_id, ok_local, on_ok, out_ty, out_id, kind, *span,
                ))
            }
        }
    }

    fn lower_hoisted_chain(
        &mut self,
        b: &mut Body,
        hoisted: &[Hoisted],
        rewritten: &Expr,
        want: Option<Ty>,
        kind: TryKind,
    ) -> R<ir::Expr> {
        let Some((first, rest)) = hoisted.split_first() else {
            let v = self.expr(b, rewritten, want)?;
            return Ok(self.wrap_ok(v, kind, rewritten.span));
        };
        if !first.has_try {
            let val = self.expr(b, &first.expr, None)?;
            b.enter();
            let local = b.bind(&first.ident.text, val.ty, first.ident.span);
            let body = self.lower_hoisted_chain(b, rest, rewritten, want, kind);
            b.leave();
            let body = body?;
            let out_ty = body.ty;
            return Ok(self.mk(
                K::Let { local, value: Box::new(val), body: Box::new(body) },
                out_ty,
                first.expr.span,
            ));
        }
        let wrapped = self.lower_try_value(b, &first.expr, None, kind)?;
        let (val_ty, scr_id) = self.unpack_try_operand(wrapped.ty, kind, first.expr.span)?;
        b.enter();
        let ok_local = b.bind(&first.ident.text, val_ty, first.ident.span);
        let on_ok = self.lower_hoisted_chain(b, rest, rewritten, want, kind);
        b.leave();
        let on_ok = on_ok?;
        let out_ty = on_ok.ty;
        let Type::Def(out_id) = *self.program.ty(out_ty) else { unreachable!() };
        Ok(self.match_try_branch(
            b,
            wrapped,
            scr_id,
            ok_local,
            on_ok,
            out_ty,
            out_id,
            kind,
            first.expr.span,
        ))
    }

    fn wrap_ty(&mut self, inner: Ty, kind: TryKind) -> Ty {
        match kind {
            TryKind::Result { err_ty, .. } => self.result(inner, err_ty),
            TryKind::Option { .. } => self.option(inner),
        }
    }

    fn coerce_try_ok(
        &mut self,
        b: &mut Body,
        expr: ir::Expr,
        from_ok: Ty,
        to_ok: Ty,
        kind: TryKind,
        span: Span,
    ) -> R<ir::Expr> {
        if from_ok == to_ok {
            return Ok(expr);
        }
        self.expect_ty(from_ok, to_ok, span)?;
        let out_ty = self.wrap_ty(to_ok, kind);
        let Type::Def(out_id) = *self.program.ty(out_ty) else { unreachable!() };
        let (_, scr_id) = self.unpack_try_operand(expr.ty, kind, span)?;
        let ok_local = b.fresh("__try_coerce", from_ok, span);
        let ok_val = self.mk(K::Local(ok_local), from_ok, span);
        let coerced = self.coerce_expr(b, ok_val, to_ok);
        let on_ok = self.wrap_ok(coerced, kind, span);
        Ok(self.match_try_branch(b, expr, scr_id, ok_local, on_ok, out_ty, out_id, kind, span))
    }
}

struct Hoisted {
    ident: ast::Ident,
    expr: Expr,
    has_try: bool,
}

/// Returns `true` if `e` is a pure leaf or a context-dependent literal (such as `{}`, `[]`,
/// `None`, `Ok(...)`, `Err(...)`, or a closure) that cannot fail on its own or requires an
/// expected type from its parent position.
fn skip_plain_hoist(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Bool(_)
        | ExprKind::Int(_)
        | ExprKind::BitVec(_)
        | ExprKind::Float(_)
        | ExprKind::Char(_)
        | ExprKind::Str(_)
        | ExprKind::Path(_)
        | ExprKind::GenericPath { .. }
        | ExprKind::SelfValue
        | ExprKind::Hole
        | ExprKind::Closure { .. } => true,
        ExprKind::Set(xs) | ExprKind::Seq(xs) => xs.is_empty(),
        ExprKind::Map(ps) => ps.is_empty(),
        _ => false,
    }
}

fn is_result_ctor_call(e: &Expr) -> bool {
    matches!(
        &e.kind,
        ExprKind::Call { callee, .. }
            if matches!(&callee.kind, ExprKind::Path(p) if p.segments.len() == 1 && matches!(p.segments[0].text.as_str(), "Ok" | "Err"))
    )
}

/// Replaces direct `?`-bearing child expressions of `e` — and any preceding fallible child
/// expressions so strict left-to-right evaluation order is preserved — with fresh hygienic
/// temporary identifiers (`$try_N`).
fn hoist_subexprs(e: &Expr, counter: &mut u32, out: &mut Vec<Hoisted>) -> Expr {
    fn fresh(sub: &Expr, has_try: bool, counter: &mut u32, out: &mut Vec<Hoisted>) -> Expr {
        let id = *counter;
        *counter += 1;
        let ident = ast::Ident { text: format!("$try_{id}"), span: sub.span };
        out.push(Hoisted { ident: ident.clone(), expr: sub.clone(), has_try });
        Expr {
            kind: ExprKind::Path(ast::Path { segments: vec![ident], span: sub.span }),
            span: sub.span,
        }
    }
    fn hoist_plain_or_ctor(sub: &Expr, counter: &mut u32, out: &mut Vec<Hoisted>) -> Expr {
        if skip_plain_hoist(sub) {
            return sub.clone();
        }
        if is_result_ctor_call(sub)
            && let ExprKind::Call { callee, args } = &sub.kind
        {
            let args = args
                .iter()
                .map(|a| ast::Arg {
                    name: a.name.clone(),
                    value: hoist_plain_or_ctor(&a.value, counter, out),
                })
                .collect();
            return Expr {
                kind: ExprKind::Call { callee: callee.clone(), args },
                span: sub.span,
            };
        }
        fresh(sub, false, counter, out)
    }
    fn hoist_seq(subs: &[&Expr], counter: &mut u32, out: &mut Vec<Hoisted>) -> Vec<Expr> {
        let last_try = subs.iter().rposition(|s| expr_has_try(s));
        subs.iter()
            .enumerate()
            .map(|(i, sub)| {
                if expr_has_try(sub) {
                    fresh(sub, true, counter, out)
                } else if last_try.is_some_and(|lt| i < lt) {
                    hoist_plain_or_ctor(sub, counter, out)
                } else {
                    (*sub).clone()
                }
            })
            .collect()
    }

    let kind = match &e.kind {
        ExprKind::Unary { op, operand } => {
            let operand = if expr_has_try(operand) {
                fresh(operand, true, counter, out)
            } else {
                operand.as_ref().clone()
            };
            ExprKind::Unary { op: *op, operand: Box::new(operand) }
        }
        ExprKind::Binary { op, lhs, rhs } => {
            let mut r = hoist_seq(&[lhs.as_ref(), rhs.as_ref()], counter, out);
            let rhs = Box::new(r.pop().unwrap());
            let lhs = Box::new(r.pop().unwrap());
            ExprKind::Binary { op: *op, lhs, rhs }
        }
        ExprKind::Call { callee, args } => {
            let callee_try = expr_has_try(callee);
            let arg_refs: Vec<&Expr> = args.iter().map(|a| &a.value).collect();
            let callee_out = if callee_try {
                fresh(callee, true, counter, out)
            } else if arg_refs.iter().any(|a| expr_has_try(a)) && !skip_plain_hoist(callee) {
                hoist_plain_or_ctor(callee, counter, out)
            } else {
                callee.as_ref().clone()
            };
            let arg_outs = hoist_seq(&arg_refs, counter, out);
            let args = args
                .iter()
                .zip(arg_outs)
                .map(|(a, value)| ast::Arg { name: a.name.clone(), value })
                .collect();
            ExprKind::Call { callee: Box::new(callee_out), args }
        }
        ExprKind::Method { receiver, method, args } => {
            let mut refs: Vec<&Expr> = Vec::with_capacity(1 + args.len());
            refs.push(receiver.as_ref());
            for a in args {
                refs.push(&a.value);
            }
            let mut outs = hoist_seq(&refs, counter, out).into_iter();
            let receiver = Box::new(outs.next().unwrap());
            let args = args
                .iter()
                .zip(outs)
                .map(|(a, value)| ast::Arg { name: a.name.clone(), value })
                .collect();
            ExprKind::Method { receiver, method: method.clone(), args }
        }
        ExprKind::Field { base, field } => {
            let base = if expr_has_try(base) {
                fresh(base, true, counter, out)
            } else {
                base.as_ref().clone()
            };
            ExprKind::Field { base: Box::new(base), field: field.clone() }
        }
        ExprKind::Component { base, index, index_span } => {
            let base = if expr_has_try(base) {
                fresh(base, true, counter, out)
            } else {
                base.as_ref().clone()
            };
            ExprKind::Component { base: Box::new(base), index: *index, index_span: *index_span }
        }
        ExprKind::Index { base, index } => {
            let mut r = hoist_seq(&[base.as_ref(), index.as_ref()], counter, out);
            let index = Box::new(r.pop().unwrap());
            let base = Box::new(r.pop().unwrap());
            ExprKind::Index { base, index }
        }
        ExprKind::Tuple(xs) => {
            let refs: Vec<&Expr> = xs.iter().collect();
            ExprKind::Tuple(hoist_seq(&refs, counter, out))
        }
        ExprKind::Set(xs) => {
            let refs: Vec<&Expr> = xs.iter().collect();
            ExprKind::Set(hoist_seq(&refs, counter, out))
        }
        ExprKind::Seq(xs) => {
            let refs: Vec<&Expr> = xs.iter().collect();
            ExprKind::Seq(hoist_seq(&refs, counter, out))
        }
        ExprKind::Map(ps) => {
            let mut refs: Vec<&Expr> = Vec::with_capacity(ps.len() * 2);
            for (k, v) in ps {
                refs.push(k);
                refs.push(v);
            }
            let mut outs = hoist_seq(&refs, counter, out).into_iter();
            let pairs = ps
                .iter()
                .map(|_| (outs.next().unwrap(), outs.next().unwrap()))
                .collect();
            ExprKind::Map(pairs)
        }
        ExprKind::Range { lo, hi, inclusive } => {
            let mut r = hoist_seq(&[lo.as_ref(), hi.as_ref()], counter, out);
            let hi = Box::new(r.pop().unwrap());
            let lo = Box::new(r.pop().unwrap());
            ExprKind::Range { lo, hi, inclusive: *inclusive }
        }
        ExprKind::Struct { path, type_args, fields, base } => {
            // Evaluate spread `..base` FIRST, then explicit field values left-to-right.
            let mut refs: Vec<&Expr> = Vec::new();
            if let Some(b) = base {
                refs.push(b.as_ref());
            }
            for (_, v) in fields {
                if let Some(val) = v {
                    refs.push(val);
                }
            }
            let mut outs = hoist_seq(&refs, counter, out).into_iter();
            let base = base.as_ref().map(|_| Box::new(outs.next().unwrap()));
            let fields = fields
                .iter()
                .map(|(id, v)| (id.clone(), v.as_ref().map(|_| outs.next().unwrap())))
                .collect();
            ExprKind::Struct { path: path.clone(), type_args: type_args.clone(), fields, base }
        }
        other => other.clone(),
    };
    Expr { kind, span: e.span }
}
