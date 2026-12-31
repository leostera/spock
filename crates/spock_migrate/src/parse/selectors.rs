//! Resolve selectors inside closed ASSUME clauses while both parsed arguments
//! and the source operator bodies still exist. Inlining a LET or a higher-order
//! call first loses its selectable binding. Never evaluate the parent operator
//! to obtain a subexpression.

use super::{Lowering, lower_expr, map_expr_children_mut, text_of};
use crate::action::subst_expr;
use crate::ast::*;
use std::collections::HashMap;
use tree_sitter::Node;
pub(super) mod scoped;

pub(super) fn expand(
    root: Node<'_>,
    src: &Lowering<'_>,
    defs: &[OpDef],
    assumes: &mut [AssumeDecl],
) {
    let ops = defs.iter().map(|d| (d.name.as_str(), d)).collect::<HashMap<_, _>>();
    fn walk(e: &Expr, root: Node<'_>, src: &Lowering<'_>, ops: &HashMap<&str, &OpDef>) -> Expr {
        match &e.kind {
            ExprKind::ModuleRef { .. } => resolve(e, root, src, ops).unwrap_or_else(|| e.clone()),
            ExprKind::Apply { .. }
            | ExprKind::Infix(..)
            | ExprKind::Prefix(..)
            | ExprKind::ConjList(_)
            | ExprKind::DisjList(_) => map_expr_children_mut(e, &mut |c| walk(c, root, src, ops)),
            _ => e.clone(),
        }
    }
    for a in assumes {
        a.expr = walk(&a.expr, root, src, &ops);
    }
}

enum Step {
    Named(String, Vec<Expr>),
    Position(usize),
    Angle(usize),
    Body(Vec<Expr>),
    Operator,
    Identity,
}

fn step(node: Node<'_>, src: &Lowering<'_>) -> Option<Step> {
    let n = match node.kind() {
        "subexpr_component" | "subexpr_tree_nav" => node.named_child(0)?,
        _ => node,
    };
    match n.kind() {
        "identifier_ref" => Some(Step::Named(text_of(n, src).into(), vec![])),
        "bound_op" => {
            let ExprKind::Apply { callee, args } = lower_expr(n, src).kind else { return None };
            let name = match callee.kind {
                ExprKind::Ident(name) => name,
                _ if n.child_by_field_name("name").is_some_and(|id| text_of(id, src) == "++") => {
                    "++".to_owned()
                }
                _ => return None,
            };
            Some(Step::Named(name, args))
        }
        "operator_args" => {
            Some(Step::Body(n.named_children(&mut n.walk()).map(|c| lower_expr(c, src)).collect()))
        }
        "address" => Some(Step::Operator),
        "colon" => Some(Step::Identity),
        "langle_bracket" => Some(Step::Angle(0)),
        "rangle_bracket" => Some(Step::Angle(1)),
        "child_id" => text_of(n, src).parse::<usize>().ok()?.checked_sub(1).map(Step::Position),
        _ => None,
    }
}

fn formals(d: &OpDef) -> Option<Vec<String>> {
    if d.is_recursive || d.params.iter().any(|p| p.arity != 0) {
        return None;
    }
    Some(d.params.iter().map(|p| p.name.clone()).collect())
}

fn apply(params: Vec<String>, body: &Expr, args: &[Expr]) -> Option<Expr> {
    if params.len() != args.len() {
        return None;
    }
    let bindings = params.into_iter().zip(args.iter().cloned()).collect();
    Some(subst_expr(body, &bindings))
}

fn resolve(
    e: &Expr,
    root: Node<'_>,
    src: &Lowering<'_>,
    ops: &HashMap<&str, &OpDef>,
) -> Option<Expr> {
    let node = root.descendant_for_byte_range(e.span.start, e.span.end)?;
    let parts = steps(node, src)?;
    let (Step::Named(head, actuals), path) = parts.split_first()? else { return None };
    let def = *ops.get(head.as_str())?;
    if path.is_empty()
        || def.span.end > e.span.start
        || path.iter().any(|s| matches!(s, Step::Named(n, _) if n == "++"))
    {
        return None;
    }
    // A bad path must not fall through to the legacy action-selector
    // convention that treats any single expression as its own !1.
    Some(
        select(def, actuals, path)
            .unwrap_or_else(|| Expr::new(ExprKind::Unsupported(text_of(node, src).into()), e.span)),
    )
}

fn steps(node: Node<'_>, src: &Lowering<'_>) -> Option<Vec<Step>> {
    let mut parts = Vec::new();
    for ch in node.named_children(&mut node.walk()) {
        if ch.kind() == "subexpr_prefix" {
            for slot in ch.named_children(&mut ch.walk()) {
                parts.push(step(slot, src)?);
            }
        } else {
            parts.push(step(ch, src)?);
        }
    }
    Some(parts)
}

fn select(def: &OpDef, actuals: &[Expr], path: &[Step]) -> Option<Expr> {
    let mut current = apply(formals(def)?, &def.body, actuals)?;
    let mut steps = path.iter();
    while let Some(part) = steps.next() {
        use ExprKind::*;
        current = match (part, &current.kind) {
            (Step::Identity, _) => continue,
            (Step::Position(i), Case { arms, other }) => {
                let Step::Position(j) = steps.next()? else { return None };
                match (arms.get(*i), *j) {
                    (Some((guard, _)), 0) => guard.clone(),
                    (Some((_, v)), 1) => v.clone(),
                    (None, 1) if *i == arms.len() => *other.clone()?,
                    _ => return None,
                }
            }
            (Step::Angle(i), Infix(..) | FuncApply { .. } | Prefix(..) | Postfix(..)) => {
                operand(&current, *i)?
            }
            (Step::Angle(i), Apply { args, .. }) if args.len() <= 2 => operand(&current, *i)?,
            (Step::Position(_), Let { .. }) if steps.len() > 0 => return None,
            (Step::Position(i), _) => operand(&current, *i)?,
            (Step::Named(name, args), Let { defs, .. }) => {
                let [local] = defs.as_slice() else { return None };
                if &local.name != name {
                    return None;
                }
                let params = formals(local)?;
                if args.is_empty() && !params.is_empty() {
                    Expr::new(Lambda { params, body: Box::new(local.body.clone()) }, current.span)
                } else {
                    apply(params, &local.body, args)?
                }
            }
            (
                Step::Operator | Step::Body(_),
                Quant { bounds, body, .. } | FuncLit { bounds, body },
            ) => {
                let mut params = vec![];
                for pat in bounds.iter().flat_map(|b| &b.pats) {
                    let BoundPat::Ident(n) = pat else { return None };
                    params.push(n.clone());
                }
                if let Step::Body(args) = part {
                    apply(params, body, args)?
                } else {
                    Expr::new(Lambda { params, body: body.clone() }, current.span)
                }
            }
            _ => return None,
        };
    }
    Some(current)
}

fn operand(e: &Expr, i: usize) -> Option<Expr> {
    use ExprKind::*;
    match &e.kind {
        ConjList(xs) | DisjList(xs) | Apply { args: xs, .. } => xs.get(i).cloned(),
        Prefix(_, v) | Postfix(_, v) | Except { base: v, .. } if i == 0 => Some((**v).clone()),
        Infix(_, a, b)
        | Stutter { action: a, vars: b, .. }
        | Fairness { vars: a, action: b, .. } => [a.as_ref(), b.as_ref()].get(i).copied().cloned(),
        FuncApply { base, args } if args.len() == 1 => {
            [base.as_ref(), &args[0]].get(i).map(|c| (**c).clone())
        }
        FieldAccess(base, _) if i == 0 => Some((**base).clone()),
        FieldAccess(_, field) if i == 1 => Some(Expr::new(Str(field.clone()), e.span)),
        RecordLit(fields) | RecordSet(fields) => fields.get(i).map(|(_, v)| v.clone()),
        If { cond, then_br, else_br } => {
            [cond.as_ref(), then_br.as_ref(), else_br.as_ref()].get(i).copied().cloned()
        }
        Quant { bounds, .. } | FuncLit { bounds, .. } => bounds.get(i).map(|b| b.domain.clone()),
        // The first operand is the body under its original lexical scope.
        Let { defs, .. } if i == 0 && !defs.is_empty() => Some(e.clone()),
        _ => None,
    }
}
