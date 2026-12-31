//! Specialize concrete lookups in curried recursive functions. An outer
//! index can return another function or a number depending on the next key.
//! Building all nested maps eagerly also calls the same outer function while
//! it is still under construction. Follow only the selected keys instead.

use super::{expr_mentions_ident, map_expr_children_mut};
use crate::action::subst_expr;
use crate::ast::*;
use std::collections::HashMap;

pub(super) fn specialize(module: &mut TlaModule, cfg: &crate::cfg::TlcConfig) {
    if !cfg.constants.is_empty() || !module.instances.is_empty() {
        return;
    }
    let mut tables = HashMap::new();
    for def in &module.defs {
        if def.params.is_empty()
            && let ExprKind::FuncLit { body, .. } = &def.body.kind
            && matches!(body.kind, ExprKind::FuncLit { .. })
            && expr_mentions_ident(body, &def.name)
        {
            tables.insert(def.name.clone(), def.body.clone());
        }
    }
    if tables.is_empty() {
        return;
    }
    let mut reader = Reader { tables, remaining: 4096 };
    for def in &mut module.defs {
        if def.params.is_empty() && !reader.tables.contains_key(&def.name) {
            def.body = reader.rewrite(&def.body);
        }
    }
}

// Limit compile-time arithmetic to total operations on small integers.
// State-dependent expressions still run inside the model checker.
fn integer(e: &Expr) -> Option<i32> {
    match &e.kind {
        ExprKind::Int(n) => i32::try_from(*n).ok(),
        ExprKind::Infix(InfixOp::Add, a, b) => integer(a)?.checked_add(integer(b)?),
        ExprKind::Infix(InfixOp::Sub, a, b) => integer(a)?.checked_sub(integer(b)?),
        _ => None,
    }
}

fn interval(domain: &Expr) -> Option<(i32, i32)> {
    let ExprKind::Infix(InfixOp::Range, lo, hi) = &domain.kind else { return None };
    Some((integer(lo)?, integer(hi)?))
}

struct Reader {
    tables: HashMap<String, Expr>,
    remaining: usize,
}

impl Reader {
    fn candidate(&self, mut e: &Expr) -> bool {
        while let ExprKind::FuncApply { base, .. } = &e.kind {
            e = base;
        }
        matches!(&e.kind, ExprKind::Ident(name) if self.tables.contains_key(name))
    }

    fn rewrite(&mut self, e: &Expr) -> Expr {
        // Never move a function body under a binder that could capture one of
        // its free variables. Leave unresolved and dynamic reads intact.
        match &e.kind {
            ExprKind::Prefix(PrefixOp::Domain, base) if self.candidate(base) => {
                // DOMAIN of the recursive function itself only needs the
                // binder sets. DOMAIN of a row demands its entries, even if
                // the result is compared with a literal range.
                if let ExprKind::Ident(name) = &base.kind
                    && let ExprKind::FuncLit { bounds, .. } = &self.tables[name].kind
                    && let Some(dom) = product(bounds)
                {
                    return dom;
                }
                if let ExprKind::FuncApply { .. } = base.kind
                    && let Some(row) = self.read(base, 0).and_then(|v| self.domain(&v, 0))
                {
                    return row;
                }
            }
            ExprKind::FuncApply { .. } if self.candidate(e) => {
                if let Some(value) = self.read(e, 0).and_then(|v| self.materialize(v)) {
                    return value;
                }
            }
            ExprKind::ConjList(_)
            | ExprKind::DisjList(_)
            | ExprKind::Infix(..)
            | ExprKind::If { .. }
            | ExprKind::Prefix(PrefixOp::Not, _) => {
                return map_expr_children_mut(e, &mut |c| self.rewrite(c));
            }
            _ => {}
        }
        e.clone()
    }

    fn read(&mut self, e: &Expr, depth: usize) -> Option<Expr> {
        if depth > 64 || self.remaining == 0 {
            return None;
        }
        self.remaining -= 1;
        match &e.kind {
            ExprKind::Ident(n) => Some(self.tables.get(n).unwrap_or(e).clone()),
            ExprKind::Int(_) | ExprKind::FuncLit { .. } => Some(e.clone()),
            ExprKind::FuncApply { base, args } => {
                let ExprKind::FuncLit { bounds, body } = self.read(base, depth + 1)?.kind else {
                    return None;
                };
                let mut args = args.iter();
                let mut actuals = HashMap::new();
                for bound in bounds {
                    let (lo, hi) = interval(&bound.domain)?;
                    for pat in bound.pats {
                        let BoundPat::Ident(name) = pat else { return None };
                        let arg = args.next()?;
                        let n = integer(arg)?;
                        if !(lo..=hi).contains(&n) {
                            return None;
                        }
                        actuals.insert(name, Expr::new(ExprKind::Int(n.into()), arg.span));
                    }
                }
                if args.next().is_some() {
                    return None;
                }
                self.read(&subst_expr(&body, &actuals), depth + 1)
            }
            ExprKind::If { cond, then_br, else_br } => {
                let ExprKind::Infix(InfixOp::Eq, a, b) = &cond.kind else { return None };
                self.read(if integer(a)? == integer(b)? { then_br } else { else_br }, depth + 1)
            }
            ExprKind::Infix(
                op @ (InfixOp::Add | InfixOp::Sub | InfixOp::Mul | InfixOp::Div | InfixOp::Mod),
                a,
                b,
            ) => {
                let left = Box::new(self.read(a, depth + 1)?);
                let right = Box::new(self.read(b, depth + 1)?);
                Some(Expr::new(ExprKind::Infix(op.clone(), left, right), e.span))
            }
            _ => None,
        }
    }

    // Keep expansion small, including when a recursive row contains functions.
    fn entries(&mut self, bound: &QuantBound, body: &Expr) -> Option<Vec<(Expr, Expr)>> {
        let [BoundPat::Ident(name)] = bound.pats.as_slice() else { return None };
        let (lo, hi) = interval(&bound.domain)?;
        if !(0..16).contains(&hi.checked_sub(lo)?) {
            return None;
        }
        (lo..=hi)
            .map(|i| {
                let arg = Expr::new(ExprKind::Int(i.into()), body.span);
                let actuals = HashMap::from([(name.clone(), arg.clone())]);
                let cell = self.read(&subst_expr(body, &actuals), 0)?;
                Some((arg, cell))
            })
            .collect()
    }

    // A row can contain heterogeneous values. Force them in increasing
    // index order before projecting its domain from the final tuple slot.
    fn domain(&mut self, row: &Expr, depth: usize) -> Option<Expr> {
        if depth > 16 {
            return None;
        }
        let ExprKind::FuncLit { bounds, body } = &row.kind else { return None };
        let [bound] = bounds.as_slice() else { return None };
        let mut items = Vec::new();
        for (_, cell) in self.entries(bound, body)? {
            items.push(if matches!(cell.kind, ExprKind::FuncLit { .. }) {
                self.domain(&cell, depth + 1)?
            } else {
                cell
            });
        }
        items.push(bound.domain.clone());
        let index = Expr::new(ExprKind::Int(items.len() as i64), row.span);
        let base = Expr::new(ExprKind::TupleLit(items), row.span);
        Some(Expr::new(ExprKind::FuncApply { base: Box::new(base), args: vec![index] }, row.span))
    }

    // A function can also be compared as a value. Materialize a small finite
    // remainder only if all of its entries are provably total integers.
    fn materialize(&mut self, value: Expr) -> Option<Expr> {
        let ExprKind::FuncLit { bounds, body } = &value.kind else { return Some(value) };
        let [bound] = bounds.as_slice() else { return None };
        let [BoundPat::Ident(name)] = bound.pats.as_slice() else { return None };
        let mut result = None;
        for (arg, cell) in self.entries(bound, body)?.into_iter().rev() {
            integer(&cell)?;
            result = Some(if let Some(rest) = result {
                let k = Expr::new(ExprKind::Ident(name.clone()), value.span);
                let cond =
                    Expr::new(ExprKind::Infix(InfixOp::Eq, Box::new(k), Box::new(arg)), value.span);
                Expr::new(
                    ExprKind::If {
                        cond: Box::new(cond),
                        then_br: Box::new(cell),
                        else_br: Box::new(rest),
                    },
                    value.span,
                )
            } else {
                cell
            });
        }
        Some(Expr::new(
            ExprKind::FuncLit { bounds: bounds.clone(), body: Box::new(result?) },
            value.span,
        ))
    }
}

fn product(bounds: &[QuantBound]) -> Option<Expr> {
    let mut keys = None;
    for b in bounds {
        interval(&b.domain)?;
        for p in &b.pats {
            let BoundPat::Ident(_) = p else { return None };
            keys = Some(if let Some(prev) = keys {
                Expr::new(
                    ExprKind::Infix(InfixOp::CartProd, Box::new(prev), Box::new(b.domain.clone())),
                    b.domain.span,
                )
            } else {
                b.domain.clone()
            });
        }
    }
    keys
}
