//! Resolve concrete reads after a table would otherwise require an
//! infinite domain or incompatible value layouts. All selected keys are
//! checked against their original binders. Every EXCEPT update must be a
//! closed total value, even if the eventual lookup uses a different key.

use super::flatten_cart_prod;
use crate::action::{free_idents, subst_expr};
use crate::ast::*;
use crate::parse::map_expr_children_mut;
use std::collections::{HashMap, HashSet};

pub(super) fn specialize(module: &TlaModule, cfg: &crate::cfg::TlcConfig) -> Option<TlaModule> {
    if !cfg.constants.is_empty()
        || module.defs.iter().any(|d| matches!(d.name.as_str(), "Int" | "Nat"))
    {
        return None;
    }
    let tables = module
        .defs
        .iter()
        .filter(|d| {
            d.params.is_empty()
                && !d.is_recursive
                && matches!(d.body.kind, ExprKind::FuncLit { .. } | ExprKind::Except { .. })
        })
        .map(|d| (d.name.as_str(), &d.body))
        .collect::<HashMap<_, _>>();
    if tables.is_empty() {
        return None;
    }
    let mut result = None;
    for (index, def) in module.defs.iter().enumerate() {
        if !def.params.is_empty() || tables.contains_key(def.name.as_str()) {
            continue;
        }
        let mut changed = false;
        let body = rewrite(&def.body, &tables, &mut changed);
        if changed {
            result.get_or_insert_with(|| module.clone()).defs[index].body = body;
        }
    }
    result
}

type Defs<'a> = HashMap<&'a str, &'a Expr>;

fn rewrite(e: &Expr, defs: &Defs<'_>, changed: &mut bool) -> Expr {
    match &e.kind {
        ExprKind::Let { defs: aliases, body }
            if aliases.iter().all(|d| {
                d.params.is_empty()
                    && !d.is_recursive
                    && !defs.contains_key(d.name.as_str())
                    && !matches!(d.name.as_str(), "Int" | "Nat")
            }) =>
        {
            let mut local = defs.clone();
            for alias in aliases {
                local.insert(alias.name.as_str(), &alias.body);
            }
            let body = rewrite(body, &local, changed);
            let mut used = HashSet::new();
            free_idents(&body, &mut used);
            if aliases.iter().all(|d| !used.contains(&d.name)) {
                return body;
            }
            Expr::new(ExprKind::Let { defs: aliases.clone(), body: Box::new(body) }, e.span)
        }
        ExprKind::FuncApply { .. } | ExprKind::FieldAccess(..) => {
            if let Some(Cell::Data(item)) = read(e, defs, 0) {
                *changed = true;
                return item;
            }
            e.clone()
        }
        ExprKind::ConjList(_)
        | ExprKind::DisjList(_)
        | ExprKind::Infix(..)
        | ExprKind::If { .. }
        | ExprKind::Prefix(PrefixOp::Not, _) => {
            map_expr_children_mut(e, &mut |child| rewrite(child, defs, changed))
        }
        _ => e.clone(),
    }
}

// Keep arithmetic in the source expression. Check totality before
// discarding an earlier update, including integer overflow.
fn number(expr: &Expr) -> Option<i32> {
    match &expr.kind {
        ExprKind::Int(n) => i32::try_from(*n).ok(),
        ExprKind::Prefix(PrefixOp::Neg, v) => number(v)?.checked_neg(),
        ExprKind::Infix(InfixOp::Add, a, b) => number(a)?.checked_add(number(b)?),
        ExprKind::Infix(InfixOp::Sub, a, b) => number(a)?.checked_sub(number(b)?),
        ExprKind::Infix(InfixOp::Mul, a, b) => number(a)?.checked_mul(number(b)?),
        _ => None,
    }
}

fn coordinate(domain: &Expr, item: &Expr) -> Option<i32> {
    let n = number(item)?;
    let valid = match &domain.kind {
        ExprKind::IntSet => true,
        ExprKind::NatSet => n >= 0,
        ExprKind::Infix(InfixOp::Range, a, b) => (number(a)?..=number(b)?).contains(&n),
        ExprKind::SetLit(xs) => xs.iter().map(number).collect::<Option<Vec<_>>>()?.contains(&n),
        _ => false,
    };
    valid.then_some(n)
}

// The binder fixes the tuple layout, so a flat vector of validated
// coordinates gives the same key for f[i,j] and f[<<i,j>>].
fn select(function: &Expr, args: &[Expr]) -> Option<(Vec<i32>, Expr)> {
    let ExprKind::FuncLit { bounds, body } = &function.kind else { return None };
    // A finite table may demand entries other than the selected point.
    // Only expand finite projections made entirely of total fields.
    let field = |e: &Expr| matches!(e.kind, ExprKind::Ident(_)) || number(e).is_some();
    if !bounds.iter().any(|b| matches!(b.domain.kind, ExprKind::IntSet | ExprKind::NatSet))
        && !field(body)
        && !matches!(&body.kind,ExprKind::RecordLit(fields) if fields.iter().all(|(_,v)|field(v)))
    {
        return None;
    }
    let arity: usize = bounds.iter().map(|b| b.pats.len()).sum();
    let args = match args {
        [Expr { kind: ExprKind::TupleLit(items), .. }] if arity > 1 => items.as_slice(),
        _ => args,
    };
    let point;
    let args = if arity == 1 && args.len() > 1 {
        point = Expr::new(ExprKind::TupleLit(args.to_vec()), function.span);
        std::slice::from_ref(&point)
    } else {
        args
    };
    if arity != args.len() {
        return None;
    }
    let mut args = args.iter();
    let mut key = Vec::new();
    let mut bindings = HashMap::new();
    for bound in bounds {
        for pat in &bound.pats {
            let arg = args.next()?;
            match pat {
                BoundPat::Ident(name) => {
                    key.push(coordinate(&bound.domain, arg)?);
                    bindings.insert(name.clone(), arg.clone());
                }
                BoundPat::Tuple(names) => {
                    let ExprKind::TupleLit(items) = &arg.kind else { return None };
                    let mut domains = Vec::new();
                    flatten_cart_prod(&bound.domain, &mut domains);
                    if domains.len() != items.len() || names.len() != items.len() {
                        return None;
                    }
                    for ((name, item), domain) in names.iter().zip(items).zip(domains) {
                        key.push(coordinate(domain, item)?);
                        bindings.insert(name.clone(), item.clone());
                    }
                }
            }
        }
    }
    Some((key, subst_expr(body, &bindings)))
}

enum Cell {
    Data(Expr),
    Table { function: Expr, edits: HashMap<Vec<i32>, Cell> },
}

impl Cell {
    fn take(&mut self, args: &[Expr]) -> Option<(Vec<i32>, Cell)> {
        let Self::Table { function, edits } = self else {
            return None;
        };
        let (key, body) = select(function, args)?;
        let value = match edits.remove(&key) {
            Some(value) => value,
            None => cell(body)?,
        };
        Some((key, value))
    }

    fn update(&mut self, path: &[ExceptStep], value: &Expr) -> Option<()> {
        match path.split_first() {
            Some((ExceptStep::Index(args), tail)) => {
                let (key, mut item) = self.take(args)?;
                item.update(tail, value)?;
                let Self::Table { edits, .. } = self else { return None };
                edits.insert(key, item);
            }
            Some((ExceptStep::Field(name), [])) => {
                let Self::Data(Expr { kind: ExprKind::RecordLit(fields), .. }) = self else {
                    return None;
                };
                let (_, old) = fields.iter_mut().find(|(field, _)| field == name)?;
                let new = previous(value, old);
                number(&new)?;
                *old = new;
            }
            None => {
                let Self::Data(old) = self else { return None };
                *self = cell(previous(value, old))?;
            }
            _ => return None,
        }
        Some(())
    }
}

fn previous(e: &Expr, old: &Expr) -> Expr {
    match e.kind {
        ExprKind::PrevFuncVal => number(old)
            .map_or_else(|| old.clone(), |n| Expr::new(ExprKind::Int(n.into()), old.span)),
        ExprKind::Except { .. } => e.clone(),
        _ => map_expr_children_mut(e, &mut |c| previous(c, old)),
    }
}

fn cell(value: Expr) -> Option<Cell> {
    match &value.kind {
        ExprKind::FuncLit { bounds, .. }
            if bounds.iter().all(|b| matches!(b.domain.kind, ExprKind::IntSet)) =>
        {
            Some(Cell::Table { function: value, edits: HashMap::new() })
        }
        ExprKind::RecordLit(fields) if fields.iter().all(|(_, v)| number(v).is_some()) => {
            Some(Cell::Data(value))
        }
        _ => number(&value).map(|_| Cell::Data(value)),
    }
}

fn read(e: &Expr, defs: &Defs<'_>, depth: usize) -> Option<Cell> {
    if depth > 24 {
        return None;
    }
    match &e.kind {
        ExprKind::Ident(name) => read(defs.get(name.as_str())?, defs, depth + 1),
        ExprKind::FuncLit { .. } => {
            Some(Cell::Table { function: e.clone(), edits: HashMap::new() })
        }
        ExprKind::FuncApply { base, args } => {
            read(base, defs, depth + 1)?.take(args).map(|(_, item)| item)
        }
        ExprKind::FieldAccess(record, field) => {
            let Cell::Data(Expr { kind: ExprKind::RecordLit(fields), .. }) =
                read(record, defs, depth + 1)?
            else {
                return None;
            };
            fields.into_iter().find(|(n, _)| n == field).map(|(_, v)| Cell::Data(v))
        }
        ExprKind::Except { base, updates } => {
            let mut table = read(base, defs, depth + 1)?;
            for u in updates {
                if u.path.len() > 24 {
                    return None;
                }
                table.update(&u.path, &u.value)?;
            }
            Some(table)
        }
        _ => None,
    }
}
