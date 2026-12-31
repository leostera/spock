//! Heterogeneous sets of closed, singleton-domain functions can carry
//! different result types. Compare domains before payloads, and project
//! a filtered set only after its keys are known. Recognize the actual
//! definitions, including the domain guard, irrespective of library names.

use crate::action::subst_expr;
use crate::ast::*;
use crate::parse::map_expr_children_mut;
use std::collections::{HashMap, HashSet};

type Operators<'a> = HashMap<&'a str, &'a OpDef>;

pub(super) fn specialize(module: &TlaModule, cfg: &crate::cfg::TlcConfig) -> Option<TlaModule> {
    if !cfg.constants.is_empty() {
        return None;
    }
    let ops: Operators<'_> = module
        .defs
        .iter()
        .filter(|d| {
            !d.params.is_empty() && !d.is_recursive && d.params.iter().all(|p| p.arity == 0)
        })
        .map(|d| (d.name.as_str(), d))
        .collect();
    let mut values = HashMap::new();
    for def in &module.defs {
        if def.is_recursive || !def.params.is_empty() {
            continue;
        }
        let body = match &def.body.kind {
            ExprKind::Apply { args, .. } if args.iter().all(data) => {
                let Some(body) = expand(&def.body, &ops) else { continue };
                body
            }
            ExprKind::FuncLit { .. } => def.body.clone(),
            _ => continue,
        };
        if entry(&body).is_some() {
            values.insert(def.name.clone(), body);
        }
    }
    if values.is_empty() {
        return None;
    }
    let mut result = None;
    for (i, d) in module.defs.iter().enumerate() {
        if !d.params.is_empty() || values.contains_key(&d.name) {
            continue;
        }
        let mut changed = false;
        let body = rewrite(&d.body, &ops, &values, &mut changed);
        if changed {
            result.get_or_insert_with(|| module.clone()).defs[i].body = body;
        }
    }
    result
}

fn data(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Str(_) | ExprKind::Bool(_) => true,
        ExprKind::Int(n) => i32::try_from(*n).is_ok(),
        ExprKind::RecordLit(fields) => {
            let mut seen = HashSet::new();
            fields.iter().all(|(n, v)| seen.insert(n) && data(v))
        }
        _ => false,
    }
}

fn expand(e: &Expr, ops: &Operators<'_>) -> Option<Expr> {
    let ExprKind::Apply { callee, args } = &e.kind else { return None };
    let ExprKind::Ident(name) = &callee.kind else { return None };
    let d = ops.get(name.as_str())?;
    if d.params.len() != args.len() {
        return None;
    }
    let bindings = d.params.iter().map(|p| p.name.clone()).zip(args.iter().cloned()).collect();
    Some(subst_expr(&d.body, &bindings))
}

fn entry(e: &Expr) -> Option<(&str, &Expr)> {
    let ExprKind::FuncLit { bounds, body } = &e.kind else { return None };
    let [b] = bounds.as_slice() else { return None };
    let ExprKind::SetLit(keys) = &b.domain.kind else { return None };
    let [Expr { kind: ExprKind::Str(k), .. }] = keys.as_slice() else { return None };
    (matches!(b.pats.as_slice(), [BoundPat::Ident(_)]) && data(body)).then_some((k, body))
}

fn domain_key(e: &Expr) -> Option<&str> {
    let ExprKind::Prefix(PrefixOp::Domain, f) = &e.kind else { return None };
    Some(entry(f)?.0)
}

fn admits(e: &Expr) -> Option<bool> {
    let ExprKind::Infix(InfixOp::In, key, domain) = &e.kind else { return None };
    let ExprKind::Str(k) = &key.kind else { return None };
    Some(k == domain_key(domain)?)
}

fn instantiate(bound: &QuantBound, body: &Expr, item: &Expr) -> Option<Expr> {
    let [BoundPat::Ident(name)] = bound.pats.as_slice() else { return None };
    Some(subst_expr(body, &HashMap::from([(name.clone(), item.clone())])))
}

fn lookup(e: &Expr) -> Option<Expr> {
    let ExprKind::FuncApply { base, args } = &e.kind else { return None };
    let [Expr { kind: ExprKind::Str(k), .. }] = args.as_slice() else { return None };
    let (key, value) = entry(base)?;
    // A demanded read at a different key must still fail at runtime.
    Some(if k == key { value.clone() } else { e.clone() })
}

fn reduce(e: &Expr) -> Option<Expr> {
    use ExprKind::*;
    let kind = match &e.kind {
        Infix(op @ (InfixOp::In | InfixOp::NotIn), left, right) => {
            let (key, value) = entry(left)?;
            let SetLit(items) = &right.kind else { return None };
            let mut seen = HashSet::new();
            let mut found = None;
            for item in items {
                let (k, v) = entry(item)?;
                if !seen.insert(k) {
                    return None;
                }
                if k == key {
                    found = Some(v);
                }
            }
            let neg = matches!(op, InfixOp::NotIn);
            match found {
                Some(v) => Infix(
                    if neg { InfixOp::Neq } else { InfixOp::Eq },
                    Box::new(value.clone()),
                    Box::new(v.clone()),
                ),
                None => Bool(neg),
            }
        }
        Choose { domain: Some(domain), body, .. } if matches!(body.kind, Bool(true)) => {
            Str(domain_key(domain)?.to_owned())
        }
        If { cond, then_br, else_br } => {
            let branch = if admits(cond)? { then_br } else { else_br };
            return if data(branch) { Some((**branch).clone()) } else { lookup(branch) };
        }
        FuncApply { .. } => return lookup(e),
        SetMap { bounds, expr } => {
            let [map] = bounds.as_slice() else { return None };
            let SetFilter { bound, filter } = &map.domain.kind else { return None };
            let SetLit(items) = &bound.domain.kind else { return None };
            let mut selected = Vec::new();
            let mut seen = HashSet::new();
            for item in items {
                if !seen.insert(entry(item)?.0) {
                    return None;
                }
                if admits(&instantiate(bound, filter, item)?)? {
                    selected.push(lookup(&instantiate(map, expr, item)?)?);
                }
            }
            SetLit(selected)
        }
        _ => return None,
    };
    Some(Expr::new(kind, e.span))
}

fn rewrite(
    e: &Expr,
    ops: &Operators<'_>,
    values: &HashMap<String, Expr>,
    changed: &mut bool,
) -> Expr {
    use ExprKind::*;
    match &e.kind {
        Apply { .. } | Infix(InfixOp::In | InfixOp::NotIn, ..) => {
            let candidate = subst_expr(e, values);
            let result = if let Apply { args, .. } = &candidate.kind {
                if !args.iter().all(|arg|data(arg) || entry(arg).is_some() || matches!(&arg.kind,SetLit(items) if items.iter().all(|i|entry(i).is_some()))) {
                    return e.clone();
                }
                expand(&candidate, ops).and_then(|body| reduce(&body))
            } else {
                reduce(&candidate)
            };
            if let Some(result) = result {
                *changed = true;
                return result;
            }
            e.clone()
        }
        Quant { kind, bounds, body } if bounds.len() == 1 => {
            let mut bounds = bounds.clone();
            bounds[0].domain = rewrite(&bounds[0].domain, ops, values, changed);
            Expr::new(Quant { kind: *kind, bounds, body: body.clone() }, e.span)
        }
        ConjList(_) | DisjList(_) | Infix(..) | If { .. } | Prefix(PrefixOp::Not, _) => {
            map_expr_children_mut(e, &mut |c| rewrite(c, ops, values, changed))
        }
        _ => e.clone(),
    }
}
