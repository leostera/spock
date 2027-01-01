//! Expose successor reads before action splitting. In Read(k) /\ Post(k) # bad,
//! Post(k) == status'[k] must be checked inside each branch that binds status'.

use super::map_expr_children_mut;
use crate::ast::*;
use std::collections::HashMap;

// Only the root is primed. Restrict indices to literals and value parameters:
// there are no local binders to capture actuals, and the root is the only
// free name introduced at a call site.
fn projection_root(def: &OpDef) -> Option<&str> {
    if def.is_recursive || def.params.is_empty() || def.params.iter().any(|p| p.arity != 0) {
        return None;
    }
    if !matches!(def.body.kind, ExprKind::FieldAccess(..) | ExprKind::FuncApply { .. }) {
        return None;
    }
    let formal = |name: &str| def.params.iter().any(|p| p.name == name);
    let mut base = &def.body;
    loop {
        match &base.kind {
            ExprKind::FieldAccess(inner, _) => base = inner,
            ExprKind::FuncApply { base: inner, args }
                if args.iter().all(|a| match &a.kind {
                    ExprKind::Ident(n) => formal(n),
                    ExprKind::Int(_) | ExprKind::Str(_) | ExprKind::Bool(_) => true,
                    _ => false,
                }) =>
            {
                base = inner
            }
            ExprKind::Postfix(PostfixOp::Prime, value) => {
                let ExprKind::Ident(name) = &value.kind else { return None };
                return (!formal(name)).then_some(name);
            }
            _ => return None,
        }
    }
}

pub(super) fn inline(module: &mut TlaModule, overrides: &HashMap<String, String>) {
    let projections: HashMap<_, _> = module
        .defs
        .iter()
        .filter_map(|def| {
            let root = projection_root(def)?;
            if !module.variables.iter().any(|v| v == root)
                || overrides.contains_key(&def.name)
                || overrides.values().any(|v| v == &def.name)
            {
                return None;
            }
            Some((def.name.clone(), (root.to_owned(), def.clone())))
        })
        .collect();
    if projections.is_empty() {
        return;
    }
    for def in &mut module.defs {
        let mut bound = def.params.iter().map(|p| p.name.clone()).collect();
        def.body = expand(&def.body, &projections, &mut bound);
    }
}

fn expand(
    expr: &Expr,
    projections: &HashMap<String, (String, OpDef)>,
    bound: &mut Vec<String>,
) -> Expr {
    use ExprKind::*;
    let outer = bound.len();
    // Conservatively leave the call intact on a name collision, including
    // in domains and local definitions where a binder may not yet be live.
    match &expr.kind {
        Quant { bounds, .. } | FuncLit { bounds, .. } | SetMap { bounds, .. } => {
            bound.extend(
                bounds.iter().flat_map(|b| &b.pats).flat_map(BoundPat::names).map(str::to_owned),
            );
        }
        SetFilter { bound: b, .. } => {
            bound.extend(b.pats.iter().flat_map(BoundPat::names).map(str::to_owned))
        }
        Choose { pat, .. } => bound.extend(pat.names().into_iter().map(str::to_owned)),
        UnboundedQuant { vars, .. } | TemporalQuant { vars, .. } | Lambda { params: vars, .. } => {
            bound.extend_from_slice(vars)
        }
        Let { defs, .. } => {
            for d in defs {
                bound.push(d.name.clone());
                bound.extend(d.params.iter().map(|p| p.name.clone()));
            }
        }
        _ => {}
    }
    let result = map_expr_children_mut(expr, &mut |child| expand(child, projections, bound));
    bound.truncate(outer);
    if let Apply { callee, args } = &result.kind
        && let Ident(name) = &callee.kind
        && let Some((root, def)) = projections.get(name)
        && !bound.contains(name) && !bound.contains(root)
        && def.params.len() == args.len()
        // Never duplicate a compound actual or discard an action argument.
        && args.iter().all(|a| matches!(a.kind, Ident(_) | Int(_) | Str(_) | Bool(_)))
    {
        let actuals =
            def.params.iter().zip(args).map(|(p, arg)| (p.name.clone(), arg.clone())).collect();
        return crate::action::subst_expr(&def.body, &actuals);
    }
    result
}
