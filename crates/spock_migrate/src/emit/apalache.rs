//! The executable definitions from Apalache.tla use ordinary TLA+ functions.
//! Reuse sequence inference and CHOOSE, including their failure paths.

use crate::action::{free_idents, subst_expr};
use crate::ast::*;
use crate::parse::map_expr_children_mut;
use std::collections::{HashMap, HashSet};

pub(super) fn specialize(module: &TlaModule, cfg: &crate::cfg::TlcConfig) -> Option<TlaModule> {
    let reserved =
        |name: &str| matches!(name, "MkSeq" | "FunAsSeq" | "Guess" | "SubSeq" | "ApaFoldSeqLeft");
    if !module.extends.iter().any(|s| s == "Apalache")
        || !cfg.constants.is_empty()
        || module
            .defs
            .iter()
            .any(|d| reserved(&d.name) || d.params.iter().any(|p| reserved(&p.name)))
        || module.variables.iter().any(|n| reserved(n))
        || module.constants.iter().any(|c| reserved(&c.name))
        || module.unsupported_recursive_ops.iter().any(|n| reserved(n))
    {
        return None;
    }
    let mut result = module.clone();
    // The standalone source path leaves LET operators in place, while a
    // file import presents their higher-order uses as lambdas.
    crate::parse::inline_let_op_defs(&mut result);
    let mut changed = false;
    for d in &mut result.defs {
        d.body = rewrite(&d.body, d.params.is_empty().then_some(module), &mut changed);
    }
    for a in &mut result.assumes {
        a.expr = rewrite(&a.expr, Some(module), &mut changed);
    }
    changed.then_some(result)
}

fn rewrite(e: &Expr, globals: Option<&TlaModule>, changed: &mut bool) -> Expr {
    // A bound name may shadow a global sequence literal.
    let visible = match e.kind {
        ExprKind::Apply { .. }
        | ExprKind::Infix(..)
        | ExprKind::ConjList(_)
        | ExprKind::DisjList(_)
        | ExprKind::If { .. } => globals,
        _ => None,
    };
    let e = map_expr_children_mut(e, &mut |child| rewrite(child, visible, changed));
    if let ExprKind::Apply { callee, args } = &e.kind
        && let ExprKind::Ident(name) = &callee.kind
        && let Some(kind) = lower(name, args, e.span, globals)
    {
        *changed = true;
        return Expr::new(kind, e.span);
    }
    e
}

fn lower(name: &str, args: &[Expr], span: Span, globals: Option<&TlaModule>) -> Option<ExprKind> {
    use ExprKind::*;
    let expr = |kind| Expr::new(kind, span);
    match (name, args) {
        ("ApaFoldSeqLeft", [op, base, seq]) => literal_fold(globals?, op, base, seq),
        ("Guess", [domain]) => Some(Choose {
            pat: BoundPat::Ident("_guess".into()),
            domain: Some(Box::new(domain.clone())),
            body: Box::new(expr(Bool(true))),
        }),
        ("MkSeq", [n, op]) => {
            let index = fresh_index(op);
            let i = expr(Ident(index.clone()));
            let body = match &op.kind {
                Ident(_) => expr(Apply { callee: Box::new(op.clone()), args: vec![i] }),
                Lambda { params, body } if params.len() == 1 => {
                    subst_expr(body, &HashMap::from([(params[0].clone(), i)]))
                }
                _ => return None,
            };
            Some(if matches!(n.kind, Int(0)) { TupleLit(vec![]) } else { table(n, index, body) })
        }
        ("FunAsSeq", [f, len, capacity]) => {
            // The constructor reads the whole capacity before SubSeq slices it.
            // With no positions it never calls the supplied function.
            if matches!(len.kind, Int(0)) && matches!(capacity.kind, Int(0)) {
                return Some(TupleLit(vec![]));
            }
            if !matches!(len.kind, Int(1..)) {
                return None;
            }
            let index = fresh_index(f);
            let body = expr(FuncApply {
                base: Box::new(f.clone()),
                args: vec![expr(Ident(index.clone()))],
            });
            Some(Apply {
                callee: Box::new(expr(Ident("SubSeq".into()))),
                args: vec![expr(table(capacity, index, body)), expr(Int(1)), len.clone()],
            })
        }
        _ => None,
    }
}

fn table(n: &Expr, index: String, body: Expr) -> ExprKind {
    let one = Expr::new(ExprKind::Int(1), n.span);
    let domain =
        Expr::new(ExprKind::Infix(InfixOp::Range, Box::new(one), Box::new(n.clone())), n.span);
    ExprKind::FuncLit {
        bounds: vec![QuantBound { pats: vec![BoundPat::Ident(index)], domain }],
        body: Box::new(body),
    }
}

fn fresh_index(expr: &Expr) -> String {
    let mut names = HashSet::new();
    free_idents(expr, &mut names);
    let mut index = "_apa_index".to_string();
    while names.contains(&index) {
        index.push('_');
    }
    index
}

fn combiner<'a>(module: &'a TlaModule, op: &'a Expr) -> Option<(&'a str, &'a str, &'a Expr)> {
    match &op.kind {
        ExprKind::Lambda { params, body } if params.len() == 2 => {
            Some((&params[0], &params[1], body))
        }
        ExprKind::Ident(name) => {
            let d = module
                .defs
                .iter()
                .find(|d| d.name == *name && d.params.len() == 2 && !d.is_recursive)?;
            Some((&d.params[0].name, &d.params[1].name, &d.body))
        }
        _ => None,
    }
}

// The recursive library definition passes the accumulator by name. A
// strict loop is valid only when every step demands that accumulator.
pub(super) fn strict_combiner(module: &TlaModule, op: &Expr) -> bool {
    fn demanded(e: &Expr, acc: &str) -> bool {
        match &e.kind {
            ExprKind::Ident(n) => n == acc,
            ExprKind::Infix(
                InfixOp::Add | InfixOp::Sub | InfixOp::Mul | InfixOp::Cup | InfixOp::Concat,
                left,
                right,
            ) => demanded(left, acc) || demanded(right, acc),
            _ => false,
        }
    }
    combiner(module, op).is_some_and(|(acc, _, body)| demanded(body, acc))
}

// Substitution retains lazy calls (for example, the last element can
// replace the whole prefix). Limit it to small, total literal inputs and
// a single use of the previous result to avoid exponential growth.
fn literal_fold(module: &TlaModule, op: &Expr, base: &Expr, seq: &Expr) -> Option<ExprKind> {
    fn occurrences(e: &Expr, n: &str) -> usize {
        let mut count = usize::from(matches!(&e.kind, ExprKind::Ident(name) if name == n));
        super::visit_expr_children(e, &mut |c| count += occurrences(c, n));
        count
    }
    let literal = |e: &Expr| -> Option<Expr> {
        match &e.kind {
            ExprKind::Ident(n) => module
                .defs
                .iter()
                .find(|d| d.name == *n && d.params.is_empty() && !d.is_recursive)
                .map(|d| d.body.clone()),
            _ => Some(e.clone()),
        }
    };
    let ExprKind::TupleLit(items) = literal(seq)?.kind else { return None };
    let (acc, elem, body) = combiner(module, op)?;
    let mut free = HashSet::new();
    free_idents(body, &mut free);
    if items.len() > 16 || occurrences(body, acc) > 1 || free.iter().any(|n| n != acc && n != elem)
    {
        return None;
    }
    let mut out = base.clone();
    for item in &items {
        let v = literal(item)?;
        let leaf =
            |e: &Expr| matches!(e.kind, ExprKind::Int(_) | ExprKind::Str(_) | ExprKind::Bool(_));
        if !leaf(&v) && !matches!(&v.kind, ExprKind::TupleLit(items) if items.iter().all(leaf)) {
            return None;
        }
        out = subst_expr(body, &HashMap::from([(acc.into(), out), (elem.into(), v)]));
    }
    Some(out.kind)
}
