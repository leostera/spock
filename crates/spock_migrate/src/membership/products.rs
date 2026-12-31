//! Empty Cartesian products and record sets have no element layout to
//! compare. Reduce equality to the emptiness of the remaining factor.
use super::{infix, literal_range_len};
use crate::ast::*;

enum Emptiness<'a> {
    Empty,
    Inhabited,
    Inspect(&'a Expr),
}

fn factors<'a>(items: impl IntoIterator<Item = &'a Expr>) -> Option<Emptiness<'a>> {
    use Emptiness::*;
    let mut result = Inhabited;
    for item in items {
        result = match (result, emptiness(item)?) {
            (Inhabited, other) | (other, Inhabited) => other,
            (Empty, Empty) => Empty,
            // Do not erase even a single unknown factor or change the
            // order in which two computations can fail.
            _ => return None,
        };
    }
    Some(result)
}

fn emptiness(set: &Expr) -> Option<Emptiness<'_>> {
    use Emptiness::*;
    let empty = |v| if v { Empty } else { Inhabited };
    match &set.kind {
        ExprKind::SetLit(xs)
            if xs
                .iter()
                .all(|x| matches!(x.kind, ExprKind::Int(n) if i32::try_from(n).is_ok())) =>
        {
            Some(empty(xs.is_empty()))
        }
        ExprKind::Infix(InfixOp::Range, ..) => Some(empty(literal_range_len(set)? == 0)),
        ExprKind::Infix(InfixOp::CartProd | InfixOp::GroupedCartProd, a, b) => {
            factors([a.as_ref(), b.as_ref()])
        }
        ExprKind::RecordSet(fields) => factors(fields.iter().map(|(_, v)| v)),
        ExprKind::FuncSet { domain, codomain } => {
            match (emptiness(domain)?, emptiness(codomain)?) {
                (Inhabited, Empty) => Some(Empty),
                (Inspect(_), _) | (_, Inspect(_)) => None,
                _ => Some(Inhabited),
            }
        }
        ExprKind::Prefix(PrefixOp::Powerset, s) if matches!(emptiness(s)?, Empty) => {
            Some(Inhabited)
        }
        ExprKind::Prefix(PrefixOp::Union, s) if matches!(emptiness(s)?, Empty) => Some(Empty),
        ExprKind::SetMap { bounds, .. }
            if let [bound] = bounds.as_slice()
                && matches!(emptiness(&bound.domain)?, Empty) =>
        {
            Some(Empty)
        }
        ExprKind::SetFilter { .. }
        | ExprKind::Infix(InfixOp::Cup | InfixOp::Cap | InfixOp::SetMinus, ..) => {
            Some(Inspect(set))
        }
        _ => None,
    }
}

pub(super) fn compare_empty(op: &InfixOp, a: &Expr, b: &Expr) -> Option<Expr> {
    use Emptiness::*;
    let product = |e: &Expr| {
        matches!(
            e.kind,
            ExprKind::RecordSet(_)
                | ExprKind::Infix(InfixOp::CartProd | InfixOp::GroupedCartProd, ..)
        )
    };
    if !product(a) || !product(b) {
        return None;
    }
    let equal = matches!(op, InfixOp::Eq);
    let result = match (emptiness(a)?, emptiness(b)?) {
        (Empty, Empty) => equal,
        (Empty, Inhabited) | (Inhabited, Empty) => !equal,
        (Empty, Inspect(s)) | (Inspect(s), Empty) => {
            return Some(infix(op.clone(), s, &Expr::new(ExprKind::SetLit(vec![]), s.span)));
        }
        _ => return None,
    };
    Some(Expr::new(ExprKind::Bool(result), a.span))
}
