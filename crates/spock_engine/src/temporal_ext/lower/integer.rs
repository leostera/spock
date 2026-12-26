//! Exact integer guard checks for safety closure on unrestricted typed continuations.
//! Unsupported syntax and large interval products fall back to the regular checker.

use super::range_bound;
use crate::properties::{self, Level};
use spock_ir::{BinOp, Expr, ExprKind, LocalId, Program, Temporal, Type, TypeDefKind};
use std::collections::{BTreeSet, HashMap};

pub(super) enum IntegerComparison {
    Constant(bool),
    Field(IntegerGuard),
}

/// One dimension of the predicate's truth mask. The path identifies the
/// same field across closures, even if their predicates visit fields in
/// different orders or compare against different literals.
#[derive(Debug)]
struct Projection {
    path: Vec<u32>,
    points: Vec<i128>,
    stride: usize,
}

impl Projection {
    fn offset(&self, value: i128) -> usize {
        // Every partition starts at the declared lower bound of the field.
        (self.points.partition_point(|&k| k <= value) - 1) * self.stride
    }
}

#[derive(Debug)]
pub(in crate::temporal_ext) struct IntegerGuard {
    axes: Vec<Projection>,
    accepted: u64,
}

impl IntegerGuard {
    /// All predicates on one letter must admit the same valuation. Refine
    /// the partition of each field at every cut used by any of the guards.
    pub(crate) fn compatible<'a>(tests: impl Iterator<Item = (&'a Self, bool)>) -> bool {
        #[derive(Default)]
        struct Domain<'a> {
            points: Vec<i128>,
            unary: Vec<(&'a IntegerGuard, bool)>,
            coupled: bool,
            stride: usize,
        }

        let mut fields: HashMap<&[u32], Domain<'_>> = HashMap::new();
        let mut joint = Vec::new();
        for (guard, sign) in tests {
            for axis in &guard.axes {
                let field = fields.entry(&axis.path).or_default();
                field.points.extend_from_slice(&axis.points);
                if guard.axes.len() == 1 {
                    field.unary.push((guard, sign));
                } else {
                    field.coupled = true;
                }
            }
            if guard.axes.len() > 1 {
                joint.push((guard, sign));
            }
        }

        // Independent fields never cost a Cartesian product. Apply their
        // restrictions first, even if the remaining product proves too big.
        for field in fields.values_mut() {
            field.points.sort_unstable();
            field.points.dedup();
            field.points.retain(|&x| {
                field.unary.iter().all(|(guard, sign)| {
                    let slot = guard.axes[0].offset(x);
                    (guard.accepted & (1 << slot) != 0) == *sign
                })
            });
            if field.points.is_empty() {
                return false;
            }
        }
        if joint.is_empty() {
            return true;
        }

        // Each guard has at most 64 bits. Bound the common refinement
        // separately and keep the label when we cannot exclude it cheaply.
        const MAX_ROWS: usize = 4096;
        let mut rows = 1;
        for field in fields.values_mut().filter(|f| f.coupled) {
            field.stride = rows;
            if field.points.len() > MAX_ROWS / rows {
                return true;
            }
            rows *= field.points.len();
        }
        (0..rows).any(|row| {
            joint.iter().all(|(guard, sign)| {
                let slot: usize = guard
                    .axes
                    .iter()
                    .map(|axis| {
                        let field = &fields[axis.path.as_slice()];
                        let value = field.points[(row / field.stride) % field.points.len()];
                        axis.offset(value)
                    })
                    .sum();
                (guard.accepted & (1 << slot) != 0) == *sign
            })
        })
    }
}

const LT: u64 = 1;
const EQ: u64 = 2;
const GT: u64 = 4;

fn same_path(x: &Expr, y: &Expr) -> bool {
    match (&x.kind, &y.kind) {
        (ExprKind::Int(a), ExprKind::Int(b)) => a == b,
        (ExprKind::Local(a), ExprKind::Local(b)) => a == b,
        (ExprKind::Field(a, i), ExprKind::Field(b, j))
        | (ExprKind::Component(a, i), ExprKind::Component(b, j)) => i == j && same_path(a, b),
        _ => false,
    }
}

fn literal(program: &Program, e: &Expr) -> Option<i128> {
    match &e.kind {
        ExprKind::Int(k) => Some(i128::from(*k)),
        ExprKind::Const(id) => Some(i128::from(range_bound(program, *id)?)),
        ExprKind::Unary(spock_ir::UnOp::Neg, inner) => {
            let ExprKind::Int(k) = inner.kind else {
                return None;
            };
            Some(i128::from(k.checked_neg()?))
        }
        _ => None,
    }
}

// Reading a range widens it to Int. Recover its actual bounds from the
// declaration, including fields of nested structures and tuple components.
fn bounds(program: &Program, e: &Expr) -> Option<(i128, i128)> {
    if let Some(k) = literal(program, e) {
        return Some((k, k));
    }
    if !same_path(e, e) {
        return None;
    }
    let ty = match &e.kind {
        ExprKind::Field(base, i) => {
            let Type::Def(id) = program.ty(base.ty) else {
                return None;
            };
            let TypeDefKind::Struct(fields) = &program.def(*id).kind else {
                return None;
            };
            fields.get(*i as usize)?.ty
        }
        ExprKind::Component(base, i) => {
            let Type::Tuple(items) = program.ty(base.ty) else {
                return None;
            };
            *items.get(*i as usize)?
        }
        _ => e.ty,
    };
    match program.ty(ty) {
        Type::Nat => Some((0, i128::MAX)),
        Type::Int => Some((i128::MIN, i128::MAX)),
        Type::Range { lo, hi } => {
            let lo = i128::from(range_bound(program, *lo)?);
            let hi = i128::from(range_bound(program, *hi)?);
            (lo <= hi).then_some((lo, hi))
        }
        _ => None,
    }
}

fn orders(program: &Program, x: &Expr, y: &Expr) -> Option<u64> {
    if same_path(x, y) {
        return Some(EQ);
    }
    let (a, b) = bounds(program, x)?;
    let (c, d) = bounds(program, y)?;
    let mut possible = 0;
    if a < d {
        possible |= LT;
    }
    if a <= d && c <= b {
        possible |= EQ;
    }
    if b > c {
        possible |= GT;
    }
    Some(possible)
}

// Each bit represents one possible ordering or one interval of integers.
fn mask<'a>(
    program: &Program,
    e: &'a Expr,
    compare: &mut impl FnMut(BinOp, &'a Expr, &'a Expr) -> Option<u64>,
) -> Option<u64> {
    if let ExprKind::Bool(v) = e.kind {
        return Some(if v { u64::MAX } else { 0 });
    }
    if let ExprKind::Unary(spock_ir::UnOp::Not, sub) = &e.kind {
        return Some(!mask(program, sub, compare)?);
    }
    let ExprKind::Binary(op, x, y) = &e.kind else {
        return None;
    };
    match op {
        BinOp::And => return Some(mask(program, x, compare)? & mask(program, y, compare)?),
        BinOp::Or => return Some(mask(program, x, compare)? | mask(program, y, compare)?),
        _ => {}
    }
    if !matches!(program.ty(x.ty), Type::Int | Type::Nat | Type::Range { .. }) {
        return None;
    }
    compare(*op, x, y)
}

fn compare(op: BinOp, (lt, eq, gt): (u64, u64, u64)) -> Option<u64> {
    Some(match op {
        BinOp::Lt => lt,
        BinOp::Le => lt | eq,
        BinOp::Gt => gt,
        BinOp::Ge => gt | eq,
        BinOp::Eq => eq,
        BinOp::Ne => lt | gt,
        _ => return None,
    })
}

// A single state or step predicate can be a Boolean combination of
// closures. Keep its stutter bracket intact while combining truth masks.
fn formula<'a>(
    program: &'a Program,
    atom: &Temporal,
    visit: &mut impl FnMut(BinOp, &'a Expr, &'a Expr) -> Option<u64>,
) -> Option<u64> {
    match atom {
        Temporal::State(f, args) | Temporal::Step(f, args) if args.is_empty() => {
            mask(program, &program.fns[f.index()].body, visit)
        }
        Temporal::Not(p) => Some(!formula(program, p, visit)?),
        Temporal::And(ps) => {
            ps.iter().try_fold(u64::MAX, |m, p| Some(m & formula(program, p, visit)?))
        }
        Temporal::Or(ps) => ps.iter().try_fold(0, |m, p| Some(m | formula(program, p, visit)?)),
        Temporal::Implies(p, q) => Some(!formula(program, p, visit)? | formula(program, q, visit)?),
        _ => None,
    }
}

/// Analyze total projections and integer literals without enumerating State.
pub(super) fn integer_comparison(program: &Program, atom: &Temporal) -> Option<IntegerComparison> {
    let mut pair = None;
    if let Some(accepted) = formula(program, atom, &mut |op, x, y| {
        let (a, b) = *pair.get_or_insert((x, y));
        if same_path(x, a) && same_path(y, b) {
            compare(op, (LT, EQ, GT))
        } else if same_path(x, b) && same_path(y, a) {
            compare(op, (GT, EQ, LT))
        } else {
            None
        }
    }) {
        let Some((x, y)) = pair else {
            return Some(IntegerComparison::Constant(accepted != 0));
        };
        let possible = orders(program, x, y).unwrap_or(LT | EQ | GT);
        let matching = accepted & possible;
        if matching == 0 || matching == possible {
            return Some(IntegerComparison::Constant(matching != 0));
        }
    }

    // Different paths may appear in one formula. Their comparisons
    // can still have definite truth values on the declared domains.
    if let Some(value) = formula(program, atom, &mut |op, x, y| {
        let possible = orders(program, x, y)?;
        let matching = possible & compare(op, (LT, EQ, GT))?;
        if matching == 0 {
            Some(0)
        } else if matching == possible {
            Some(u64::MAX)
        } else {
            None
        }
    }) {
        return Some(IntegerComparison::Constant(value != 0));
    }

    // Comparisons against k change truth only at k or k+1. Represent
    // each resulting interval by its least element. Widen before adding.
    // A Cartesian product of up to 64 representatives fits one mask.
    fn split<'a>(program: &Program, x: &'a Expr, y: &'a Expr) -> Option<(&'a Expr, i128, bool)> {
        match (literal(program, x), literal(program, y)) {
            (None, Some(k)) => Some((x, k, false)),
            (Some(k), None) => Some((y, k, true)),
            _ => None,
        }
    }

    struct Axis<'a> {
        expr: &'a Expr,
        points: BTreeSet<i128>,
    }
    let mut axes: Vec<Axis<'_>> = Vec::new();
    let mut size = 1;
    formula(program, atom, &mut |_, x, y| {
        let (p, k, _) = split(program, x, y)?;
        let (lo, hi) = bounds(program, p)?;
        let idx = axes.iter().position(|a| same_path(a.expr, p)).unwrap_or_else(|| {
            axes.push(Axis { expr: p, points: BTreeSet::from([lo]) });
            axes.len() - 1
        });
        let axis = &mut axes[idx];
        size /= axis.points.len();
        for cut in [k, k + 1] {
            if lo < cut && cut <= hi {
                axis.points.insert(cut);
            }
        }
        size *= axis.points.len();
        (size <= 64 && axes.len() <= 64).then_some(0)
    })?;

    // Each bit is a joint valuation, so two comparisons of the same field
    // always see the same value. Different fields have independent indices.
    let mut stride = 1;
    let axes: Vec<_> = axes
        .into_iter()
        .map(|a| {
            let step = stride;
            stride *= a.points.len();
            (a.expr, step, a.points.into_iter().collect::<Vec<_>>())
        })
        .collect();
    let accepted = formula(program, atom, &mut |op, x, y| {
        let (p, k, reversed) = split(program, x, y)?;
        let (_, step, points) = axes.iter().find(|(expr, ..)| same_path(expr, p))?;
        let mut lt = 0;
        let mut eq = 0;
        for j in 0..size {
            let value = points[(j / *step) % points.len()];
            if value < k {
                lt |= 1u64 << j;
            }
            if value == k {
                eq |= 1u64 << j;
            }
        }
        let gt = !(lt | eq);
        compare(op, if reversed { (gt, eq, lt) } else { (lt, eq, gt) })
    })?;
    let possible = u64::MAX >> (64 - size);
    let matching = accepted & possible;
    if matching == 0 || matching == possible {
        return Some(IntegerComparison::Constant(matching != 0));
    }

    // Step predicates may refer to the next valuation as well.
    if properties::level_opt(atom) != Some(Level::State) {
        return None;
    }
    let mut projections = Vec::with_capacity(axes.len());
    for (mut e, stride, points) in axes {
        let mut path = Vec::new();
        while let ExprKind::Field(base, i) | ExprKind::Component(base, i) = &e.kind {
            path.push(*i);
            e = base;
        }
        if !matches!(e.kind, ExprKind::Local(LocalId(0))) || path.is_empty() {
            return None;
        }
        projections.push(Projection { path, points, stride });
    }
    Some(IntegerComparison::Field(IntegerGuard { axes: projections, accepted }))
}
