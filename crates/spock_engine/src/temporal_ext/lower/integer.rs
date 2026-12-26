//! Exact integer guard checks for safety closure on unrestricted typed continuations.
//! Total comparisons over integer and Boolean fields are decided without enumerating State.

use super::range_bound;
use crate::properties::{self, Level};
use spock_ir::{BinOp, Expr, ExprKind, LocalId, Program, Temporal, Type, TypeDefKind};
use std::collections::{BTreeSet, HashMap};

pub(super) enum IntegerComparison {
    Constant(bool),
    Field(IntegerGuard),
    Step(IntegerGuard),
}

#[derive(Debug, Eq, PartialEq, Hash)]
struct Projection {
    post: bool,
    path: Vec<u32>,
}

#[derive(Debug)]
struct Axis {
    projection: Projection,
    lo: i128,
    hi: i128,
    cuts: Vec<i128>,
}

#[derive(Debug)]
pub(in crate::temporal_ext) struct IntegerGuard {
    axes: Vec<Axis>,
    condition: Condition,
}

impl IntegerGuard {
    /// A relation can change truth within a literal interval. Callers
    /// enumerating independent projection profiles must exclude these.
    pub(in crate::temporal_ext) fn has_relations(&self) -> bool {
        self.condition.has_relations()
    }

    /// For guards without relations the lower bound followed by the
    /// interior cuts represents every profile. Booleans have domain 0..=1.
    pub(in crate::temporal_ext) fn axes(
        &self,
    ) -> impl Iterator<Item = (bool, &[u32], i128, i128, &[i128])> {
        self.axes.iter().map(|a| {
            (a.projection.post, a.projection.path.as_slice(), a.lo, a.hi, a.cuts.as_slice())
        })
    }

    pub(in crate::temporal_ext) fn holds(&self, value: impl Fn(bool, &[u32]) -> i128) -> bool {
        self.condition.holds(&|id| {
            let p = &self.axes[id].projection;
            value(p.post, &p.path)
        })
    }

    /// All predicates on a letter share the same assignment. Use one
    /// interval per distinct projection, without forming a product.
    pub(crate) fn compatible<'a>(tests: impl Iterator<Item = (&'a Self, bool)>) -> bool {
        let mut fields = HashMap::new();
        let mut domains = Vec::new();
        let mut code = vec![Instruction::Accept, Instruction::Reject];
        let mut start = ACCEPT;
        // Emit the continuation first. Apply unconditional restrictions
        // before choices even when the predicates came from separate atoms.
        let mut tests: Vec<_> = tests.collect();
        tests.sort_by_key(|(g, sign)| !g.condition.branches(*sign));
        for (guard, sign) in tests {
            let axes: Vec<_> = guard
                .axes
                .iter()
                .map(|a| {
                    *fields.entry(&a.projection).or_insert_with(|| {
                        let id = domains.len();
                        domains.push(Domain { lo: a.lo, hi: a.hi, excluded: BTreeSet::new() });
                        id
                    })
                })
                .collect();
            start = guard.condition.emit(sign, &axes, start, &mut code);
        }
        solve(&code, start, &mut domains)
    }
}

/// Signed Boolean formulas are compiled into conjunctions along each path.
/// Emit alternatives for disjunctions, never their Cartesian product.
/// A negative polarity exchanges conjunction and disjunction by De Morgan.
#[derive(Debug)]
enum Condition {
    Constant(bool),
    Test { axis: usize, k: i128, orders: u64 },
    Relation { left: usize, right: usize, orders: u64 },
    Not(Box<Self>),
    Junction { all: bool, parts: Vec<Self> },
}

fn matches_order(x: i128, y: i128, orders: u64) -> bool {
    let order = if x < y {
        LT
    } else if x == y {
        EQ
    } else {
        GT
    };
    orders & order != 0
}

fn signed_orders(orders: u64, sign: bool) -> u64 {
    if sign { orders } else { !orders & (LT | EQ | GT) }
}

impl Condition {
    fn has_relations(&self) -> bool {
        match self {
            Self::Constant(_) | Self::Test { .. } => false,
            Self::Relation { .. } => true,
            Self::Not(p) => p.has_relations(),
            Self::Junction { parts, .. } => parts.iter().any(Self::has_relations),
        }
    }

    fn branches(&self, sign: bool) -> bool {
        match self {
            Self::Constant(_) | Self::Test { .. } => false,
            Self::Relation { orders, .. } => signed_orders(*orders, sign) == (LT | GT),
            Self::Not(p) => p.branches(!sign),
            Self::Junction { all, parts } => *all != sign || parts.iter().any(|p| p.branches(sign)),
        }
    }

    fn holds(&self, value: &impl Fn(usize) -> i128) -> bool {
        match self {
            Self::Constant(v) => *v,
            Self::Not(p) => !p.holds(value),
            Self::Junction { all: true, parts } => parts.iter().all(|p| p.holds(value)),
            Self::Junction { all: false, parts } => parts.iter().any(|p| p.holds(value)),
            Self::Test { axis, k, orders } => matches_order(value(*axis), *k, *orders),
            Self::Relation { left, right, orders } => {
                matches_order(value(*left), value(*right), *orders)
            }
        }
    }

    fn emit(
        &self,
        sign: bool,
        axes: &[usize],
        mut next: usize,
        code: &mut Vec<Instruction>,
    ) -> usize {
        match self {
            Self::Constant(v) => {
                if *v == sign {
                    next
                } else {
                    REJECT
                }
            }
            Self::Not(p) => p.emit(!sign, axes, next, code),
            Self::Test { axis, k, orders } => {
                code.push(Instruction::Test {
                    axis: axes[*axis],
                    k: *k,
                    orders: signed_orders(*orders, sign),
                    next,
                });
                code.len() - 1
            }
            Self::Relation { left, right, orders } => {
                emit_relation(code, axes[*left], axes[*right], signed_orders(*orders, sign), next)
            }
            Self::Junction { all, parts } if *all == sign => {
                // These predicates are total. Apply deterministic restrictions
                // before branching so a late contradiction prunes early.
                for branch in [true, false] {
                    for p in parts.iter().rev() {
                        if p.branches(sign) == branch {
                            next = p.emit(sign, axes, next, code);
                        }
                    }
                }
                next
            }
            Self::Junction { parts, .. } => {
                let mut target = REJECT;
                for p in parts.iter().rev() {
                    let left = p.emit(sign, axes, next, code);
                    if target == REJECT || left == target {
                        target = left;
                    } else if left != REJECT {
                        code.push(Instruction::Either(left, target));
                        target = code.len() - 1;
                    }
                }
                target
            }
        }
    }
}

// The first two slots in every search program are terminal instructions.
const ACCEPT: usize = 0;
const REJECT: usize = 1;

enum Instruction {
    Accept,
    Reject,
    Test { axis: usize, k: i128, orders: u64, next: usize },
    Order { bound: Bound, next: usize },
    Either(usize, usize),
}

/// lower + (strict ? 1 : 0) <= upper
#[derive(Clone, Copy)]
struct Bound {
    lower: usize,
    upper: usize,
    strict: bool,
}

fn emit_relation(
    code: &mut Vec<Instruction>,
    left: usize,
    right: usize,
    orders: u64,
    next: usize,
) -> usize {
    let mut edge = |lower, upper, strict, next| {
        code.push(Instruction::Order { bound: Bound { lower, upper, strict }, next });
        code.len() - 1
    };
    match orders {
        LT => edge(left, right, true, next),
        GT => edge(right, left, true, next),
        EQ => {
            let back = edge(right, left, false, next);
            edge(left, right, false, back)
        }
        x if x == (LT | EQ) => edge(left, right, false, next),
        x if x == (GT | EQ) => edge(right, left, false, next),
        x if x == (LT | GT) => {
            let less = edge(left, right, true, next);
            let greater = edge(right, left, true, next);
            code.push(Instruction::Either(less, greater));
            code.len() - 1
        }
        _ => unreachable!("signed field comparison"),
    }
}

struct Domain {
    lo: i128,
    hi: i128,
    excluded: BTreeSet<i128>,
}

/// The conjunction of unary integer comparisons is an interval minus
/// finitely many excluded points. Bounds never step past an i64 literal
/// by more than one, so endpoints fit comfortably in i128.
impl Domain {
    fn restrict(&mut self, k: i128, orders: u64) -> bool {
        let mut inserted = false;
        match orders & (LT | EQ | GT) {
            LT => self.hi = self.hi.min(k - 1),
            EQ => {
                self.lo = self.lo.max(k);
                self.hi = self.hi.min(k);
            }
            GT => self.lo = self.lo.max(k + 1),
            x if x == (LT | EQ) => self.hi = self.hi.min(k),
            x if x == (GT | EQ) => self.lo = self.lo.max(k),
            x if x == (LT | GT) => inserted = self.excluded.insert(k),
            _ => unreachable!("signed comparison"),
        }
        // Walk excluded endpoints only, never the width of the interval.
        while self.lo <= self.hi && self.excluded.contains(&self.lo) {
            self.lo += 1;
        }
        inserted
    }
}

/// Increase each field to the least value allowed by every predecessor.
/// Each update is necessary in any solution. Without a skipped exclusion,
/// N successive improving rounds imply a cycle containing a strict edge.
/// A non-strict cycle can still advance across holes in the domains. Reset
/// the round count at such a jump. Each hole is crossed at most once.
fn consistent(domains: &[Domain], bounds: &[Bound]) -> bool {
    if bounds.is_empty() {
        return true;
    }
    let mut values: Vec<_> = domains.iter().map(|d| d.lo).collect();
    let mut rounds = 0;
    loop {
        let mut changed = false;
        let mut jumped = false;
        for &Bound { lower, upper, strict } in bounds {
            let Some(mut required) = values[lower].checked_add(i128::from(strict)) else {
                return false;
            };
            if required <= values[upper] {
                continue;
            }
            let domain = &domains[upper];
            // Exclusions are i64 literals widened to i128 before arithmetic.
            while domain.excluded.contains(&required) {
                jumped = true;
                required += 1;
            }
            if required > domain.hi {
                return false;
            }
            values[upper] = required;
            changed = true;
        }
        if !changed {
            return true;
        }
        rounds = if jumped { 0 } else { rounds + 1 };
        if rounds >= domains.len() {
            return false;
        }
    }
}

/// Each branch stores only its continuation and the length of the undo
/// trail. A single path and its choices take space linear in the syntax.
fn solve(code: &[Instruction], mut pc: usize, domains: &mut [Domain]) -> bool {
    let mut choices = Vec::new();
    let mut trail = Vec::new();
    let mut bounds = Vec::new();
    loop {
        match code[pc] {
            Instruction::Accept if consistent(domains, &bounds) => return true,
            Instruction::Accept | Instruction::Reject => {}
            Instruction::Order { bound, next } => {
                bounds.push(bound);
                pc = next;
                continue;
            }
            // A strict cycle already rules out every continuation. Prune
            // it before trying any unrelated disjunctions.
            Instruction::Either(..) if !consistent(domains, &bounds) => {}
            Instruction::Either(first, second) => {
                choices.push((second, trail.len(), bounds.len()));
                pc = first;
                continue;
            }
            Instruction::Test { axis, k, orders, next } => {
                let d = &mut domains[axis];
                let (lo, hi) = (d.lo, d.hi);
                let inserted = d.restrict(k, orders);
                trail.push((axis, lo, hi, inserted.then_some(k)));
                if d.lo <= d.hi {
                    pc = next;
                    continue;
                }
            }
        }
        let Some((alternative, mark, bound_count)) = choices.pop() else { return false };
        bounds.truncate(bound_count);
        while trail.len() > mark {
            let (axis, lo, hi, excluded) = trail.pop().expect("trail after choice");
            let d = &mut domains[axis];
            d.lo = lo;
            d.hi = hi;
            if let Some(k) = excluded {
                d.excluded.remove(&k);
            }
        }
        pc = alternative;
    }
}

trait Boolean: Sized {
    fn constant(b: bool) -> Self;
    fn not(self) -> Self;
    fn join(self, other: Self, all: bool) -> Self;
}

impl Boolean for u64 {
    fn constant(b: bool) -> Self {
        if b { u64::MAX } else { 0 }
    }
    fn not(self) -> Self {
        !self
    }
    fn join(self, other: Self, all: bool) -> Self {
        if all { self & other } else { self | other }
    }
}

impl Boolean for Condition {
    fn constant(b: bool) -> Self {
        Self::Constant(b)
    }
    fn not(self) -> Self {
        match self {
            Self::Constant(v) => Self::Constant(!v),
            Self::Test { axis, k, orders } => {
                Self::Test { axis, k, orders: !orders & (LT | EQ | GT) }
            }
            Self::Not(p) => *p,
            other => Self::Not(Box::new(other)),
        }
    }
    fn join(self, other: Self, all: bool) -> Self {
        match (self, other) {
            (Self::Constant(v), p) | (p, Self::Constant(v)) => {
                if v == all {
                    p
                } else {
                    Self::Constant(v)
                }
            }
            (Self::Test { axis, k, orders }, Self::Test { axis: b, k: j, orders: rhs })
                if axis == b && k == j =>
            {
                let orders = if all { orders & rhs } else { orders | rhs };
                if orders == 0 || orders == (LT | EQ | GT) {
                    Self::Constant(orders != 0)
                } else {
                    Self::Test { axis, k, orders }
                }
            }
            (Self::Junction { all: a, mut parts }, p) if a == all => {
                parts.push(p);
                Self::Junction { all, parts }
            }
            (p, q) => Self::Junction { all, parts: vec![p, q] },
        }
    }
}

enum Leaf<'a> {
    Bool(&'a Expr),
    Comparison(BinOp, &'a Expr, &'a Expr),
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
        ExprKind::Bool(v) => Some(i128::from(*v)),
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
    scalar_bounds(program, ty)
}

/// Scalar paths also certify that the observed State has one slot per
/// top-level field. In particular no flattened maps are admitted here.
pub(super) fn fields(program: &Program) -> Option<super::Fields> {
    fn collect(
        program: &Program,
        ty: spock_ir::Ty,
        path: &mut Vec<u32>,
        active: &mut std::collections::HashSet<spock_ir::Ty>,
        out: &mut super::Fields,
    ) -> Option<()> {
        if let Some(range) = scalar_bounds(program, ty) {
            out.insert(path.clone(), range);
            return Some(());
        }
        if !active.insert(ty) {
            return None;
        }
        let mut visit = |i, t| {
            path.push(i as u32);
            collect(program, t, path, active, out)?;
            path.pop();
            Some(())
        };
        match program.ty(ty) {
            Type::Def(id) => {
                let TypeDefKind::Struct(fields) = &program.def(*id).kind else { return None };
                for (i, f) in fields.iter().enumerate() {
                    visit(i, f.ty)?;
                }
            }
            Type::Tuple(items) => {
                for (i, &t) in items.iter().enumerate() {
                    visit(i, t)?;
                }
            }
            _ => return None,
        }
        active.remove(&ty);
        Some(())
    }
    let mut out = super::Fields::new();
    let TypeDefKind::Struct(fields) = &program.def(program.state).kind else { return None };
    for (i, f) in fields.iter().enumerate() {
        collect(program, f.ty, &mut vec![i as u32], &mut Default::default(), &mut out)?;
    }
    Some(out)
}

fn scalar_bounds(program: &Program, ty: spock_ir::Ty) -> Option<(i128, i128)> {
    match program.ty(ty) {
        Type::Bool => Some((0, 1)),
        // Explicit State values use checked i64 integers (RFD0001). The
        // wider solver arithmetic leaves room for strict cuts at both ends.
        Type::Nat => Some((0, i128::from(i64::MAX))),
        Type::Int => Some((i128::from(i64::MIN), i128::from(i64::MAX))),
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
    Some(possible_orders(a, b, c, d))
}

fn possible_orders(a: i128, b: i128, c: i128, d: i128) -> u64 {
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
    possible
}

// The same traversal builds cheap order masks and signed field predicates.
fn mask<'a, T: Boolean>(
    program: &Program,
    e: &'a Expr,
    compare: &mut impl FnMut(Leaf<'a>) -> Option<T>,
) -> Option<T> {
    if let ExprKind::Bool(v) = e.kind {
        return Some(T::constant(v));
    }
    if let ExprKind::Unary(spock_ir::UnOp::Not, sub) = &e.kind {
        return Some(mask(program, sub, compare)?.not());
    }
    let ExprKind::Binary(op, x, y) = &e.kind else {
        return if matches!(program.ty(e.ty), Type::Bool) { compare(Leaf::Bool(e)) } else { None };
    };
    if matches!(op, BinOp::And | BinOp::Or) {
        return Some(
            mask(program, x, compare)?.join(mask(program, y, compare)?, matches!(op, BinOp::And)),
        );
    }
    if !matches!(program.ty(x.ty), Type::Int | Type::Nat | Type::Range { .. } | Type::Bool) {
        return None;
    }
    compare(Leaf::Comparison(*op, x, y))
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
fn formula<'a, T: Boolean>(
    program: &'a Program,
    atom: &Temporal,
    visit: &mut impl FnMut(Leaf<'a>) -> Option<T>,
) -> Option<T> {
    match atom {
        Temporal::State(f, args) | Temporal::Step(f, args) if args.is_empty() => {
            mask(program, &program.fns[f.index()].body, visit)
        }
        Temporal::Not(p) => Some(formula(program, p, visit)?.not()),
        Temporal::And(ps) | Temporal::Or(ps) => {
            let all = matches!(atom, Temporal::And(_));
            ps.iter().try_fold(T::constant(all), |acc, p| {
                Some(acc.join(formula(program, p, visit)?, all))
            })
        }
        Temporal::Implies(p, q) => {
            Some(formula(program, p, visit)?.not().join(formula(program, q, visit)?, false))
        }
        _ => None,
    }
}

fn projection(mut e: &Expr, step: bool) -> Option<Projection> {
    let mut path = Vec::new();
    while let ExprKind::Field(base, i) | ExprKind::Component(base, i) = &e.kind {
        path.push(*i);
        e = base;
    }
    let post = match e.kind {
        ExprKind::Local(LocalId(0)) => false,
        ExprKind::Local(LocalId(1)) if step => true,
        _ => return None,
    };
    if path.is_empty() {
        return None;
    }
    path.reverse();
    Some(Projection { post, path })
}

/// Truth mask for all comparisons of the same two paths, including
/// comparisons that exchange the operands.
fn pair_orders<'a>(program: &'a Program, atom: &Temporal) -> Option<(&'a Expr, &'a Expr, u64)> {
    let mut pair = None;
    let accepted = formula::<u64>(program, atom, &mut |leaf| {
        let Leaf::Comparison(op, x, y) = leaf else {
            return None;
        };
        let (a, b) = *pair.get_or_insert((x, y));
        if same_path(x, a) && same_path(y, b) {
            compare(op, (LT, EQ, GT))
        } else if same_path(x, b) && same_path(y, a) {
            compare(op, (GT, EQ, LT))
        } else {
            None
        }
    })?;
    let (x, y) = pair?;
    Some((x, y, accepted))
}

/// Relate only the same scalar field before and after an edge.
/// A directional order would need more than two representatives.
pub(super) fn step_equality(program: &Program, atom: &Temporal) -> Option<(Vec<u32>, bool)> {
    if properties::level_opt(atom) != Some(Level::Step) {
        return None;
    }
    let (x, y, accepted) = pair_orders(program, atom)?;
    bounds(program, x)?;
    bounds(program, y)?;
    let a = projection(x, true)?;
    let b = projection(y, true)?;
    let changed = accepted & (LT | GT);
    (a.post != b.post && a.path == b.path && (changed == 0 || changed == (LT | GT)))
        .then_some((a.path, accepted & EQ != 0))
}

fn axis_id(program: &Program, axes: &mut Vec<Axis>, field: &Expr, step: bool) -> Option<usize> {
    let (lo, hi) = bounds(program, field)?;
    let projection = projection(field, step)?;
    Some(axes.iter().position(|a| a.projection == projection).unwrap_or_else(|| {
        axes.push(Axis { projection, lo, hi, cuts: Vec::new() });
        axes.len() - 1
    }))
}

/// On each side of zero, truncating remainder advances by one before
/// wrapping. A short interval crosses at most one wrap. A full period
/// attains every signed residue on its side, regardless of its size.
fn remainder_orders(lo: i128, hi: i128, divisor: i128, k: i128) -> u64 {
    let interval = |a, b| possible_orders(a, b, k, k);
    let half = |a: i128, b: i128, first, last| {
        if b - a >= divisor - 1 {
            return interval(first, last);
        }
        let (x, y) = (a % divisor, b % divisor);
        if x <= y { interval(x, y) } else { interval(first, y) | interval(x, last) }
    };
    let mut orders = 0;
    if lo < 0 {
        orders |= half(lo, hi.min(-1), 1 - divisor, 0);
    }
    if hi >= 0 {
        orders |= half(lo.max(0), hi, 0, divisor - 1);
    }
    orders
}

/// Admit a single total state comparison of a field remainder and a
/// literal. A positive divisor rules out both division by zero and the
/// signed overflow case MIN % -1.
fn remainder_comparison(program: &Program, atom: &Temporal) -> Option<(u64, u64)> {
    if properties::level_opt(atom) != Some(Level::State) {
        return None;
    }
    let mut possible = None;
    let accepted = formula::<u64>(program, atom, &mut |leaf| {
        let Leaf::Comparison(op, x, y) = leaf else { return None };
        if possible.is_some() {
            return None;
        }
        let (field, d, k, mask) = match (&x.kind, &y.kind) {
            (ExprKind::Binary(BinOp::Rem, field, d), _) => (field, d, y, (LT, EQ, GT)),
            (_, ExprKind::Binary(BinOp::Rem, field, d)) => (field, d, x, (GT, EQ, LT)),
            _ => return None,
        };
        projection(field, false)?;
        let divisor = literal(program, d)?;
        if divisor <= 0 {
            return None;
        }
        let (lo, hi) = bounds(program, field)?;
        possible = Some(remainder_orders(lo, hi, divisor, literal(program, k)?));
        compare(op, mask)
    })?;
    Some((possible?, accepted))
}

/// Both polarities have witnesses. This only certifies an isolated
/// atom; a second guard can constrain the very same dividend.
pub(super) fn variable_remainder(program: &Program, atom: &Temporal) -> bool {
    remainder_comparison(program, atom)
        .is_some_and(|(possible, accepted)| possible & accepted != 0 && possible & !accepted != 0)
}

/// Analyze total projections and integer literals without enumerating State.
pub(super) fn integer_comparison(program: &Program, atom: &Temporal) -> Option<IntegerComparison> {
    projection_comparison(program, atom).or_else(|| {
        let (possible, accepted) = remainder_comparison(program, atom)?;
        let matching = possible & accepted;
        (matching == 0 || matching == possible)
            .then_some(IntegerComparison::Constant(matching != 0))
    })
}

fn projection_comparison(program: &Program, atom: &Temporal) -> Option<IntegerComparison> {
    if let Some((x, y, accepted)) = pair_orders(program, atom) {
        let possible = orders(program, x, y).unwrap_or(LT | EQ | GT);
        let matching = accepted & possible;
        if matching == 0 || matching == possible {
            return Some(IntegerComparison::Constant(matching != 0));
        }
    }

    // Different paths may appear in one formula. Their comparisons
    // can still have definite truth values on the declared domains.
    if let Some(value) = formula::<u64>(program, atom, &mut |leaf| {
        let Leaf::Comparison(op, x, y) = leaf else {
            return None;
        };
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

    let step = properties::level_opt(atom)? == Level::Step;
    let mut axes: Vec<Axis> = Vec::new();
    let condition = formula(program, atom, &mut |leaf| {
        let (field, k, accepted) = match leaf {
            Leaf::Bool(p) => (p, 1, EQ),
            Leaf::Comparison(op, x, y) => match (literal(program, x), literal(program, y)) {
                (None, Some(k)) => (x, k, compare(op, (LT, EQ, GT))?),
                (Some(k), None) => (y, k, compare(op, (GT, EQ, LT))?),
                _ => {
                    let possible = orders(program, x, y)?;
                    let orders = compare(op, (LT, EQ, GT))?;
                    let matching = possible & orders;
                    if matching == 0 || matching == possible {
                        return Some(Condition::Constant(matching != 0));
                    }
                    // Relating the current and next states would require
                    // a joint edge partition, beyond the literal cuts.
                    if step {
                        return None;
                    }
                    let left = axis_id(program, &mut axes, x, false)?;
                    let right = axis_id(program, &mut axes, y, false)?;
                    return Some(Condition::Relation { left, right, orders });
                }
            },
        };
        let axis = axis_id(program, &mut axes, field, step)?;
        let (lo, hi) = (axes[axis].lo, axes[axis].hi);
        // Emit only real changes in truth. Adjacent literals may share a cut.
        let cuts = &mut axes[axis].cuts;
        if (accepted & LT != 0) != (accepted & EQ != 0) && lo < k && k <= hi {
            cuts.push(k);
        }
        if (accepted & EQ != 0) != (accepted & GT != 0) && lo <= k && k < hi {
            cuts.push(k + 1);
        }
        Some(Condition::Test { axis, k, orders: accepted })
    })?;
    for axis in &mut axes {
        axis.cuts.sort_unstable();
        axis.cuts.dedup();
    }
    let guard = IntegerGuard { axes, condition };
    // Avoid building a search program for a simple comparison. Its
    // possible orders are determined by the declared interval alone.
    match &guard.condition {
        Condition::Constant(v) => return Some(IntegerComparison::Constant(*v)),
        Condition::Test { axis, k, orders } => {
            let a = &guard.axes[*axis];
            let possible = possible_orders(a.lo, a.hi, *k, *k);
            if possible & orders == 0 {
                return Some(IntegerComparison::Constant(false));
            }
            if possible & orders == possible {
                return Some(IntegerComparison::Constant(true));
            }
        }
        _ => {
            // A single guard may have no admissible valuation or no admissible
            // counterexample. Both must be classified before labels are joined.
            for sign in [true, false] {
                if !IntegerGuard::compatible(std::iter::once((&guard, sign))) {
                    return Some(IntegerComparison::Constant(!sign));
                }
            }
        }
    }
    Some(if step { IntegerComparison::Step(guard) } else { IntegerComparison::Field(guard) })
}
