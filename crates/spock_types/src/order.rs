//! The last pass of lowering: the constants in an order the engine can evaluate them in.
//!
//! The front end makes constants as it goes: the declared ones first, in the order their values
//! name each other, then the bounds of each range type as it lowers the type. A declared
//! constant whose value lists the values of a range type, such as `{ n for n: Node }` with
//! `type Node = 0..N;`, needs that range's bounds before it, and one that calls a function
//! needs the constants the function uses. This pass sorts the constants so each comes after
//! the constants it names, the bounds of the types it uses and the constants of the functions
//! it calls, and renumbers every use. [`Program::validate`] checks all three.

use std::collections::BTreeSet;

use spock_ir::{
    self as ir, ConstId, Domain, Expr, ExprKind, FnId, PathStep, Program, Step, Temporal,
};
use spock_syntax::{Diagnostic, Span};

/// Sorts the constants so each uses only earlier ones, keeping their order where it can, and
/// renumbers every use. A constant that needs itself, through a range's bounds or a function,
/// is an error.
pub(crate) fn order_consts(p: &mut Program) -> Result<(), Diagnostic> {
    let fn_uses = fn_uses(p);
    let uses: Vec<Vec<Use>> = p.consts.iter().map(|c| uses(p, c, &fn_uses)).collect();
    let mut marks = vec![Mark::New; uses.len()];
    let mut order = Vec::with_capacity(uses.len());
    for i in 0..uses.len() {
        if let Err(cycle) = visit(i, &uses, &mut marks, &mut order) {
            let c = &p.consts[cycle.konst];
            let through = match cycle.via {
                Some(f) => format!("the function {}", p.fns[f.index()].name),
                None => "the bounds of a range".into(),
            };
            return Err(Diagnostic::new(
                Span { lo: c.span.lo, hi: c.span.hi },
                format!("constant {} needs itself, through {through}", c.name),
            )
            .in_file(&p.files[c.span.file as usize]));
        }
    }
    if order.iter().enumerate().all(|(k, &i)| k == i) {
        return Ok(());
    }
    let mut new = vec![ConstId(0); order.len()];
    for (k, &i) in order.iter().enumerate() {
        new[i] = ConstId(k as u32);
    }
    for ty in &mut p.tys {
        if let ir::Type::Range { lo, hi } = ty {
            *lo = new[lo.index()];
            *hi = new[hi.index()];
        }
    }
    let mut consts: Vec<Option<ir::Const>> =
        std::mem::take(&mut p.consts).into_iter().map(Some).collect();
    for &i in &order {
        let mut c = consts[i].take().expect("each constant once");
        if let Some(value) = &mut c.value {
            expr(value, &new);
        }
        p.consts.push(c);
    }
    for f in &mut p.fns {
        expr(&mut f.body, &new);
    }
    for a in &mut p.actions {
        step(&mut a.body, &new);
    }
    for property in &mut p.model.properties {
        temporal(&mut property.formula, &new);
    }
    for fairness in &mut p.model.fairness {
        fairness.binders.iter_mut().for_each(|(_, d)| domain(d, &new));
        fairness.args.iter_mut().for_each(|a| expr(a, &new));
    }
    Ok(())
}

/// A constant another uses, and the function it calls that uses it, if that's how.
struct Use {
    konst: usize,
    via: Option<FnId>,
}

/// Walks every type reachable from `ty` iteratively, skipping already-visited `Ty`s so
/// deep nested types (e.g. `Option<Option<...>>`) are traversed O(1) times per `Ty`.
fn collect_ty_consts(p: &Program, ty: ir::Ty, seen: &mut [bool], mut f: impl FnMut(ConstId)) {
    if seen[ty.index()] {
        return;
    }
    let mut work = vec![ty];
    while let Some(t) = work.pop() {
        if seen[t.index()] {
            continue;
        }
        seen[t.index()] = true;
        match p.ty(t) {
            ir::Type::Bool
            | ir::Type::Int
            | ir::Type::Nat
            | ir::Type::BitVec(_)
            | ir::Type::Float(_)
            | ir::Type::Rational
            | ir::Type::Char
            | ir::Type::String => {}
            ir::Type::Range { lo, hi } => {
                f(*lo);
                f(*hi);
            }
            ir::Type::Set(a) | ir::Type::Seq(a) => work.push(*a),
            ir::Type::Map(k, v) => {
                work.push(*k);
                work.push(*v);
            }
            ir::Type::Tuple(items) => work.extend(items.iter().copied()),
            ir::Type::Def(id) => match &p.def(*id).kind {
                ir::TypeDefKind::Atoms(_) | ir::TypeDefKind::Abstract => {}
                ir::TypeDefKind::Struct(fields) => work.extend(fields.iter().map(|fld| fld.ty)),
                ir::TypeDefKind::Variant(ctors) => {
                    for c in ctors {
                        work.extend(c.fields.iter().map(|fld| fld.ty));
                    }
                }
            },
        }
    }
}

/// The constants `c` uses: those it names, the bounds of every type in it, and those of the
/// functions it calls.
fn uses(p: &Program, c: &ir::Const, fn_uses: &[BTreeSet<usize>]) -> Vec<Use> {
    let mut out = Vec::new();
    let mut seen = vec![false; p.tys.len()];
    let mut named = |id: ConstId| out.push(Use { konst: id.index(), via: None });
    collect_ty_consts(p, c.ty, &mut seen, &mut named);
    c.locals.iter().for_each(|l| collect_ty_consts(p, l.ty, &mut seen, &mut named));
    let mut calls = Vec::new();
    if let Some(value) = &c.value {
        value.visit(&mut |e| {
            if let ExprKind::Const(id) = e.kind {
                named(id);
            }
            if let ExprKind::Call(f, _) = e.kind {
                calls.push(f);
            }
            collect_ty_consts(p, e.ty, &mut seen, &mut named);
        });
    }
    for f in calls {
        out.extend(fn_uses[f.index()].iter().map(|&konst| Use { konst, via: Some(f) }));
    }
    out
}

/// The constants each function uses: those it names and the bounds of its types, and those of
/// the functions it calls, through any number of calls.
fn fn_uses(p: &Program) -> Vec<BTreeSet<usize>> {
    let mut calls = Vec::with_capacity(p.fns.len());
    let mut out: Vec<BTreeSet<usize>> = Vec::with_capacity(p.fns.len());
    for f in &p.fns {
        let mut consts = BTreeSet::new();
        let mut callees = Vec::new();
        let mut seen = vec![false; p.tys.len()];
        let mut named = |id: ConstId| {
            consts.insert(id.index());
        };
        collect_ty_consts(p, f.ret, &mut seen, &mut named);
        f.locals.iter().for_each(|l| collect_ty_consts(p, l.ty, &mut seen, &mut named));
        f.body.visit(&mut |e| {
            if let ExprKind::Const(id) = e.kind {
                named(id);
            }
            if let ExprKind::Call(g, _) = e.kind {
                callees.push(g.index());
            }
            collect_ty_consts(p, e.ty, &mut seen, &mut named);
        });
        out.push(consts);
        calls.push(callees);
    }
    // Functions may be recursive, so this repeats until no function gains a constant.
    let mut changed = true;
    while changed {
        changed = false;
        for f in 0..out.len() {
            for &g in &calls[f] {
                let gained: Vec<usize> = out[g].difference(&out[f]).copied().collect();
                changed |= !gained.is_empty();
                out[f].extend(gained);
            }
        }
    }
    out
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Mark {
    New,
    Open,
    Done,
}

/// A constant that needs itself, and a function on the way, if there is one.
struct Cycle {
    konst: usize,
    via: Option<FnId>,
    /// Whether the search has unwound past `konst`, out of the cycle.
    closed: bool,
}

/// Puts `i` in `order` after everything it uses; `Err` names a constant that needs itself.
fn visit(
    i: usize,
    uses: &[Vec<Use>],
    marks: &mut [Mark],
    order: &mut Vec<usize>,
) -> Result<(), Cycle> {
    match marks[i] {
        Mark::Done => return Ok(()),
        Mark::Open => return Err(Cycle { konst: i, via: None, closed: false }),
        Mark::New => {}
    }
    marks[i] = Mark::Open;
    for used in &uses[i] {
        if let Err(mut cycle) = visit(used.konst, uses, marks, order) {
            if !cycle.closed {
                cycle.via = cycle.via.or(used.via);
                cycle.closed = i == cycle.konst;
            }
            return Err(cycle);
        }
    }
    marks[i] = Mark::Done;
    order.push(i);
    Ok(())
}

fn expr(e: &mut Expr, new: &[ConstId]) {
    crate::grow_stack(|| expr_inner(e, new));
}

fn expr_inner(e: &mut Expr, new: &[ConstId]) {
    match &mut e.kind {
        ExprKind::Const(id) => *id = new[id.index()],
        ExprKind::Bool(_)
        | ExprKind::Int(_)
        | ExprKind::BitVec(_)
        | ExprKind::Float(_)
        | ExprKind::Rational(_)
        | ExprKind::Char(_)
        | ExprKind::Str(_)
        | ExprKind::Atom(..)
        | ExprKind::Local(_) => {}
        ExprKind::Field(a, _) | ExprKind::Component(a, _) | ExprKind::Unary(_, a) => expr(a, new),
        ExprKind::Index(a, b) | ExprKind::Binary(_, a, b) => {
            expr(a, new);
            expr(b, new);
        }
        ExprKind::Builtin(_, args)
        | ExprKind::Call(_, args)
        | ExprKind::Struct(_, args)
        | ExprKind::Ctor(_, _, args)
        | ExprKind::Tuple(args)
        | ExprKind::Set(args)
        | ExprKind::Seq(args)
        | ExprKind::Enabled(_, args) => args.iter_mut().for_each(|a| expr(a, new)),
        ExprKind::If { cond, then, otherwise } => {
            expr(cond, new);
            expr(then, new);
            expr(otherwise, new);
        }
        ExprKind::Match { scrutinee, arms } => {
            expr(scrutinee, new);
            arms.iter_mut().for_each(|(_, arm)| expr(arm, new));
        }
        ExprKind::Let { value, body, .. } => {
            expr(value, new);
            expr(body, new);
        }
        ExprKind::Map(pairs) => pairs.iter_mut().for_each(|(k, v)| {
            expr(k, new);
            expr(v, new);
        }),
        ExprKind::Update { base, updates } => {
            expr(base, new);
            for (path, value) in updates {
                for path_step in path {
                    if let PathStep::Index(key) = path_step {
                        expr(key, new);
                    }
                }
                expr(value, new);
            }
        }
        ExprKind::Quant { binders, body, .. } => {
            binders.iter_mut().for_each(|(_, d)| domain(d, new));
            expr(body, new);
        }
        ExprKind::SetOf { binders, filter, value } => {
            binders.iter_mut().for_each(|(_, d)| domain(d, new));
            if let Some(filter) = filter {
                expr(filter, new);
            }
            expr(value, new);
        }
        ExprKind::Choose { domain: d, body: value, .. }
        | ExprKind::MapOf { domain: d, value, .. } => {
            domain(d, new);
            expr(value, new);
        }
    }
}

fn domain(d: &mut Domain, new: &[ConstId]) {
    if let Domain::Set(set) = d {
        expr(set, new);
    }
}

fn step(s: &mut Step, new: &[ConstId]) {
    crate::grow_stack(|| step_inner(s, new));
}

fn step_inner(s: &mut Step, new: &[ConstId]) {
    match s {
        Step::Yield(e) => expr(e, new),
        Step::Stop => {}
        Step::Let { value, then, .. } => {
            expr(value, new);
            step(then, new);
        }
        Step::OneOf { domain: d, then, .. } => {
            domain(d, new);
            step(then, new);
        }
        Step::Random { domain: d, outcome, .. } => {
            domain(d, new);
            expr(outcome, new);
        }
        Step::Any(branches) => branches.iter_mut().for_each(|b| step(b, new)),
        Step::If { cond, then, otherwise } => {
            expr(cond, new);
            step(then, new);
            step(otherwise, new);
        }
        Step::Match { scrutinee, arms } => {
            expr(scrutinee, new);
            arms.iter_mut().for_each(|(_, arm)| step(arm, new));
        }
        Step::Bind { args, then, .. } => {
            args.iter_mut().for_each(|a| expr(a, new));
            step(then, new);
        }
    }
}

fn temporal(t: &mut Temporal, new: &[ConstId]) {
    crate::grow_stack(|| temporal_inner(t, new));
}

fn temporal_inner(t: &mut Temporal, new: &[ConstId]) {
    match t {
        // These formulas refer to functions, not directly to constant IDs.
        Temporal::Branch(_) | Temporal::Past(_) | Temporal::Probability(..) => {}
        Temporal::State(_, args) | Temporal::Step(_, args) => {
            args.iter_mut().for_each(|a| expr(a, new))
        }
        Temporal::Not(a) | Temporal::Always(a) | Temporal::Eventually(a) => temporal(a, new),
        Temporal::And(items) | Temporal::Or(items) => {
            items.iter_mut().for_each(|item| temporal(item, new))
        }
        Temporal::Implies(a, b) | Temporal::LeadsTo(a, b) => {
            temporal(a, new);
            temporal(b, new);
        }
        Temporal::All(_, d, body) | Temporal::Any(_, d, body) => {
            domain(d, new);
            temporal(body, new);
        }
    }
}
