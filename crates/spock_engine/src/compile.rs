//! The compiler from spock_ir to bytecode (RFD0004).
//!
//! Each action's step tree becomes code with explicit loops and branches. A yield emits the
//! state to the search, binds it for the rest of an action that called this one, or, under
//! `enabled`, says that the action has a successor. A function that doesn't recurse is
//! inlined; a recursive one is a subroutine with a frame for each call. Constants are compiled
//! and run first, so the rest of the code uses their values as literals. The state is never
//! built as a value unless the code uses it as one: `self.f` reads the field.

use std::{collections::HashMap, rc::Rc};

use spock_ir::{
    ActionId, BinOp, Builtin, Domain, Expr, ExprKind, FnId, LocalId, PathStep, Pattern, Program,
    Span, Step, Ty, Type, TypeDefKind, UnOp,
};

use crate::{
    Backend,
    code::*,
    hoist::{Hoist, is_costly, known_int_with},
    layout::Layout,
    order::int_of,
    rt::{Error, Heap, MAX_ELEMENTS},
    types::TypeChecks,
    vm::Vm,
    word::Word,
};

type R<T> = std::result::Result<T, Error>;

/// The most instructions a model compiles to.
const MAX_INSTS: usize = 1 << 23;
/// Above these thresholds, compiling the whole model as a single Cranelift function costs
/// far more compile time and memory than running the Tier 0 VM loop (issues #23, #69).
const MAX_NATIVE_INSTS: usize = 16_384;
const MAX_NATIVE_REGS: u32 = 8_192;
const MAX_NATIVE_FNS: usize = 128;
/// The most calls inlined inside one another before emitting a subroutine call (`CallFn`)
/// instead. Keeps non-recursive call chains from exhausting the compiler's call stack —
/// especially in wasm, where the stack is the JavaScript engine's (P2-BB, RFD0011).
#[cfg(not(target_arch = "wasm32"))]
const MAX_INLINED: usize = 256;
#[cfg(target_arch = "wasm32")]
const MAX_INLINED: usize = 16;
/// The most elements of a finite type whose sets `Domain::Type` enumerates.
const MAX_SET_ELEMENTS: usize = 20;

/// An action being compiled.
struct Frame {
    action: ActionId,
    /// Its arguments after `self`.
    args: Vec<Bind>,
    /// Whether it names the steps it emits. A trace names a step by the innermost action it
    /// reaches through tail calls on `self`, as TLC names a step by the innermost disjunct it
    /// went through: a call on a state an action made belongs to the action that made it, so
    /// `let s = self.a(); s.b()` names the action it is in, not `b`.
    names: bool,
}

/// What a local is bound to.
#[derive(Clone, Copy, Debug)]
enum Bind {
    Reg(Reg),
    /// A state that isn't built: its fields are read from the current state or the next one.
    State(Src),
    /// A single field of an unbuilt state, kept lazy until indexed, updated in-place into
    /// the next state, or materialized as a value.
    StateField(Src, u32),
    /// The `idx`-th map of `maps(keys, vals)`, kept uninterned until stored straight into a
    /// slotted map field (`StoreMapAt`) or materialized via `Op3::MapAt`.
    MapAt {
        keys: Reg,
        vals: Reg,
        idx: Reg,
    },
}

/// Prepared map target for key-presence probes without materializing `m.keys()`.
#[derive(Clone, Copy)]
enum MapProbe {
    Slot { src: Src, field: u32 },
    Register(Reg),
}

/// A projection whose inputs are already in registers. Only reads of immutable
/// values qualify, never the slots of a successor under construction.
#[derive(Clone, Copy, PartialEq)]
enum Projection {
    Current(u32),
    Field(Reg, u32),
    Get(Reg, Reg),
    Index(Reg, Reg),
}

/// The locals of the body being compiled, by id.
#[derive(Clone)]
struct Scope {
    locals: Vec<Option<Bind>>,
    /// The depth of each local: the level of the deepest loop of the action being compiled
    /// whose iterations can change its value, 0 for none, `UNKNOWN` when not worked out.
    depths: Vec<u32>,
    /// Successful reads dominating this part of a conditional expression.
    projections: Vec<(Projection, Reg)>,
}

/// The depth of a local whose value may change anywhere.
const UNKNOWN: u32 = u32::MAX;

impl Scope {
    fn new(n: usize) -> Scope {
        Scope { locals: vec![None; n], depths: vec![UNKNOWN; n], projections: Vec::new() }
    }

    /// The straight-line prefix of a condition has run on *every* way into
    /// either arm. Reuse those reads in that arm. Stop at the first unrelated
    /// instruction, in particular before any jump around a short-circuit RHS.
    /// Bound both the scan and the lookup cost for long chains of conditions.
    fn remember_prefix(&mut self, code: &[Inst]) {
        for &inst in code.iter().take(8 - self.projections.len()) {
            let (read, dst) = match inst {
                Inst::LoadCur { dst, var } => (Projection::Current(var), dst),
                Inst::Field { dst, src, index } => (Projection::Field(src, index), dst),
                Inst::Op2 { op: Op2::Get, dst, a, b } => (Projection::Get(a, b), dst),
                Inst::Op2 { op: Op2::Index, dst, a, b } => (Projection::Index(a, b), dst),
                _ => break,
            };
            self.projections.push((read, dst));
        }
    }

    fn projected(&self, read: Projection) -> Option<Reg> {
        self.projections.iter().find(|(r, _)| *r == read).map(|&(_, dst)| dst)
    }

    fn set(&mut self, id: LocalId, bind: Bind) {
        self.set_at(id, bind, UNKNOWN);
    }

    fn set_at(&mut self, id: LocalId, bind: Bind, depth: u32) {
        self.locals[id.index()] = Some(bind);
        self.depths[id.index()] = depth;
    }

    /// The depth of `e`: the deepest of the locals it reads. A local it binds itself isn't
    /// bound yet, and doesn't count.
    fn depth(&self, e: &Expr) -> u32 {
        let mut depth = 0;
        e.visit(&mut |e| {
            if let ExprKind::Local(l) = e.kind
                && self.locals[l.index()].is_some()
            {
                depth = depth.max(self.depths[l.index()]);
            }
        });
        depth
    }
}

/// The most integers in a range built when compiling.
const FOLD_MAX: usize = 1 << 12;

/// The element of `e`, if it is a set literal with one.
/// Whether a domain is streamed without first building its set (`Compiler::each`).
fn is_streamed(domain: &Domain) -> bool {
    matches!(
        domain,
        Domain::Set(set)
            if matches!(
                set.kind,
                ExprKind::Builtin(
                    Builtin::RangeSet
                        | Builtin::RangeSetExcl
                        | Builtin::Maps
                        | Builtin::Subsets,
                    _
                )
            )
    )
}

/// Whether loops over `domains` can run more times than a collection that exists has
/// elements: there are several, or the one is streamed without materializing a set. What a
/// comprehension collects in such loops is limited (`Code::limited`); `Hoist::can_fail` knows
/// the same of it.
pub(crate) fn unbounded<'d>(mut domains: impl Iterator<Item = &'d Domain>) -> bool {
    match (domains.next(), domains.next()) {
        (None, _) => false,
        (Some(only), None) => is_streamed(only),
        (Some(_), Some(_)) => true,
    }
}

fn only_element(e: &Expr) -> Option<&Expr> {
    match &e.kind {
        ExprKind::Set(elements) if elements.len() == 1 => Some(&elements[0]),
        _ => None,
    }
}

/// What a binary operation does once its left operand is in a register.
enum AfterLeft<'e> {
    /// `a && b`, `a || b` and `a ==> b`: `right` unless `a` is `when`, and then `value`.
    Short { when: bool, value: bool, right: &'e Expr },
    /// `op` of `a` and `right`.
    Op2 { op: Op2, right: &'e Expr },
}

/// What `a op b` does once `a` is in a register, if it compiles `a` before anything else, as
/// all but `x in s` and `{x} | s` do.
fn after_left<'e>(op: BinOp, a: &'e Expr, b: &'e Expr) -> Option<AfterLeft<'e>> {
    let short = |when, value| Some(AfterLeft::Short { when, value, right: b });
    let op = match op {
        BinOp::And => return short(false, false),
        BinOp::Or => return short(true, true),
        BinOp::Implies => return short(false, true),
        BinOp::In => return None,
        // A set with one element more or less, without building `{x}`.
        BinOp::Union | BinOp::Diff if let Some(x) = only_element(b) => {
            let op = if op == BinOp::Union { Op2::With } else { Op2::Without };
            return Some(AfterLeft::Op2 { op, right: x });
        }
        BinOp::Union if only_element(a).is_some() => return None,
        BinOp::Eq => Op2::Eq,
        BinOp::Ne => Op2::Ne,
        BinOp::Lt => Op2::Lt,
        BinOp::Le => Op2::Le,
        BinOp::Gt => Op2::Gt,
        BinOp::Ge => Op2::Ge,
        BinOp::Add => Op2::Add,
        BinOp::Sub => Op2::Sub,
        BinOp::Mul => Op2::Mul,
        BinOp::Div => Op2::Div,
        BinOp::Rem => Op2::Rem,
        BinOp::Union => Op2::Union,
        BinOp::Intersect => Op2::Intersect,
        BinOp::Diff => Op2::Diff,
        BinOp::Subset => Op2::Subset,
        BinOp::Concat => Op2::Concat,
    };
    Some(AfterLeft::Op2 { op, right: b })
}

fn is_local_component(e: &Expr, local: LocalId, idx: u32) -> bool {
    matches!(
        &e.kind,
        ExprKind::Component(inner, i) if *i == idx && matches!(inner.kind, ExprKind::Local(l) if l == local)
    )
}

fn expr_mentions_local(e: &Expr, target: LocalId) -> bool {
    let mut found = false;
    e.visit(&mut |sub| {
        if matches!(sub.kind, ExprKind::Local(l) if l == target) {
            found = true;
        }
    });
    found
}

/// Matches relational composition `{ (p.0, q.1) for p in r1, q in r2 if p.1 == q.0 }`
/// (where `r2` does not depend on `p`), allowing `compile` to emit O(|E1| + |E2| + |out|)
/// `Op2::RelJoin` while keeping pure `SetOf` IR for SMT and GPU backends.
fn match_rel_join_setof<'a>(
    binders: &'a [(LocalId, Domain)],
    filter: Option<&'a Expr>,
    value: &'a Expr,
) -> Option<(&'a Expr, &'a Expr)> {
    let [(p, Domain::Set(r1)), (q, Domain::Set(r2))] = binders else {
        return None;
    };
    if expr_mentions_local(r2, *p) {
        return None;
    }
    let ExprKind::Tuple(elems) = &value.kind else {
        return None;
    };
    if elems.len() != 2
        || !is_local_component(&elems[0], *p, 0)
        || !is_local_component(&elems[1], *q, 1)
    {
        return None;
    }
    let ExprKind::Binary(BinOp::Eq, lhs, rhs) = &filter?.kind else {
        return None;
    };
    let eq_ok = (is_local_component(lhs, *p, 1) && is_local_component(rhs, *q, 0))
        || (is_local_component(lhs, *q, 0) && is_local_component(rhs, *p, 1));
    eq_ok.then_some((r1, r2))
}

fn collect_pattern_locals(pat: &Pattern, out: &mut Vec<LocalId>) {
    match pat {
        Pattern::Bind(l) => out.push(*l),
        Pattern::Ctor(_, _, subs) | Pattern::Struct(_, subs) | Pattern::Tuple(subs) => {
            for s in subs {
                collect_pattern_locals(s, out);
            }
        }
        Pattern::Or(alts) => {
            if let Some(first) = alts.first() {
                collect_pattern_locals(first, out);
            }
        }
        Pattern::Wild
        | Pattern::Bool(_)
        | Pattern::Int(_)
        | Pattern::BitVec(_)
        | Pattern::Float(_)
        | Pattern::Rational(_)
        | Pattern::Char(_)
        | Pattern::Str(_)
        | Pattern::Atom(..) => {}
    }
}

/// Checks whether `choose x in S { all y in S' { x <= y } }` (or `y <= x`, `x >= y`)
/// is an exact integer/range extremum over the same pure set expression `S`.
fn match_choose_extremum(x: LocalId, set_expr: &Expr, body: &Expr, p: &Program) -> Option<Op1> {
    let Type::Set(elem_ty) = p.ty(set_expr.ty) else {
        return None;
    };
    if !matches!(p.ty(*elem_ty), Type::Int | Type::Nat | Type::Range { .. }) {
        return None;
    }
    let ExprKind::Quant { exists: false, binders, body: qbody } = &body.kind else {
        return None;
    };
    if binders.len() != 1 {
        return None;
    }
    let (y, Domain::Set(inner_set)) = &binders[0] else {
        return None;
    };
    if !same_simple_expr(set_expr, inner_set) {
        return None;
    }
    let ExprKind::Binary(op, lhs, rhs) = &qbody.kind else {
        return None;
    };
    let is_x = |e: &Expr| matches!(e.kind, ExprKind::Local(l) if l == x);
    let is_y = |e: &Expr| matches!(e.kind, ExprKind::Local(l) if l == *y);
    match op {
        BinOp::Le if is_x(lhs) && is_y(rhs) => Some(Op1::Min),
        BinOp::Ge if is_y(lhs) && is_x(rhs) => Some(Op1::Min),
        BinOp::Le if is_y(lhs) && is_x(rhs) => Some(Op1::Max),
        BinOp::Ge if is_x(lhs) && is_y(rhs) => Some(Op1::Max),
        _ => None,
    }
}

fn same_simple_expr(a: &Expr, b: &Expr) -> bool {
    match (&a.kind, &b.kind) {
        (ExprKind::Local(x), ExprKind::Local(y)) => x == y,
        (ExprKind::Const(x), ExprKind::Const(y)) => x == y,
        (ExprKind::Field(ea, fa), ExprKind::Field(eb, fb)) => fa == fb && same_simple_expr(ea, eb),
        (ExprKind::Component(ea, ia), ExprKind::Component(eb, ib)) => {
            ia == ib && same_simple_expr(ea, eb)
        }
        (ExprKind::Index(ea, ka), ExprKind::Index(eb, kb)) => {
            same_simple_expr(ea, eb) && same_simple_expr(ka, kb)
        }
        (ExprKind::Call(fa, aa), ExprKind::Call(fb, ab)) => {
            fa == fb
                && aa.len() == ab.len()
                && aa.iter().zip(ab).all(|(x, y)| same_simple_expr(x, y))
        }
        _ => false,
    }
}

/// Matches emptiness / non-emptiness binary checks on collections:
/// `s.is_empty()` (`s.len() == 0`), `s.len() != 0`, `s.len() > 0`, `s.len() >= 1`,
/// `s.len() <= 0`, `s.len() < 1`, `s == {}`, `s != {}` (and commuted forms).
/// Returns `Some((negated, target))` where `negated == false` tests emptiness (`|s| == 0`)
/// and `negated == true` tests non-emptiness (`|s| > 0`).
fn match_emptiness_binary<'e>(
    op: BinOp,
    a: &'e Expr,
    b: &'e Expr,
    p: &Program,
) -> Option<(bool, &'e Expr)> {
    let len_of = |e: &'e Expr| match &e.kind {
        ExprKind::Builtin(Builtin::Len, args) => Some(&args[0]),
        _ => None,
    };
    let is_int = |e: &Expr, n: i64| matches!(e.kind, ExprKind::Int(v) if v == n);
    let is_empty_set = |e: &Expr| matches!(&e.kind, ExprKind::Set(xs) if xs.is_empty());
    let is_set_ty = |e: &Expr| matches!(p.ty(e.ty), Type::Set(_));
    match op {
        BinOp::Eq => {
            if let Some(s) = len_of(a)
                && is_int(b, 0)
            {
                Some((false, s))
            } else if is_int(a, 0)
                && let Some(s) = len_of(b)
            {
                Some((false, s))
            } else if is_empty_set(b) && is_set_ty(a) {
                Some((false, a))
            } else if is_empty_set(a) && is_set_ty(b) {
                Some((false, b))
            } else {
                None
            }
        }
        BinOp::Ne => {
            if let Some(s) = len_of(a)
                && is_int(b, 0)
            {
                Some((true, s))
            } else if is_int(a, 0)
                && let Some(s) = len_of(b)
            {
                Some((true, s))
            } else if is_empty_set(b) && is_set_ty(a) {
                Some((true, a))
            } else if is_empty_set(a) && is_set_ty(b) {
                Some((true, b))
            } else {
                None
            }
        }
        BinOp::Gt => {
            if let Some(s) = len_of(a)
                && is_int(b, 0)
            {
                Some((true, s))
            } else if is_int(a, 1)
                && let Some(s) = len_of(b)
            {
                Some((false, s))
            } else {
                None
            }
        }
        BinOp::Lt => {
            if is_int(a, 0)
                && let Some(s) = len_of(b)
            {
                Some((true, s))
            } else if let Some(s) = len_of(a)
                && is_int(b, 1)
            {
                Some((false, s))
            } else {
                None
            }
        }
        BinOp::Ge => {
            if let Some(s) = len_of(a)
                && is_int(b, 1)
            {
                Some((true, s))
            } else if is_int(a, 0)
                && let Some(s) = len_of(b)
            {
                Some((false, s))
            } else {
                None
            }
        }
        BinOp::Le => {
            if is_int(a, 1)
                && let Some(s) = len_of(b)
            {
                Some((true, s))
            } else if let Some(s) = len_of(a)
                && is_int(b, 0)
            {
                Some((false, s))
            } else {
                None
            }
        }
        _ => None,
    }
}

/// Base set of a powerset domain (`D.subsets()` or `Domain::Type(Set<T>)`).
enum SubsetBase<'e> {
    Expr(&'e Expr, Span),
    TypeSet(Ty, Ty),
}

#[derive(Clone, Copy)]
enum CardOp {
    Eq,
    Le,
    Ge,
    Lt,
    Gt,
}

enum SubsetGuard<'e> {
    Upper(&'e Expr),
    Lower(&'e Expr),
    Member(&'e Expr),
    NotMember(&'e Expr),
    Card(CardOp, &'e Expr),
    NonEmpty,
    Empty,
}

/// Computes the half-open canonical subset rank interval `[rank_lo, rank_hi)` for subsets of
/// an `m`-element set (`m <= 54`) whose cardinalities lie in `[a, b]`.
/// Returns `Some((0, 0))` when the interval is empty (`a > b` or `a > m`), using checked
/// arithmetic throughout so sums never overflow `u64` or small-integer word bounds.
fn pascal_rank_interval(m: u64, a: u64, b: u64) -> Option<(u64, u64)> {
    const MAX_BITS: u64 = 54;
    if m > MAX_BITS {
        return None;
    }
    let b = b.min(m);
    if a > b {
        return Some((0, 0));
    }
    let mut sum = 0u64;
    let mut term = 1u64;
    let mut rank_lo = 0u64;
    for i in 0..=b {
        if i == a {
            rank_lo = sum;
        }
        sum = sum.checked_add(term)?;
        if i < b {
            let num = term.checked_mul(m - i)?;
            term = num / (i + 1);
        }
    }
    Some((rank_lo, sum))
}

fn flatten_and<'e>(e: &'e Expr, out: &mut Vec<&'e Expr>) {
    let mut stack = vec![e];
    while let Some(cur) = stack.pop() {
        if let ExprKind::Binary(BinOp::And, a, b) = &cur.kind {
            stack.push(b);
            stack.push(a);
        } else {
            out.push(cur);
        }
    }
}

fn rebuild_and(conjuncts: &[&Expr]) -> Option<Expr> {
    let (&first, rest) = conjuncts.split_first()?;
    let mut acc = first.clone();
    for &c in rest {
        let span = acc.span;
        let ty = acc.ty;
        acc = Expr {
            kind: ExprKind::Binary(BinOp::And, Box::new(acc), Box::new(c.clone())),
            ty,
            span,
        };
    }
    Some(acc)
}

/// Extracted guard on a map variable `f` bound to `maps(K, V)`.
enum MapGuard<'e> {
    /// `all k in K { f[k] == v }` (uniform across all keys).
    UniformEq(&'e Expr),
    /// `all k in K { f[k] != v }` (uniform across all keys).
    UniformNe(&'e Expr),
    /// `all k in K { f[k] in S }` (uniform across all keys).
    UniformIn(&'e Expr),
    /// `all k in K { !(f[k] in S) }` (uniform across all keys).
    UniformNotIn(&'e Expr),
    /// `all k in K { P(f[k]) }` with `f[k]` replaced by `Local(f_local)`.
    UniformPred(LocalId, Expr),
    /// `all k in K { P(k, f[k]) }` with `f[k]` replaced by `Local(f_local)`.
    PerKeyPred(LocalId, LocalId, Expr),
    /// `f[k] == v` (with span of `f[k]` for `"the key isn't in the map"`).
    PointEq(&'e Expr, &'e Expr, Span),
    /// `f[k] != v`.
    PointNe(&'e Expr, &'e Expr, Span),
    /// `f[k] in S`.
    PointIn(&'e Expr, &'e Expr, Span),
    /// `!(f[k] in S)`.
    PointNotIn(&'e Expr, &'e Expr, Span),
}

impl MapGuard<'_> {
    fn is_point(&self) -> bool {
        matches!(
            self,
            MapGuard::PointEq(..)
                | MapGuard::PointNe(..)
                | MapGuard::PointIn(..)
                | MapGuard::PointNotIn(..)
        )
    }

    fn is_uniform(&self) -> bool {
        matches!(
            self,
            MapGuard::UniformEq(_)
                | MapGuard::UniformNe(_)
                | MapGuard::UniformIn(_)
                | MapGuard::UniformNotIn(_)
                | MapGuard::UniformPred(..)
        )
    }
}

/// How the next state gets a field.
#[derive(Clone, Copy)]
enum Write {
    /// Copied from the current state when the state is emitted.
    Copy,
    /// Stored from a register when the state is emitted.
    Reg(Reg),
    /// Written straight into a slotted map field from a streamed `maps(keys, vals)` loop.
    MapAt { keys: Reg, vals: Reg, idx: Reg },
    /// Already written into the next state.
    Done,
}

/// The only observations of an otherwise unused successor in a filtered `enabled`.
#[derive(Clone, Copy)]
enum SuccessorTest {
    /// A non-stuttering step.
    Changes,
    /// A step to the given state, including a stutter.
    Reaches(Src),
    /// A non-stuttering step to `next`.
    Taken,
}

/// Where a step's yields go.
#[derive(Clone, Copy)]
enum Yield {
    /// To the search, as the action `action` made it.
    Emit,
    /// Into `reg`, then into the rest of the calling action, the subroutine at `at`.
    Cont { reg: Reg, at: Label },
    /// For `enabled`: set `reg` to true, unwind to `mark` and jump to `done`.
    Flag { reg: Reg, mark: Reg, done: Label, test: Option<SuccessorTest> },
}

/// Compiles `program` for the search, with `initial` checked on every initial state, and
/// `live`, each with how many states it takes and how many arguments after them, for the
/// liveness check. Its constants are run, and interned in `heap`.
pub(crate) fn compile(
    program: &Program,
    initial: &[FnId],
    live: &[(FnId, usize, usize)],
    heap: &mut Heap,
    backend: Backend,
) -> R<Compiled> {
    compile_with_options_extra(
        program,
        initial,
        live,
        &[],
        heap,
        backend,
        false,
        false,
        false,
        None,
    )
    .map(|(compiled, _)| compiled)
}

/// Compile the regular entries and a second entry for a trace that supplies all of an
/// action's parameters. The trace matcher proves when it may use that entry instead of next.
pub(crate) fn compile_trace_action(
    program: &Program,
    initial: &[FnId],
    action: ActionId,
    heap: &mut Heap,
    backend: Backend,
) -> R<(Compiled, Param)> {
    let (compiled, entry) = compile_with_options_extra(
        program,
        initial,
        &[],
        &[],
        heap,
        backend,
        false,
        false,
        false,
        Some(action),
    )?;
    Ok((compiled, entry.expect("requested an action entry")))
}

/// Like [`compile`], also compiling `extra` zero-arg state functions (`fn(self) -> T`) into
/// [`Compiled::extra`] for witness reachability goals and projections (issues #37, #39).
pub(crate) fn compile_with_extra(
    program: &Program,
    initial: &[FnId],
    extra: &[FnId],
    heap: &mut Heap,
    backend: Backend,
) -> R<Compiled> {
    compile_with_options_extra(
        program,
        initial,
        &[],
        extra,
        heap,
        backend,
        false,
        false,
        false,
        None,
    )
    .map(|(compiled, _)| compiled)
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn compile_with_options(
    program: &Program,
    initial: &[FnId],
    live: &[(FnId, usize, usize)],
    heap: &mut Heap,
    backend: Backend,
    por: bool,
    arms: bool,
    tiered: bool,
) -> R<Compiled> {
    compile_with_options_extra(program, initial, live, &[], heap, backend, por, arms, tiered, None)
        .map(|(compiled, _)| compiled)
}

/// A large initial Cartesian product can finish most of the search before
/// the first frontier prompts tier-up. Count only consecutive, unconditional
/// split loops at the start of init. A guard, branch, or dependent domain
/// ends the estimate. Never evaluate an expression to choose a backend.
fn large_initial_product(code: &Code, init: &[Inst], store: &crate::store::Store) -> bool {
    const THRESHOLD: u64 = 65_536;
    let constant = |r| code.consts.iter().find_map(|&(reg, w)| (reg == r).then_some(w));
    let mut product = 1u64;
    for chunk in init.as_chunks::<3>().0 {
        let [source, Inst::IterNext { it, .. }, Inst::Split { it: split, .. }] = chunk else {
            break;
        };
        if it != split {
            break;
        }
        let size = match *source {
            Inst::IterStart { it: id, src } if id == *it => {
                let Some(word) = constant(src) else { break };
                if let Some((mask, _, _)) = word.small_set_parts() {
                    u64::from(mask.count_ones())
                } else {
                    store.words(word).len() as u64
                }
            }
            Inst::IterRange { it: id, lo, hi, inclusive } if id == *it => {
                let Some(low) = constant(lo).and_then(Word::as_small) else { break };
                let Some(high) = constant(hi).and_then(Word::as_small) else { break };
                (high - low + i64::from(inclusive)).max(0) as u64
            }
            Inst::IterSubsets { it: id, src } if id == *it => {
                let Some(word) = constant(src) else { break };
                let n = crate::rt::set_len(store, word);
                if n >= 64 { u64::MAX } else { 1u64 << n }
            }
            _ => break,
        };
        product = product.saturating_mul(size);
        if product >= THRESHOLD {
            return true;
        }
    }
    false
}

#[allow(clippy::too_many_arguments)]
fn compile_with_options_extra(
    program: &Program,
    initial: &[FnId],
    live: &[(FnId, usize, usize)],
    extra_fns: &[FnId],
    heap: &mut Heap,
    backend: Backend,
    por: bool,
    arms: bool,
    tiered: bool,
    trace_action: Option<ActionId>,
) -> R<(Compiled, Option<Param>)> {
    let model = &program.model;
    for def in &program.types {
        if matches!(def.kind, TypeDefKind::Abstract) {
            return Err(Error::new(format!(
                "type {} is unbound: bind `type {} = {{a, b}};` for `spock check`, or run \
                 `spock prove` / `spock check --symbolic`",
                def.name, def.name
            ))
            .at(def.span));
        }
    }
    for k in &program.consts {
        if k.value.is_none() {
            return Err(Error::new(format!(
                "constant {} is unbound: bind `const {} = ..;` for `spock check`, or run \
                 `spock prove` / `spock check --symbolic`",
                k.name, k.name
            ))
            .at(k.span));
        }
    }
    let mut c = Compiler::new(program, heap, backend);
    c.constants()?;
    c.hoist.ints = c.consts.iter().map(|w| w.as_small()).collect();
    c.hoist.set_lens = c
        .consts
        .iter()
        .enumerate()
        .map(|(i, &w)| {
            matches!(program.ty(program.consts[i].ty), Type::Set(_))
                .then(|| crate::rt::set_len(c.heap.store, w))
        })
        .collect();
    c.code.layout = Layout::new(program, c.heap, &c.consts);
    let types = TypeChecks::new(program, &c.code.layout, |bound| {
        int_of(c.heap.store, c.consts[bound.index()])
    });
    types.constants(program, c.heap.store, &c.consts)?;
    c.splits = true;
    let init_start = c.code.insts.len();
    let init = c.action_entry(model.init, false)?.entry;
    let init_end = c.code.insts.len();
    c.splits = false;
    // Compile subroutines only called by init before enabling arm recording.
    c.functions()?;
    c.arms = arms.then(HashMap::new);
    let next = c.action_entry(model.next, true)?.entry;
    let bound = trace_action.map(|id| c.action_entry(id, true)).transpose()?;
    // Compile subroutines called from `next` while arm recording is active, then turn it off
    // so invariants/predicates don't register arms.
    c.functions()?;
    c.arms = None;
    let mut por_candidates = Vec::new();
    if por {
        for plan in crate::por::plan(program) {
            let ample = c.step_entry(plan.owner, &plan.ample)?;
            let guard_disabled = match &plan.guard_disabled {
                Some(g) => Some(c.step_entry(plan.owner, g)?),
                None => None,
            };
            por_candidates.push(PorCandidate { ample, guard_disabled });
        }
    }
    let mut checks = |fns: &[FnId], srcs: &[Src]| -> R<Vec<Predicate>> {
        fns.iter()
            .map(|f| {
                let (entry, reads) = c.predicate(*f, srcs)?;
                Ok(Predicate { name: program.fns[f.index()].name.clone(), entry, reads })
            })
            .collect()
    };
    let assumptions = checks(&model.assumptions, &[])?;
    let mut inv_ids = model.invariants.clone();
    for &fid in &model.inductive {
        if !inv_ids.contains(&fid) {
            inv_ids.push(fid);
        }
    }
    let invariants = checks(&inv_ids, &[Src::Cur])?;
    let initial = checks(initial, &[Src::Cur])?;
    let constraints = checks(&model.constraints, &[Src::Cur])?;
    let step_constraints = checks(&model.step_constraints, &[Src::Cur, Src::Next])?;
    let extra = checks(extra_fns, &[Src::Cur])?;
    let step_properties = c.step_properties(&model.step_properties)?;
    let terminal = model
        .terminal
        .map(|f| {
            let (entry, reads) = c.predicate(f, &[Src::Cur])?;
            Ok(Predicate { name: program.fns[f.index()].name.clone(), entry, reads })
        })
        .transpose()?;
    let view = model
        .view
        .map(|f| {
            let (entry, reads) = c.predicate(f, &[Src::Cur])?;
            Ok(Predicate { name: program.fns[f.index()].name.clone(), entry, reads })
        })
        .transpose()?;
    let mut params = HashMap::new();
    for &(f, states, extra) in live {
        let param = c.parametric(f, &[Src::Cur, Src::Next][..states], extra)?;
        params.insert(f, param);
    }
    c.emit_vm_memo()?;
    c.functions()?;
    c.code.resolve();
    // Every entry the search, the checks and the liveness check run.
    let predicates = [&assumptions, &invariants, &initial, &constraints, &step_constraints, &extra];
    let entries = [init, next]
        .into_iter()
        .chain(
            por_candidates.iter().flat_map(|pc| std::iter::once(pc.ample).chain(pc.guard_disabled)),
        )
        .chain(predicates.into_iter().flatten().map(|p| p.entry))
        .chain(step_properties.iter().map(|p| p.entry))
        .chain(terminal.iter().map(|p| p.entry))
        .chain(view.iter().map(|p| p.entry))
        .chain(params.values().map(|p| p.entry))
        .chain(bound.iter().map(|p| p.entry))
        .map(|e| c.code.pos(e.at))
        .collect::<Vec<_>>();
    c.code.wants_native = c.backend == Backend::MachineCode
        && c.code.insts.len() <= MAX_NATIVE_INSTS
        && c.code.regs <= MAX_NATIVE_REGS
        && c.code.functions.len() <= MAX_NATIVE_FNS;
    let init_code = &c.code.insts[init_start..init_end];
    c.code.init_heavy = c.code.insts.len() <= 2_500
        && (init_code.iter().any(|i| matches!(i, Inst::IterMaps { .. }))
            || large_initial_product(&c.code, init_code, c.heap.store));
    c.code.native_entries = entries;
    if c.code.wants_native && !tiered {
        c.code.promote_native(c.heap.store)?;
    }
    let vars = c.code.layout.slots;
    let compiled = Compiled {
        code: std::sync::Arc::new(c.code),
        vars,
        init,
        next,
        assumptions,
        types,
        invariants,
        initial,
        step_properties,
        constraints,
        step_constraints,
        params,
        consts: std::mem::take(&mut c.consts),
        symmetry: None,
        view,
        deadlock: model.deadlock,
        terminal,
        por_candidates,
        extra,
    };
    Ok((compiled, bound))
}

/// Subroutines on the current state can read its slots directly. Calls on
/// ordinary state values still pass every parameter in a register.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Subroutine {
    function: FnId,
    current: bool,
}

/// An active action loop enclosing the step being compiled.
#[derive(Clone, Copy)]
struct LoopFrame {
    /// Iterator slot (`0..code.iters`) for `Inst::Cached`.
    it: u32,
    /// Loop exit label (`done`), jumped to by loop-invariant `require` breaks.
    done: Label,
}

struct Compiler<'p, 'h, 's> {
    p: &'p Program,
    heap: &'h mut Heap<'s>,
    code: Code,
    consts: Vec<Word>,
    /// Recursive functions with code, or code to come: their index in `code.functions`.
    fns: HashMap<Subroutine, u32>,
    pending: Vec<Subroutine>,
    type_values: HashMap<Ty, Word>,
    masks: HashMap<Vec<u32>, u32>,
    /// The register that holds each constant word, in `code.consts`.
    pool: HashMap<Word, Reg>,
    /// While compiling a predicate of one state: the fields of it the code reads.
    reads: Option<Fields>,
    /// The loops of the action being compiled that enclose the code being compiled, outside
    /// in: the iterator and exit label of each. A local the loop at level `n` binds has depth `n`.
    loops: Vec<LoopFrame>,
    hoist: Hoist<'p>,
    /// Each action's body with what can leave its loops moved out of them.
    bodies: Bodies,
    /// Where an error in the code emitted now is reported.
    span: Span,
    /// The actions being compiled, inside one another: to catch an action calling itself, and
    /// to name the action that emits each state.
    actions: Vec<Frame>,
    inlined: usize,
    /// Whether the code being compiled is `init`'s, whose choices are split among workers.
    splits: bool,
    /// What runs the code, its constants' too.
    backend: Backend,
    /// When compiling for `check_arms`: each arm's index in `Code::arms`. One arm per source
    /// location so an inlined function's decision is counted once.
    arms: Option<HashMap<crate::report::Arm, u32>>,
    /// True while evaluating a `const` declaration or compile-time constant fold.
    in_const: bool,
    /// True while compiling a `CallFn` subroutine body (`functions()`), where runtime call
    /// depth can be nonzero and folding a recursive callee would mask `MAX_DEPTH`.
    in_fn: bool,
    /// Cached compile-time evaluations of 0-arg pure functions (`None` = cannot fold / exceeded budget).
    const_fns: HashMap<FnId, Option<Word>>,
    /// VM-lifetime lazy memoization for costly 0-arg pure functions (`FnId -> (val, flag, thunk)`).
    vm_memo: HashMap<FnId, (Reg, Reg, Label)>,
    /// VM-lifetime thunks pending emission before `functions()`.
    vm_memo_pending: Vec<(FnId, Reg, Reg, Label)>,
    /// Functions currently being compiled as a `vm_memo` thunk (guards re-entrancy).
    vm_memo_active: std::collections::HashSet<FnId>,
    /// Per-entry lazy memoization for costly `self`-only methods (`FnId -> (cache_reg, thunk_lbl)`).
    cur_memo: Option<HashMap<FnId, (Reg, Label)>>,
    /// Thunks pending emission at the end of the current entry.
    cur_memo_pending: Vec<(FnId, Reg, Label)>,
    /// Functions currently being compiled as a `cur_memo` thunk (guards re-entrancy).
    cur_memo_active: std::collections::HashSet<FnId>,
    /// Locals bound by enclosing `Quant` loops, so `nest_unordered` never fuses a loop-invariant
    /// `SetOf` / helper call (which would defeat `hoist.rs` caching).
    active_quant_locals: Vec<LocalId>,
}

/// The bodies of the actions compiled, each with what can leave its loops moved out of it.
/// They're copies, as deep as their lets, `require`s and `else if`s, deeper than wasm's stack
/// holds their drop glue in some engines (RFD0011), so they're dropped in a loop, as the
/// program is (`spock_ir::drop_step`).
#[derive(Default)]
struct Bodies(HashMap<ActionId, Rc<Step>>);

impl Drop for Bodies {
    fn drop(&mut self) {
        for (_, body) in self.0.drain() {
            // The compiler holds no other copy of a body once it's done.
            if let Ok(body) = Rc::try_unwrap(body) {
                spock_ir::drop_step(body);
            }
        }
    }
}

impl<'p, 'h, 's> Compiler<'p, 'h, 's> {
    fn new(p: &'p Program, heap: &'h mut Heap<'s>, backend: Backend) -> Self {
        Compiler {
            p,
            heap,
            backend,
            code: Code::default(),
            consts: Vec::new(),
            fns: HashMap::new(),
            pending: Vec::new(),
            type_values: HashMap::new(),
            masks: HashMap::new(),
            pool: HashMap::new(),
            reads: None,
            loops: Vec::new(),
            hoist: Hoist::new(p),
            bodies: Bodies::default(),
            span: p.model.span,
            actions: Vec::new(),
            inlined: 0,
            splits: false,
            arms: None,
            in_const: false,
            in_fn: false,
            const_fns: HashMap::new(),
            vm_memo: HashMap::new(),
            vm_memo_pending: Vec::new(),
            vm_memo_active: std::collections::HashSet::new(),
            cur_memo: None,
            cur_memo_pending: Vec::new(),
            cur_memo_active: std::collections::HashSet::new(),
            active_quant_locals: Vec::new(),
        }
    }

    /// Marks arm `index` of the decision at `decision` taken, when arms are recorded.
    fn hit(&mut self, decision: Span, kind: crate::report::ArmKind, index: u32, of: u32) {
        let Some(arms) = &mut self.arms else { return };
        let arm = crate::report::Arm { decision, kind, index, of };
        let at = *arms.entry(arm).or_insert_with(|| {
            self.code.arms.push(arm);
            self.code.hits.push(std::sync::atomic::AtomicBool::new(false));
            self.code.arms.len() as u32 - 1
        });
        self.emit(Inst::Hit { arm: at });
    }

    fn error(&self, message: impl Into<String>) -> Error {
        Error::new(message).at(self.span)
    }

    fn emit(&mut self, inst: Inst) {
        self.code.insts.push(inst);
        self.code.spans.push(self.span);
    }

    fn reg(&mut self) -> Reg {
        self.code.regs += 1;
        self.code.regs - 1
    }

    fn label(&mut self) -> Label {
        self.code.labels.push(u32::MAX);
        Label(self.code.labels.len() as u32 - 1)
    }

    fn place(&mut self, label: Label) {
        self.code.labels[label.0 as usize] = self.code.insts.len() as u32;
    }

    /// A register that holds `w`, which no instruction may write.
    fn konst(&mut self, w: Word) -> Reg {
        if let Some(reg) = self.pool.get(&w) {
            return *reg;
        }
        let reg = self.reg();
        self.code.consts.push((reg, w));
        self.pool.insert(w, reg);
        reg
    }

    /// A register of its own set to `w` each time the code gets here, for code that writes
    /// it after.
    fn fresh(&mut self, w: Word) -> Reg {
        let dst = self.reg();
        self.emit(Inst::Const { dst, w });
        dst
    }

    /// Static collection representation domain for a collection of IR type `ty`.
    fn set_dom_of(&self, ty: Ty) -> SetDom {
        match self.p.ty(ty) {
            Type::Seq(_) | Type::Map(_, _) => SetDom::NeverBitset,
            Type::Set(elem) => self.elem_set_dom(*elem),
            _ => SetDom::Dynamic,
        }
    }

    /// Static set representation domain for `Set<elem>`.
    fn elem_set_dom(&self, elem: Ty) -> SetDom {
        match self.p.ty(elem) {
            Type::Int | Type::Nat | Type::Range { .. } => SetDom::MaybeInt,
            Type::Def(id) => {
                let ty = id.0;
                if ty >= (1 << 24) {
                    return SetDom::EmptyOnly;
                }
                match &self.p.def(*id).kind {
                    TypeDefKind::Atoms(atoms) => {
                        if atoms.len() <= 32 {
                            SetDom::AlwaysAtom(ty)
                        } else {
                            SetDom::MaybeAtom(ty)
                        }
                    }
                    TypeDefKind::Variant(ctors) => {
                        if ctors.iter().all(|c| c.fields.is_empty()) {
                            if ctors.len() <= 32 {
                                SetDom::AlwaysCtor(ty)
                            } else {
                                SetDom::MaybeCtor(ty)
                            }
                        } else if ctors.iter().any(|c| c.fields.is_empty()) {
                            // Mixed variant (e.g. `Option<T> = None | Some(T)`): sets containing
                            // only 0-payload constructors pack into `SmallCtorSet`, while sets
                            // containing payload constructors use heap `Tag::Set`.
                            SetDom::MaybeCtor(ty)
                        } else {
                            SetDom::EmptyOnly
                        }
                    }
                    TypeDefKind::Struct(_) => SetDom::EmptyOnly,
                    TypeDefKind::Abstract => SetDom::Dynamic,
                }
            }
            _ => SetDom::EmptyOnly,
        }
    }

    /// Whether `ty` is a `Set<T>` unconditionally represented as an unboxed bitset
    /// (`AlwaysAtom` or `AlwaysCtor`), where `|`, `&`, `-`, `<=`, `in` are 1-4 CPU instructions.
    fn is_always_bitset(&self, ty: Ty) -> bool {
        matches!(self.set_dom_of(ty), SetDom::AlwaysAtom(_) | SetDom::AlwaysCtor(_))
    }

    /// Whether `e` is a lazy/synthesized set expression whose direct evaluation would allocate
    /// or loop, even on an always-bitset element type.
    fn is_lazy_set_expr(&self, e: &Expr) -> bool {
        match &e.kind {
            ExprKind::SetOf { .. }
            | ExprKind::Builtin(
                Builtin::RangeSet
                | Builtin::RangeSetExcl
                | Builtin::Maps
                | Builtin::Subsets
                | Builtin::Elements
                | Builtin::UnionAll
                | Builtin::Keys,
                _,
            ) => true,
            ExprKind::Set(_) => !self.is_literal(e),
            ExprKind::Binary(BinOp::Union | BinOp::Intersect | BinOp::Diff, a, b) => {
                self.is_lazy_set_expr(a) || self.is_lazy_set_expr(b)
            }
            _ => false,
        }
    }

    /// Compile-time cardinality of a `RangeSet` / `RangeSetExcl` expression if both bounds are
    /// known constant integers.
    fn known_range_count(&self, e: &Expr) -> Option<u64> {
        let (inclusive, args) = match &e.kind {
            ExprKind::Builtin(Builtin::RangeSet, args) => (true, args),
            ExprKind::Builtin(Builtin::RangeSetExcl, args) => (false, args),
            _ => return None,
        };
        let lo = self.known_int(&args[0])?;
        let hi = self.known_int(&args[1])?;
        let n = i128::from(hi) - i128::from(lo) + i128::from(inclusive);
        if n <= 0 { Some(0) } else { u64::try_from(n).ok() }
    }

    /// Whether `e` is a `RangeSet`/`RangeSetExcl` whose bounds are statically known to fit
    /// within `MAX_ELEMENTS`.
    fn known_range_fits(&self, e: &Expr) -> bool {
        self.known_range_count(e).is_some_and(|n| n <= MAX_ELEMENTS as u64)
    }

    /// Exact cardinality of a finite type `ty`, if statically known without enumerating it.
    fn known_type_card(&self, ty: Ty, depth: usize) -> Option<u64> {
        if depth > 8 {
            return None;
        }
        match self.p.ty(ty) {
            Type::Bool => Some(2),
            Type::Range { lo, hi } => {
                let lo_w = *self.consts.get(lo.index())?;
                let hi_w = *self.consts.get(hi.index())?;
                let l = int_of(self.heap.store, lo_w);
                let h = int_of(self.heap.store, hi_w);
                let n = i128::from(h) - i128::from(l) + 1;
                if n <= 0 { Some(0) } else { u64::try_from(n).ok() }
            }
            Type::Def(id) => match &self.p.def(*id).kind {
                TypeDefKind::Atoms(atoms) => Some(atoms.len() as u64),
                TypeDefKind::Variant(ctors) => {
                    let mut total = 0u64;
                    for c in ctors {
                        let mut prod = 1u64;
                        for f in &c.fields {
                            prod = prod.checked_mul(self.known_type_card(f.ty, depth + 1)?)?;
                        }
                        total = total.checked_add(prod)?;
                    }
                    Some(total)
                }
                TypeDefKind::Struct(fields) => {
                    let mut prod = 1u64;
                    for f in fields {
                        prod = prod.checked_mul(self.known_type_card(f.ty, depth + 1)?)?;
                    }
                    Some(prod)
                }
                TypeDefKind::Abstract => None,
            },
            Type::Tuple(tys) => {
                let mut prod = 1u64;
                for t in tys {
                    prod = prod.checked_mul(self.known_type_card(*t, depth + 1)?)?;
                }
                Some(prod)
            }
            _ => None,
        }
    }

    /// Upper bound on the number of elements produced by `dom`, when statically known.
    fn known_domain_max_len(&self, dom: &Domain) -> Option<u64> {
        match dom {
            Domain::Type(ty) => self.known_type_card(*ty, 0),
            Domain::Set(e) => match &e.kind {
                ExprKind::Builtin(Builtin::RangeSet | Builtin::RangeSetExcl, _) => {
                    self.known_range_count(e)
                }
                ExprKind::Set(items) => Some(items.len() as u64),
                ExprKind::Const(id) => {
                    let w = *self.consts.get(id.index())?;
                    Some(crate::rt::set_len(self.heap.store, w) as u64)
                }
                _ => None,
            },
        }
    }

    /// Whether a `SetOf` over `binders` can never exceed `MAX_ELEMENTS` elements (preserving
    /// `tests/build_limit.rs` without materializing the set).
    fn setof_bounded(&self, binders: &[(LocalId, Domain)]) -> bool {
        match binders {
            [] => true,
            [(_, dom)] => {
                !is_streamed(dom)
                    || self.known_domain_max_len(dom).is_some_and(|n| n <= MAX_ELEMENTS as u64)
            }
            many => {
                let mut prod = 1u64;
                for (_, dom) in many {
                    let Some(n) = self.known_domain_max_len(dom) else {
                        return false;
                    };
                    let Some(next) = prod.checked_mul(n) else {
                        return false;
                    };
                    if next > MAX_ELEMENTS as u64 {
                        return false;
                    }
                    prod = next;
                }
                true
            }
        }
    }

    /// Whether a `Domain::Set(e)` expression cannot fail at runtime (including range build limits).
    fn range_or_expr_infallible(&mut self, e: &Expr) -> bool {
        match &e.kind {
            ExprKind::Builtin(Builtin::RangeSet | Builtin::RangeSetExcl, _) => {
                self.known_range_fits(e)
            }
            _ => !self.hoist.can_fail(e),
        }
    }

    /// Whether a `SetOf` cannot fail from build limits, domains, filter, or value expression.
    fn setof_infallible(
        &mut self,
        binders: &[(LocalId, Domain)],
        filter: Option<&Expr>,
        value: &Expr,
    ) -> bool {
        if !self.setof_bounded(binders) {
            return false;
        }
        for (_, dom) in binders {
            if let Domain::Set(ds) = dom
                && !self.range_or_expr_infallible(ds)
            {
                return false;
            }
        }
        if let Some(f) = filter
            && self.hoist.can_fail(f)
        {
            return false;
        }
        !self.hoist.can_fail(value)
    }

    /// Annotates the most recently emitted instruction with a non-`Dynamic` `SetDom` hint.
    fn hint_last(&mut self, dom: SetDom) {
        if dom != SetDom::Dynamic {
            let pc = self.code.insts.len() as u32 - 1;
            self.code.set_doms.insert(pc, dom);
        }
    }

    fn op1(&mut self, op: Op1, a: Reg) -> Reg {
        let dst = self.reg();
        self.emit(Inst::Op1 { op, dst, a });
        dst
    }

    fn op1_hint(&mut self, op: Op1, a: Reg, dom: SetDom) -> Reg {
        let dst = self.op1(op, a);
        self.hint_last(dom);
        dst
    }

    fn op2(&mut self, op: Op2, a: Reg, b: Reg) -> Reg {
        let dst = self.reg();
        self.emit(Inst::Op2 { op, dst, a, b });
        dst
    }

    fn op2_hint(&mut self, op: Op2, a: Reg, b: Reg, dom: SetDom) -> Reg {
        let dst = self.op2(op, a, b);
        self.hint_last(dom);
        dst
    }

    fn fail(&mut self, message: &str) {
        self.code.messages.push(crate::code::Failure::Message(message.to_string()));
        let message = self.code.messages.len() as u32 - 1;
        self.emit(Inst::Fail { message });
    }

    fn mask(&mut self, vars: Vec<u32>) -> u32 {
        if let Some(m) = self.masks.get(&vars) {
            return *m;
        }
        self.code.masks.push(vars.clone());
        let m = self.code.masks.len() as u32 - 1;
        self.masks.insert(vars, m);
        m
    }

    fn check_size(&self) -> R<()> {
        if self.code.insts.len() > MAX_INSTS {
            return Err(
                self.error(format!("the model compiles to more than {MAX_INSTS} instructions"))
            );
        }
        Ok(())
    }

    fn bound(&self, scope: &Scope, id: LocalId) -> R<Bind> {
        scope.locals[id.index()].ok_or_else(|| self.error(format!("local {} isn't bound", id.0)))
    }

    // Entries.

    /// Runs each constant, in order, and keeps its value.
    fn constants(&mut self) -> R<()> {
        let p = self.p;
        self.in_const = true;
        for k in &p.consts {
            let main = std::mem::take(&mut self.code);
            let fns = std::mem::take(&mut self.fns);
            let pending = std::mem::take(&mut self.pending);
            let pool = std::mem::take(&mut self.pool);
            self.span = k.span;
            let at = self.label();
            self.place(at);
            let mut scope = Scope::new(k.locals.len());
            let Some(value) = &k.value else {
                self.in_const = false;
                return Err(Error::new(format!("constant {} is unbound", k.name)).at(k.span));
            };
            let result = self.expr(value, &mut scope)?;
            self.emit(Inst::Ret);
            self.functions()?;
            self.code.resolve();
            let code = std::mem::replace(&mut self.code, main);
            self.fns = fns;
            self.pending = pending;
            self.pool = pool;
            // Constants run once: always evaluate on Tier 0 VM to avoid per-const JIT compile cost.
            let mut vm = Vm::new(&code, 0);
            vm.run(self.heap, &Entry { at, result }, &[], &mut |_, _, _| Ok(true))
                .map_err(|e| e.context(&format!("the constant {}", k.name)))?;
            self.consts.push(vm.regs[result as usize]);
        }
        self.in_const = false;
        Ok(())
    }

    /// Evaluates a closed, side-effect-free expression once at compile time on a bounded VM.
    /// Returns `None` if evaluation fails or exceeds the step budget (preserving runtime error semantics).
    fn eval_const_expr(&mut self, e: &Expr, locals_len: usize) -> Option<Word> {
        if self.in_const || self.arms.is_some() {
            return None;
        }
        let main = std::mem::take(&mut self.code);
        let fns = std::mem::take(&mut self.fns);
        let pending = std::mem::take(&mut self.pending);
        let pool = std::mem::take(&mut self.pool);
        let loops = std::mem::take(&mut self.loops);
        let reads = self.reads.take();
        let splits = std::mem::replace(&mut self.splits, false);
        let inlined = std::mem::replace(&mut self.inlined, 0);
        let in_fn = std::mem::replace(&mut self.in_fn, false);
        let saved_span = self.span;
        self.in_const = true;

        self.span = e.span;
        let at = self.label();
        self.place(at);
        let mut scope = Scope::new(locals_len);
        let compiled = self.expr(e, &mut scope).and_then(|result| {
            self.emit(Inst::Ret);
            self.functions()?;
            self.code.resolve();
            Ok(result)
        });
        let code = std::mem::replace(&mut self.code, main);
        self.fns = fns;
        self.pending = pending;
        self.pool = pool;
        self.loops = loops;
        self.reads = reads;
        self.splits = splits;
        self.inlined = inlined;
        self.in_fn = in_fn;
        self.span = saved_span;
        self.in_const = false;

        let result = compiled.ok()?;
        let mut vm = Vm::new(&code, 0);
        vm.run_bounded(self.heap, &Entry { at, result }, 2_000_000).ok()?;
        Some(vm.regs[result as usize])
    }

    fn is_closed_const_root(&self, e: &Expr) -> bool {
        let mut bound = std::collections::HashSet::new();
        let mut seen_fns = std::collections::HashSet::new();
        self.is_closed_const(e, &mut bound, &mut seen_fns, 0)
    }

    fn is_closed_const(
        &self,
        e: &Expr,
        bound: &mut std::collections::HashSet<LocalId>,
        seen_fns: &mut std::collections::HashSet<FnId>,
        depth: usize,
    ) -> bool {
        if depth > 24 {
            return false;
        }
        match &e.kind {
            ExprKind::Bool(_)
            | ExprKind::Int(_)
            | ExprKind::BitVec(_)
            | ExprKind::Float(_)
            | ExprKind::Rational(_)
            | ExprKind::Char(_)
            | ExprKind::Str(_)
            | ExprKind::Atom(..) => true,
            ExprKind::Const(id) => id.index() < self.consts.len(),
            ExprKind::Local(l) => bound.contains(l),
            ExprKind::Enabled(..) => false,
            ExprKind::Field(a, _) | ExprKind::Component(a, _) | ExprKind::Unary(_, a) => {
                self.is_closed_const(a, bound, seen_fns, depth + 1)
            }
            ExprKind::Index(a, b) | ExprKind::Binary(_, a, b) => {
                self.is_closed_const(a, bound, seen_fns, depth + 1)
                    && self.is_closed_const(b, bound, seen_fns, depth + 1)
            }
            ExprKind::Struct(_, items)
            | ExprKind::Tuple(items)
            | ExprKind::Ctor(_, _, items)
            | ExprKind::Set(items)
            | ExprKind::Seq(items) => {
                items.iter().all(|x| self.is_closed_const(x, bound, seen_fns, depth + 1))
            }
            ExprKind::Map(pairs) => pairs.iter().all(|(k, v)| {
                self.is_closed_const(k, bound, seen_fns, depth + 1)
                    && self.is_closed_const(v, bound, seen_fns, depth + 1)
            }),
            ExprKind::Builtin(b, args) => {
                // Never eagerly materialize potentially huge maps or ranges > FOLD_MAX.
                // `Builtin::Subsets` is allowed because `eval_const_expr` enforces both
                // `MAX_SUBSETS_OF` and the bounded VM step limit.
                if matches!(b, Builtin::Maps) {
                    return false;
                }
                if matches!(b, Builtin::RangeSet | Builtin::RangeSetExcl) {
                    match (self.known_int(&args[0]), self.known_int(&args[1])) {
                        (Some(lo), Some(hi)) if hi < lo || hi.abs_diff(lo) <= FOLD_MAX as u64 => {}
                        _ => return false,
                    }
                }
                args.iter().all(|x| self.is_closed_const(x, bound, seen_fns, depth + 1))
            }
            ExprKind::Update { base, updates } => {
                self.is_closed_const(base, bound, seen_fns, depth + 1)
                    && updates.iter().all(|(path, val)| {
                        path.iter().all(|step| match step {
                            PathStep::Field(_) | PathStep::Component(_) => true,
                            PathStep::Index(k) => {
                                self.is_closed_const(k, bound, seen_fns, depth + 1)
                            }
                        }) && self.is_closed_const(val, bound, seen_fns, depth + 1)
                    })
            }
            ExprKind::If { cond, then, otherwise } => {
                self.is_closed_const(cond, bound, seen_fns, depth + 1)
                    && self.is_closed_const(then, bound, seen_fns, depth + 1)
                    && self.is_closed_const(otherwise, bound, seen_fns, depth + 1)
            }
            ExprKind::Let { local, value, body } => {
                if !self.is_closed_const(value, bound, seen_fns, depth + 1) {
                    return false;
                }
                let added = bound.insert(*local);
                let ok = self.is_closed_const(body, bound, seen_fns, depth + 1);
                if added {
                    bound.remove(local);
                }
                ok
            }
            ExprKind::Match { scrutinee, arms } => {
                if !self.is_closed_const(scrutinee, bound, seen_fns, depth + 1) {
                    return false;
                }
                for (pat, body) in arms {
                    let mut added = Vec::new();
                    collect_pattern_locals(pat, &mut added);
                    let mut newly = Vec::new();
                    for l in added {
                        if bound.insert(l) {
                            newly.push(l);
                        }
                    }
                    let ok = self.is_closed_const(body, bound, seen_fns, depth + 1);
                    for l in newly {
                        bound.remove(&l);
                    }
                    if !ok {
                        return false;
                    }
                }
                true
            }
            ExprKind::Quant { binders, body, .. } => {
                let mut newly = Vec::new();
                for (l, dom) in binders {
                    if let Domain::Set(s) = dom
                        && !self.is_closed_const(s, bound, seen_fns, depth + 1)
                    {
                        for x in newly {
                            bound.remove(&x);
                        }
                        return false;
                    }
                    if bound.insert(*l) {
                        newly.push(*l);
                    }
                }
                let ok = self.is_closed_const(body, bound, seen_fns, depth + 1);
                for x in newly {
                    bound.remove(&x);
                }
                ok
            }
            ExprKind::Choose { local, domain, body }
            | ExprKind::MapOf { local, domain, value: body } => {
                if let Domain::Set(s) = domain.as_ref()
                    && !self.is_closed_const(s, bound, seen_fns, depth + 1)
                {
                    return false;
                }
                let added = bound.insert(*local);
                let ok = self.is_closed_const(body, bound, seen_fns, depth + 1);
                if added {
                    bound.remove(local);
                }
                ok
            }
            ExprKind::SetOf { binders, filter, value } => {
                let mut newly = Vec::new();
                for (l, dom) in binders {
                    if let Domain::Set(s) = dom
                        && !self.is_closed_const(s, bound, seen_fns, depth + 1)
                    {
                        for x in newly {
                            bound.remove(&x);
                        }
                        return false;
                    }
                    if bound.insert(*l) {
                        newly.push(*l);
                    }
                }
                let ok = filter
                    .as_ref()
                    .is_none_or(|f| self.is_closed_const(f, bound, seen_fns, depth + 1))
                    && self.is_closed_const(value, bound, seen_fns, depth + 1);
                for x in newly {
                    bound.remove(&x);
                }
                ok
            }
            ExprKind::Call(f, args) => {
                if !args.iter().all(|a| self.is_closed_const(a, bound, seen_fns, depth + 1)) {
                    return false;
                }
                if !seen_fns.insert(*f) {
                    // Recursive call: body only uses its params & constants if already being verified.
                    return true;
                }
                let func = &self.p.fns[f.index()];
                let mut fn_bound: std::collections::HashSet<LocalId> =
                    (0..args.len() as u32).map(LocalId).collect();
                let ok = self.is_closed_const(&func.body, &mut fn_bound, seen_fns, depth + 1);
                seen_fns.remove(f);
                ok
            }
        }
    }

    /// Emits all pending VM-lifetime 0-arg memoization thunks. Each thunk writes its result
    /// and sets its flag register to `Word::TRUE` only after evaluation succeeds, so runtime
    /// errors remain lazy and uncached while successful values are computed once per VM.
    /// This assumes closed 0-arg functions are pure/deterministic (no state or side effects);
    /// the Lean `vm_memo_sound` model states the same assumption and covers the value result
    /// and error occurrence, not error identity.
    fn emit_vm_memo(&mut self) -> R<()> {
        if self.vm_memo_pending.is_empty() {
            return Ok(());
        }
        let saved_span = self.span;
        let saved_cur_memo = self.cur_memo.take();
        let saved_reads = self.reads.take();
        let saved_splits = std::mem::replace(&mut self.splits, false);
        while let Some((f, val_reg, flag_reg, thunk_lbl)) = self.vm_memo_pending.pop() {
            let func = &self.p.fns[f.index()];
            self.span = func.span;
            self.place(thunk_lbl);
            let mut sub = Scope::new(func.locals.len());
            self.vm_memo_active.insert(f);
            let res = self.expr(&func.body, &mut sub);
            self.vm_memo_active.remove(&f);
            let val = match res {
                Ok(v) => v,
                Err(e) => {
                    self.span = saved_span;
                    self.cur_memo = saved_cur_memo;
                    self.reads = saved_reads;
                    self.splits = saved_splits;
                    return Err(e);
                }
            };
            self.emit(Inst::Move { dst: val_reg, src: val });
            self.emit(Inst::Const { dst: flag_reg, w: Word::TRUE });
            self.emit(Inst::Ret);
            self.check_size()?;
        }
        self.span = saved_span;
        self.cur_memo = saved_cur_memo;
        self.reads = saved_reads;
        self.splits = saved_splits;
        Ok(())
    }

    /// Begins per-entry lazy memoization of costly `self`-only pure functions.
    /// Returns `(init_lbl, body_lbl)` to be finalized by [`Self::end_cur_memo`].
    fn begin_cur_memo(&mut self) -> Option<(Label, Label)> {
        if self.arms.is_some() || self.in_const {
            return None;
        }
        let init_lbl = self.label();
        let body_lbl = self.label();
        self.emit(Inst::Jump { to: init_lbl });
        self.place(body_lbl);
        self.cur_memo = Some(HashMap::new());
        self.cur_memo_pending.clear();
        Some((init_lbl, body_lbl))
    }

    /// Emits all pending `cur_memo` thunks and the `init_lbl` register-reset stub.
    fn end_cur_memo(&mut self, labels: Option<(Label, Label)>) -> R<()> {
        let Some((init_lbl, body_lbl)) = labels else {
            return Ok(());
        };
        let saved_span = self.span;
        while let Some((f, cache_reg, thunk_lbl)) = self.cur_memo_pending.pop() {
            let func = &self.p.fns[f.index()];
            self.span = func.span;
            self.place(thunk_lbl);
            let mut sub = Scope::new(func.locals.len());
            if func.params == 1 {
                sub.set(LocalId(0), Bind::State(Src::Cur));
            }
            self.cur_memo_active.insert(f);
            let val = self.expr(&func.body, &mut sub)?;
            self.cur_memo_active.remove(&f);
            self.emit(Inst::Move { dst: cache_reg, src: val });
            self.emit(Inst::Ret);
        }
        self.span = saved_span;
        let memo = self.cur_memo.take().unwrap_or_default();
        self.place(init_lbl);
        let mut regs: Vec<Reg> = memo.values().map(|&(r, _)| r).collect();
        regs.sort_unstable();
        for r in regs {
            self.emit(Inst::Const { dst: r, w: Word::ABSENT });
        }
        self.emit(Inst::Jump { to: body_lbl });
        Ok(())
    }

    fn action_entry(&mut self, id: ActionId, has_self: bool) -> R<Param> {
        let p = self.p;
        let a = &p.actions[id.index()];
        self.span = a.span;
        let at = self.label();
        self.place(at);
        let memo = if has_self { self.begin_cur_memo() } else { None };
        let mut scope = Scope::new(a.locals.len());
        if has_self {
            scope.set_at(LocalId(0), Bind::State(Src::Cur), 0);
        }
        // init and next have no extra parameters. A direct trace call takes its
        // remaining arguments in registers, as a parametric predicate does.
        let mut params = Vec::new();
        for i in u32::from(has_self)..a.params {
            let reg = self.reg();
            scope.set_at(LocalId(i), Bind::Reg(reg), 0);
            params.push(reg);
        }
        let args = params.iter().copied().map(Bind::Reg).collect();
        self.actions.push(Frame { action: id, args, names: true });
        self.action_body(id, &mut scope, Yield::Emit, 0)?;
        self.actions.pop();
        self.emit(Inst::Ret);
        self.end_cur_memo(memo)?;
        self.check_size()?;
        Ok(Param { entry: Entry { at, result: 0 }, params })
    }

    /// Compiles a standalone sub-step of `owner` (used for POR ample-set candidates).
    fn step_entry(&mut self, owner: ActionId, body: &Step) -> R<Entry> {
        let a = &self.p.actions[owner.index()];
        self.span = a.span;
        let at = self.label();
        self.place(at);
        let memo = self.begin_cur_memo();
        let mut scope = Scope::new(a.locals.len());
        scope.set_at(LocalId(0), Bind::State(Src::Cur), 0);
        self.actions.push(Frame { action: owner, args: Vec::new(), names: true });
        self.step(body, &mut scope, Yield::Emit, 0)?;
        self.actions.pop();
        self.emit(Inst::Ret);
        self.end_cur_memo(memo)?;
        self.check_size()?;
        Ok(Entry { at, result: 0 })
    }

    /// Compile a short-circuiting conjunction so each changing edge needs only one copy
    /// of the successor, one VM entry and one set of lazy current-state memo registers.
    fn step_properties(&mut self, fns: &[FnId]) -> R<Option<StepProperties>> {
        if fns.is_empty() {
            return Ok(None);
        }
        let p = self.p;
        let names = fns.iter().map(|f| p.fns[f.index()].name.clone()).collect();
        if let [f] = fns {
            let (entry, _) = self.predicate(*f, &[Src::Cur, Src::Next])?;
            return Ok(Some(StepProperties { entry, names, index: None }));
        }
        let at = self.label();
        self.place(at);
        let memo = self.begin_cur_memo();
        let done = self.label();
        let index = self.reg();
        let result = self.reg();
        for (i, f) in fns.iter().enumerate() {
            let func = &p.fns[f.index()];
            self.span = func.span;
            // Set before evaluation so a runtime error also names the right property.
            self.emit(Inst::Const { dst: index, w: Word::int(i as i32) });
            let mut scope = Scope::new(func.locals.len());
            scope.set(LocalId(0), Bind::State(Src::Cur));
            scope.set(LocalId(1), Bind::State(Src::Next));
            let src = self.expr(&func.body, &mut scope)?;
            self.emit(Inst::Move { dst: result, src });
            if i + 1 < fns.len() {
                self.emit(Inst::Test { cond: result, when: false, to: done });
            }
            self.check_size()?;
        }
        self.place(done);
        self.emit(Inst::Ret);
        self.end_cur_memo(memo)?;
        self.check_size()?;
        Ok(Some(StepProperties { entry: Entry { at, result }, names, index: Some(index) }))
    }

    /// A check on the state, or on a step: `self`, and `next`, read the fields of `srcs`.
    /// A predicate's code, and the fields of the state it reads: all of them for one on a
    /// step.
    fn predicate(&mut self, f: FnId, srcs: &[Src]) -> R<(Entry, Fields)> {
        let p = self.p;
        let func = &p.fns[f.index()];
        self.span = func.span;
        let at = self.label();
        self.place(at);
        let memo = self.begin_cur_memo();
        let mut scope = Scope::new(func.locals.len());
        for (i, src) in srcs.iter().enumerate() {
            scope.set(LocalId(i as u32), Bind::State(*src));
        }
        self.reads = (srcs == [Src::Cur]).then_some(Fields::NONE);
        let result = self.expr(&func.body, &mut scope)?;
        self.emit(Inst::Ret);
        self.end_cur_memo(memo)?;
        let reads = self.reads.take().unwrap_or(Fields::ALL);
        self.check_size()?;
        Ok((Entry { at, result }, reads))
    }

    /// Compiles `f`, whose first locals are the states `srcs` and whose next `extra` are
    /// arguments, for the liveness check to run with any arguments (RFD0006).
    fn parametric(&mut self, f: FnId, srcs: &[Src], extra: usize) -> R<Param> {
        let p = self.p;
        let func = &p.fns[f.index()];
        self.span = func.span;
        let at = self.label();
        self.place(at);
        let mut scope = Scope::new(func.locals.len());
        for (i, src) in srcs.iter().enumerate() {
            scope.set(LocalId(i as u32), Bind::State(*src));
        }
        let params: Vec<Reg> = (0..extra)
            .map(|i| {
                let r = self.reg();
                scope.set(LocalId((srcs.len() + i) as u32), Bind::Reg(r));
                r
            })
            .collect();
        self.reads = None;
        let result = self.expr(&func.body, &mut scope)?;
        self.emit(Inst::Ret);
        self.check_size()?;
        Ok(Param { entry: Entry { at, result }, params })
    }

    /// Notes that the code reads field `i` of the state `src`, for the predicate being
    /// compiled. Every read of a state goes through here: a field loaded or built whole, or
    /// a key of a map field read from its slots.
    fn read(&mut self, src: Src, i: u32) {
        if let (Src::Cur, Some(reads)) = (src, &mut self.reads) {
            reads.0 |= Fields::of(i as usize).0;
        }
    }

    /// Compiles the subroutine functions called so far (recursive, or past `MAX_INLINED`),
    /// each into registers of its own.
    /// Returns true if `root` is recursive or transitively calls any recursive function.
    fn reaches_recursive(&self, root: FnId) -> bool {
        let mut seen = std::collections::HashSet::new();
        let mut fn_stack = vec![root];
        while let Some(fid) = fn_stack.pop() {
            if !seen.insert(fid) {
                continue;
            }
            let func = &self.p.fns[fid.index()];
            if func.recursive {
                return true;
            }
            func.body.visit(&mut |e| {
                if let ExprKind::Call(callee, _) = &e.kind {
                    fn_stack.push(*callee);
                }
            });
        }
        false
    }

    fn functions(&mut self) -> R<()> {
        let p = self.p;
        let prev_in_fn = std::mem::replace(&mut self.in_fn, true);
        while let Some(f) = self.pending.pop() {
            let func = &p.fns[f.function.index()];
            let index = self.fns[&f] as usize;
            let (regs, iters, builders) = (self.code.regs, self.code.iters, self.code.builders);
            let mut scope = Scope::new(func.locals.len());
            if f.current {
                scope.set(LocalId(0), Bind::State(Src::Cur));
            }
            let params: Vec<Reg> = (u32::from(f.current)..func.params)
                .map(|i| {
                    let r = self.reg();
                    scope.set(LocalId(i), Bind::Reg(r));
                    r
                })
                .collect();
            self.span = func.span;
            let at = self.code.functions[index].at;
            self.place(at);
            let result = match self.expr(&func.body, &mut scope) {
                Ok(r) => r,
                Err(e) => {
                    self.in_fn = prev_in_fn;
                    return Err(e);
                }
            };
            self.emit(Inst::RetFn { src: result });
            if let Err(e) = self.check_size() {
                self.in_fn = prev_in_fn;
                return Err(e);
            }
            let code = &mut self.code;
            code.functions[index] = FnCode {
                at,
                params,
                regs: (regs, code.regs),
                iters: (iters, code.iters),
                builders: (builders, code.builders),
            };
        }
        self.in_fn = prev_in_fn;
        Ok(())
    }

    // Steps.

    /// `s`. Lets, `require`s and `else if`s nest each in the last, as deep as a spec writes
    /// them, deeper than wasm's stack holds in some engines (RFD0011), so down a chain of them
    /// in a loop, to the code the recursion would emit. A `require` is an `if` whose `else`
    /// stops, and the chain goes on in its `then`; after an `else if`, in its `else`. The
    /// labels after the `if`s are placed at the chain's end, the last `if`'s first.
    ///
    /// `floor` is the lowest index in `self.loops` that an invariant `require` may break out
    /// of: raised to `self.loops.len()` across multi-way branches, non-tail `Bind`, `enabled()`,
    /// and split loops, and raised to `min(depth, loops.len())` after any fallible straight-line
    /// step.
    fn step(&mut self, s: &Step, scope: &mut Scope, y: Yield, mut floor: usize) -> R<()> {
        let mut labels = Vec::new();
        let mut s = s;
        loop {
            // Pre-commit `enabled()` slicing: under `Yield::Flag` (enabledness / fairness /
            // guard coverage), once we reach a step proved total (cannot stop) and error-free,
            // it is guaranteed to yield a successor without executing its post-commit body.
            // Arm coverage still needs to observe decisions in that suffix.
            if let Yield::Flag { reg, mark, done, test: None } = y
                && self.arms.is_none()
                && self.p.step_is_total(s)
                && !self.hoist.step_can_fail(s)
            {
                self.emit(Inst::Const { dst: reg, w: Word::TRUE });
                self.emit(Inst::StackReset { src: mark });
                self.emit(Inst::Jump { to: done });
                break;
            }
            match s {
                Step::Let { local, value, then } => {
                    let depth = scope.depth(value);
                    let bind = if self.state_of(value, scope).is_some()
                        || self.state_field_of(value, scope).is_some()
                    {
                        self.bind_value(value, scope)?
                    } else {
                        match self.cache_level(value, depth) {
                            Some(level) => Bind::Reg(self.cached(value, scope, level)?),
                            None => self.bind_value(value, scope)?,
                        }
                    };
                    if self.hoist.can_fail(value) {
                        floor = floor.max((depth as usize).min(self.loops.len()));
                    }
                    scope.set_at(*local, bind, depth);
                    s = then;
                }
                Step::If { cond, then, otherwise } => {
                    let cond_depth = scope.depth(cond);
                    let c = match self.cache_level(cond, cond_depth) {
                        Some(level) => self.cached(cond, scope, level)?,
                        None => self.expr(cond, scope)?,
                    };
                    if matches!(**otherwise, Step::Stop) {
                        let depth = cond_depth as usize;
                        if !self.splits
                            && self.arms.is_none()
                            && depth < self.loops.len()
                            && floor < self.loops.len()
                        {
                            let target = self.loops[depth.max(floor)].done;
                            self.emit(Inst::Test { cond: c, when: false, to: target });
                        } else {
                            let (other, end) = (self.label(), self.label());
                            self.emit(Inst::Test { cond: c, when: false, to: other });
                            labels.extend([end, other]);
                        }
                        if self.hoist.can_fail(cond) {
                            floor = floor.max(depth.min(self.loops.len()));
                        }
                        s = then;
                    } else {
                        let (other, end) = (self.label(), self.label());
                        self.emit(Inst::Test { cond: c, when: false, to: other });
                        floor = self.loops.len();
                        self.hit(cond.span, crate::report::ArmKind::If, 0, 2);
                        self.step(then, scope, y, floor)?;
                        self.emit(Inst::Jump { to: end });
                        self.place(other);
                        self.hit(cond.span, crate::report::ArmKind::If, 1, 2);
                        labels.push(end);
                        s = otherwise;
                    }
                }
                _ => {
                    self.step_one(s, scope, y, floor)?;
                    break;
                }
            }
        }
        for label in labels.into_iter().rev() {
            self.place(label);
        }
        Ok(())
    }

    /// `s`, but for a `let` or an `if`, which [`Compiler::step`] takes.
    fn step_one(&mut self, s: &Step, scope: &mut Scope, y: Yield, floor: usize) -> R<()> {
        match s {
            Step::Let { .. } | Step::If { .. } => unreachable!("`step` takes lets and ifs"),
            Step::Yield(e) => self.yield_state(e, scope, y),
            Step::Stop => Ok(()),
            Step::OneOf { local, domain, then } => {
                let domain_fails = matches!(domain, Domain::Set(e) if self.hoist.can_fail(e));
                if self.arms.is_none()
                    && let Some(base) = self.subset_domain_base(domain)
                    && let Some((guards, rest)) =
                        self.extract_subset_guards_step(*local, then, self.splits)
                {
                    let split = self.splits.then(|| self.has_choice(&rest));
                    let guards_fail = guards.iter().any(|g| match g {
                        SubsetGuard::Upper(e)
                        | SubsetGuard::Lower(e)
                        | SubsetGuard::Member(e)
                        | SubsetGuard::NotMember(e)
                        | SubsetGuard::Card(_, e) => self.hoist.can_fail(e),
                        SubsetGuard::NonEmpty | SubsetGuard::Empty => false,
                    });
                    return self.each_bind_subsets_narrowed(
                        base,
                        &guards,
                        scope,
                        split,
                        |c, scope, elem, it, done| {
                            let inner_floor = if c.splits || domain_fails || guards_fail {
                                c.loops.len()
                            } else {
                                floor
                            };
                            c.loops.push(LoopFrame { it, done });
                            scope.set_at(*local, Bind::Reg(elem), c.loops.len() as u32);
                            let inner_floor = if c.splits { c.loops.len() } else { inner_floor };
                            let res = c.step(&rest, scope, y, inner_floor);
                            c.loops.pop();
                            res
                        },
                    );
                }
                if self.arms.is_none()
                    && let Some((keys_expr, vals_expr, maps_span)) = maps_domain_args(domain)
                    && let Some((guards, rest)) =
                        self.extract_map_guards_step(*local, keys_expr, then)
                {
                    let split = self.splits.then(|| self.has_choice(&rest));
                    let defer_map = matches!(y, Yield::Emit)
                        && only_stored_in_slotted_fields(&rest, *local, &self.code.layout);
                    let guards_fail = guards.iter().any(|g| match g {
                        MapGuard::PointEq(..)
                        | MapGuard::PointNe(..)
                        | MapGuard::PointIn(..)
                        | MapGuard::PointNotIn(..) => true,
                        MapGuard::UniformEq(e)
                        | MapGuard::UniformNe(e)
                        | MapGuard::UniformIn(e)
                        | MapGuard::UniformNotIn(e) => self.hoist.can_fail(e),
                        MapGuard::UniformPred(_, e) | MapGuard::PerKeyPred(_, _, e) => {
                            self.hoist.can_fail(e)
                        }
                    });
                    return self.each_bind_maps_narrowed(
                        keys_expr,
                        vals_expr,
                        maps_span,
                        &guards,
                        scope,
                        split,
                        defer_map,
                        |c, scope, bind, it, done| {
                            let inner_floor = if c.splits || domain_fails || guards_fail {
                                c.loops.len()
                            } else {
                                floor
                            };
                            c.loops.push(LoopFrame { it, done });
                            let inner_floor = if c.splits { c.loops.len() } else { inner_floor };
                            scope.set_at(*local, bind, c.loops.len() as u32);
                            let res = c.step(&rest, scope, y, inner_floor);
                            c.loops.pop();
                            res
                        },
                    );
                }
                let split = self.splits.then(|| self.has_choice(then));
                let defer_map = matches!(y, Yield::Emit)
                    && matches!(domain, Domain::Set(s) if matches!(s.kind, ExprKind::Builtin(Builtin::Maps, _)))
                    && only_stored_in_slotted_fields(then, *local, &self.code.layout);
                self.each_bind(domain, scope, split, defer_map, |c, scope, bind, it, done| {
                    let inner_floor = if domain_fails { c.loops.len() } else { floor };
                    c.loops.push(LoopFrame { it, done });
                    let inner_floor = if c.splits { c.loops.len() } else { inner_floor };
                    scope.set_at(*local, bind, c.loops.len() as u32);
                    let res = c.step(then, scope, y, inner_floor);
                    c.loops.pop();
                    res
                })
            }
            Step::Random { local, domain, outcome } => {
                self.each_bind(domain, scope, None, false, |c, scope, bind, it, done| {
                    let Bind::Reg(elem) = bind else {
                        unreachable!("non-deferred each binds a register");
                    };
                    c.loops.push(LoopFrame { it, done });
                    scope.set_at(*local, Bind::Reg(elem), c.loops.len() as u32);
                    // The loop body is compiled once and allocates one Emitted.site.
                    // Replay uses this site for the arm, not the enclosing action ID.
                    let res = c.yield_state(outcome, scope, y);
                    c.loops.pop();
                    res
                })
            }
            Step::Any(branches) => {
                // A successor search tries each branch in order. Reuse the
                // immutable reads before the first jump of an earlier branch,
                // even if its guard failed. Never carry them past this choice.
                let outer = scope.projections.len();
                let branch_floor = if branches.len() > 1 { self.loops.len() } else { floor };
                for b in branches {
                    let start = self.code.insts.len();
                    self.step(b, scope, y, branch_floor)?;
                    if matches!(y, Yield::Emit) && !self.splits && self.arms.is_none() {
                        scope.remember_prefix(&self.code.insts[start..]);
                    }
                }
                scope.projections.truncate(outer);
                Ok(())
            }
            Step::Match { scrutinee, arms } => {
                let v = self.expr(scrutinee, scope)?;
                let end = self.label();
                let of = arms.len() as u32;
                let arm_floor = self.loops.len();
                for (i, (pattern, arm)) in arms.iter().enumerate() {
                    let next = self.label();
                    self.pattern(pattern, v, scrutinee.ty, scope, next)?;
                    self.hit(scrutinee.span, crate::report::ArmKind::Match, i as u32, of);
                    self.step(arm, scope, y, arm_floor)?;
                    self.emit(Inst::Jump { to: end });
                    self.place(next);
                }
                let saved = std::mem::replace(&mut self.span, scrutinee.span);
                self.fail("no arm of the match matched");
                self.span = saved;
                self.place(end);
                Ok(())
            }
            Step::Bind { local, action, args, then } => {
                self.bind_action(*local, *action, args, then, scope, y, floor)
            }
        }
    }

    /// Keep the original body for arm coverage. Hoisting a decision out of an
    /// empty loop would count a hit for a branch that never ran.
    fn action_body(&mut self, id: ActionId, scope: &mut Scope, y: Yield, floor: usize) -> R<()> {
        let original = &self.p.actions[id.index()].body;
        if self.arms.is_some() {
            return self.step(original, scope, y, floor);
        }
        let body =
            self.bodies.0.entry(id).or_insert_with(|| Rc::new(self.hoist.step(original))).clone();
        self.step(&body, scope, y, floor)
    }

    /// Whether `e` is non-literal and expensive enough to memoize.
    fn costly(&self, e: &Expr) -> bool {
        !self.is_literal(e) && is_costly(e)
    }

    /// The loop that `e`, of depth `depth`, is computed once in each time it starts, if it is
    /// worth it: the outermost loop around the code whose iterations don't change `e`.
    fn cache_level(&self, e: &Expr, depth: u32) -> Option<usize> {
        ((depth as usize) < self.loops.len() && self.costly(e)).then_some(depth as usize)
    }

    /// Compiles `e` to be computed once each time the loop at `level` starts. Each evaluation
    /// gives the value `e` would have, since none of the loop's iterations change what it
    /// reads; evaluations stay where they were, so an error is still where it was.
    fn cached(&mut self, e: &Expr, scope: &mut Scope, level: usize) -> R<Reg> {
        let it = self.loops[level].it;
        let (dst, epoch, have) = (self.reg(), self.reg(), self.label());
        self.emit(Inst::Cached { epoch, it, to: have });
        let src = self.expr(e, scope)?;
        self.emit(Inst::Cache { dst, src, epoch, it });
        self.place(have);
        Ok(dst)
    }

    /// Whether `step` holds a choice of `init`'s that can be split: a `one_of`, here or in
    /// an action it calls.
    fn has_choice(&self, step: &Step) -> bool {
        // The steps still to look in, on a stack: lets, `require`s and `else if`s nest as deep
        // as a spec writes them.
        let mut todo = vec![step];
        while let Some(step) = todo.pop() {
            match step {
                Step::Yield(_) | Step::Stop => {}
                Step::OneOf { .. } => return true,
                Step::Random { .. } => {} // Valid only in next, which is not split.
                Step::Let { then, .. } => todo.push(then),
                Step::Any(branches) => todo.extend(branches),
                Step::If { then, otherwise, .. } => todo.extend([&**then, &**otherwise]),
                Step::Match { arms, .. } => todo.extend(arms.iter().map(|(_, arm)| arm)),
                // Actions don't recurse (spock_ir validates it), so this ends.
                Step::Bind { action, then, .. } => {
                    todo.extend([&self.p.actions[action.index()].body, &**then]);
                }
            }
        }
        false
    }

    /// `then` with `local` bound to each successor of `action(args)`.
    #[allow(clippy::too_many_arguments)]
    fn bind_action(
        &mut self,
        local: LocalId,
        action: ActionId,
        args: &[Expr],
        then: &Step,
        scope: &mut Scope,
        y: Yield,
        floor: usize,
    ) -> R<()> {
        let p = self.p;
        let a = &p.actions[action.index()];
        if self.actions.iter().any(|f| f.action == action) {
            return Err(Error::new(format!("the action {} calls itself", a.name)).at(a.span));
        }
        let mut inner = Scope::new(a.locals.len());
        let mut binds = Vec::with_capacity(args.len());
        for (i, arg) in args.iter().enumerate() {
            let bind = match self.bind_value(arg, scope)? {
                Bind::StateField(Src::Next, f) => Bind::Reg(self.load_field(Src::Next, f)),
                other => other,
            };
            inner.set_at(LocalId(i as u32), bind, scope.depth(arg));
            binds.push(bind);
        }
        let tail =
            matches!(then, Step::Yield(Expr { kind: ExprKind::Local(l), .. }) if *l == local);
        // A frame that names has the current state as `self`, so a call on `self` is one whose
        // `self` is the current state. Only a tail call can name: any other yields into
        // `then`, which is compiled outside its frame.
        let on_self = match a.locals.first().is_some_and(|l| l.name == "self") {
            true => matches!(binds.remove(0), Bind::State(Src::Cur)),
            false => true,
        };
        let names = on_self && self.actions.last().is_some_and(|f| f.names);
        let frame = Frame { action, args: binds, names };
        let forward = if tail {
            Some(y)
        } else if let Yield::Flag { reg, mark, done, test: None } = y {
            self.successor_test(local, then, scope).map(|test| Yield::Flag {
                reg,
                mark,
                done,
                test: Some(test),
            })
        } else {
            None
        };
        if let Some(y) = forward {
            // Inlined tail actions share their caller's registers and current
            // state. Projections refer to registers, independent of local IDs.
            inner.projections.clone_from(&scope.projections);
            let mut inner_floor = floor;
            for arg in args {
                if self.hoist.can_fail(arg) {
                    inner_floor =
                        inner_floor.max((scope.depth(arg) as usize).min(self.loops.len()));
                }
            }
            self.actions.push(frame);
            let res = self.action_body(action, &mut inner, y, inner_floor);
            self.actions.pop();
            return res;
        }
        // Fuse `let s = State::init(); require P(s.field); s` directly into a single-yield
        // callee when all struct fields are infallible, enabling domain narrowing on `s.field`.
        if args.is_empty() && self.arms.is_none() {
            let body = self
                .bodies
                .0
                .entry(action)
                .or_insert_with(|| Rc::new(self.hoist.step(&self.p.actions[action.index()].body)))
                .clone();
            if let Some((fused, extra_locals)) =
                self.try_fuse_bind_post_guards(local, then, &body, a.locals.len())
            {
                let mut fused_scope = Scope::new(a.locals.len() + extra_locals);
                let fused_floor = self.loops.len();
                self.actions.push(Frame { action, args: Vec::new(), names: false });
                let res = self.step(&fused, &mut fused_scope, y, fused_floor);
                self.actions.pop();
                return res;
            }
        }
        let reg = self.reg();
        let (rest, over) = (self.label(), self.label());
        let cont_floor = self.loops.len();
        self.emit(Inst::Jump { to: over });
        self.place(rest);
        scope.set(local, Bind::Reg(reg));
        self.step(then, scope, y, cont_floor)?;
        self.emit(Inst::Ret);
        self.place(over);
        self.actions.push(frame);
        let res = self.action_body(action, &mut inner, Yield::Cont { reg, at: rest }, cont_floor);
        self.actions.pop();
        res
    }

    /// The guards generated for `steps_to` and fairness only observe the
    /// successor through equality. Match the actual bindings, never the name
    /// of an action or parameter. A custom `changes` view needs its full call.
    fn successor_test(&self, local: LocalId, step: &Step, scope: &Scope) -> Option<SuccessorTest> {
        let Step::If { cond, then, otherwise } = step else { return None };
        if !matches!(**otherwise, Step::Stop) {
            return None;
        }
        let bound = |e: &Expr| matches!(e.kind, ExprKind::Local(l) if l == local);
        let yields_state = |s: &Step| {
            matches!(
                s,
                Step::Yield(value) if bound(value) && *self.p.ty(value.ty) == Type::Def(self.p.state)
            )
        };
        let against = |e: &Expr, op| {
            let ExprKind::Binary(actual, a, b) = &e.kind else { return None };
            if *actual != op || bound(a) == bound(b) {
                return None;
            }
            self.state_of(if bound(a) { b } else { a }, scope)
        };
        if yields_state(then) {
            return match &cond.kind {
                ExprKind::Binary(BinOp::And, eq, ne)
                    if against(eq, BinOp::Eq) == Some(Src::Next)
                        && against(ne, BinOp::Ne) == Some(Src::Cur) =>
                {
                    Some(SuccessorTest::Taken)
                }
                _ if against(cond, BinOp::Ne) == Some(Src::Cur) => Some(SuccessorTest::Changes),
                _ => against(cond, BinOp::Eq).map(SuccessorTest::Reaches),
            };
        }
        // `Hoist::step` splits `require (s == next && s != self)` into two nested `require`s.
        if let Step::If { cond: second, then: inner_then, otherwise: inner_else } = &**then
            && matches!(**inner_else, Step::Stop)
            && yields_state(inner_then)
            && against(cond, BinOp::Eq) == Some(Src::Next)
            && against(second, BinOp::Ne) == Some(Src::Cur)
        {
            return Some(SuccessorTest::Taken);
        }
        None
    }

    /// Branch on any different field. All expressions making the successor
    /// have already run, including overwritten writes and later failing fields.
    fn different_fields(&mut self, fields: &[Write], other: Src, different: Label) {
        // Check scalar fields first so mismatches exit before materializing slotted maps.
        for slotted in [false, true] {
            for (i, field) in fields.iter().enumerate() {
                if self.code.layout.fields[i].keys.is_some() != slotted {
                    continue;
                }
                let x = match field {
                    Write::Copy if other == Src::Cur => continue,
                    Write::Copy => self.load_field(Src::Cur, i as u32),
                    Write::Reg(r) => *r,
                    Write::MapAt { .. } | Write::Done => {
                        unreachable!("probe_fields only produces Copy or Reg")
                    }
                };
                let y = self.load_field(other, i as u32);
                let eq = self.op2(Op2::Eq, x, y);
                self.emit(Inst::Test { cond: eq, when: false, to: different });
            }
        }
    }

    /// Evaluates every field of yielded state `e` into registers without touching `vm.next`
    /// or `next_overflow`, enabling `successor_test` on slotted-map models.
    fn probe_fields(&mut self, e: &Expr, scope: &mut Scope) -> R<Vec<Write>> {
        let p = self.p;
        let n = p.state_fields().len();
        if self.state_of(e, scope) == Some(Src::Cur) {
            return Ok(vec![Write::Copy; n]);
        }
        match &e.kind {
            ExprKind::Struct(_, fields) => fields
                .iter()
                .enumerate()
                .map(|(i, f)| {
                    if self.state_field_of(f, scope) == Some((Src::Cur, i as u32)) {
                        Ok(Write::Copy)
                    } else {
                        Ok(Write::Reg(self.expr(f, scope)?))
                    }
                })
                .collect(),
            ExprKind::Update { base, updates } if self.state_of(base, scope) == Some(Src::Cur) => {
                let mut fields = vec![Write::Copy; n];
                for (path, value) in updates {
                    let Some((PathStep::Field(i), rest)) = path.split_first() else {
                        return Err(self.error("an update of the state that doesn't name a field"));
                    };
                    let i = *i as usize;
                    if rest.is_empty() {
                        fields[i] =
                            if self.state_field_of(value, scope) == Some((Src::Cur, i as u32)) {
                                Write::Copy
                            } else {
                                Write::Reg(self.expr(value, scope)?)
                            };
                        continue;
                    }
                    let current = match fields[i] {
                        Write::Reg(r) => r,
                        Write::Copy => self.load_field(Src::Cur, i as u32),
                        Write::MapAt { .. } | Write::Done => {
                            unreachable!("probe_fields only produces Copy or Reg")
                        }
                    };
                    let ty = p.state_fields()[i].ty;
                    fields[i] = Write::Reg(self.update_path(current, ty, rest, value, scope)?);
                }
                Ok(fields)
            }
            _ => {
                let v = self.expr(e, scope)?;
                Ok((0..n)
                    .map(|i| {
                        let dst = self.reg();
                        self.emit(Inst::Field { dst, src: v, index: i as u32 });
                        Write::Reg(dst)
                    })
                    .collect())
            }
        }
    }

    /// Evaluates only the fallible parts of a yielded state expression under `Yield::Flag`
    /// (`test: None`), preserving runtime errors without allocating an unused state tuple.
    fn eval_fallible_yield(&mut self, e: &Expr, scope: &mut Scope) -> R<()> {
        match &e.kind {
            ExprKind::Struct(_, fields) => {
                for f in fields {
                    if self.hoist.can_fail(f) {
                        self.expr(f, scope)?;
                    }
                }
                Ok(())
            }
            ExprKind::Update { base, updates }
                if self.state_of(base, scope) == Some(Src::Cur)
                    && updates
                        .iter()
                        .all(|(path, _)| matches!(path.as_slice(), [PathStep::Field(_)])) =>
            {
                for (_, value) in updates {
                    if self.hoist.can_fail(value) {
                        self.expr(value, scope)?;
                    }
                }
                Ok(())
            }
            _ => {
                self.expr(e, scope)?;
                Ok(())
            }
        }
    }

    fn yield_state(&mut self, e: &Expr, scope: &mut Scope, y: Yield) -> R<()> {
        let saved = std::mem::replace(&mut self.span, e.span);
        match y {
            Yield::Emit => {
                self.emit(Inst::Fresh);
                let fields = self.next_fields(e, scope)?;
                let mut copied = Vec::new();
                for (i, write) in fields.into_iter().enumerate() {
                    let layout = &self.code.layout;
                    let (f, width) = (layout.fields[i], layout.width(i) as u32);
                    let field = i as u32;
                    match write {
                        Write::Copy => copied.extend(f.slot..f.slot + width),
                        Write::Reg(src) if f.keys.is_some() => {
                            self.emit(Inst::StoreField { field, src })
                        }
                        Write::Reg(src) => self.emit(Inst::StoreNext { var: f.slot, src }),
                        Write::MapAt { keys, vals, idx } => {
                            self.emit(Inst::StoreMapAt { field, keys, vals, idx })
                        }
                        Write::Done => {}
                    }
                }
                let mask = self.mask(copied);
                let (action, binds) = {
                    let namer = self.actions.iter().rev().find(|f| f.names);
                    let Frame { action, args, .. } = namer.expect("an action being compiled");
                    (*action, args.clone())
                };
                let args: Vec<Arg> = binds
                    .iter()
                    .map(|bind| match bind {
                        Bind::Reg(reg) => Arg::Reg(*reg),
                        Bind::State(Src::Cur) => Arg::Cur,
                        Bind::State(Src::Next) => Arg::Next,
                        Bind::StateField(src, field) => Arg::Reg(self.load_field(*src, *field)),
                        Bind::MapAt { .. } => unreachable!("action arguments are materialized"),
                    })
                    .collect();
                let site = Site { action: action.0, args };
                self.code.sites.push(site);
                let site = self.code.sites.len() as u32 - 1;
                self.emit(Inst::Emit { mask, site });
            }
            Yield::Cont { reg, at } => {
                let v = self.expr(e, scope)?;
                self.emit(Inst::Move { dst: reg, src: v });
                self.emit(Inst::Call { to: at });
            }
            Yield::Flag { reg, mark, done, test } => {
                let reject = self.label();
                if let Some(test) = test {
                    let fields = self.probe_fields(e, scope)?;
                    match test {
                        SuccessorTest::Reaches(src) => self.different_fields(&fields, src, reject),
                        SuccessorTest::Changes | SuccessorTest::Taken => {
                            if matches!(test, SuccessorTest::Taken) {
                                self.different_fields(&fields, Src::Next, reject);
                            }
                            let changed = self.label();
                            self.different_fields(&fields, Src::Cur, changed);
                            self.emit(Inst::Jump { to: reject });
                            self.place(changed);
                        }
                    }
                } else if self.arms.is_some() {
                    self.expr(e, scope)?;
                } else if self.hoist.can_fail(e) {
                    // An error computing the successor is still an error in enabled.
                    self.eval_fallible_yield(e, scope)?;
                }
                self.emit(Inst::Const { dst: reg, w: Word::TRUE });
                self.emit(Inst::StackReset { src: mark });
                self.emit(Inst::Jump { to: done });
                self.place(reject);
            }
        }
        self.span = saved;
        Ok(())
    }

    /// How the next state gets each field of the yielded state `e`. A key of a map field
    /// with a slot per key is written into the next state at once.
    fn next_fields(&mut self, e: &Expr, scope: &mut Scope) -> R<Vec<Write>> {
        let p = self.p;
        let n = p.state_fields().len();
        if self.state_of(e, scope) == Some(Src::Cur) {
            return Ok(vec![Write::Copy; n]);
        }
        match &e.kind {
            ExprKind::Struct(_, fields) => fields
                .iter()
                .enumerate()
                .map(|(i, f)| {
                    let mut w = Write::Copy;
                    if self.try_slot_update(i, &mut w, f, scope)? {
                        return Ok(w);
                    }
                    self.field_write(i, f, scope)
                })
                .collect(),
            ExprKind::Update { base, updates } if self.state_of(base, scope) == Some(Src::Cur) => {
                let mut fields = vec![Write::Copy; n];
                for (path, value) in updates {
                    let Some((PathStep::Field(i), rest)) = path.split_first() else {
                        return Err(self.error("an update of the state that doesn't name a field"));
                    };
                    let i = *i as usize;
                    if rest.is_empty() {
                        if self.try_slot_update(i, &mut fields[i], value, scope)? {
                            continue;
                        }
                        fields[i] = self.field_write(i, value, scope)?;
                        continue;
                    }
                    let ty = p.state_fields()[i].ty;
                    if let (Some(_), Some((PathStep::Index(key), rest)), Type::Map(_, vty)) =
                        (self.code.layout.fields[i].keys, rest.split_first(), p.ty(ty))
                    {
                        self.start_field(i, &mut fields[i]);
                        let field = i as u32;
                        let key = self.expr(key, scope)?;
                        let src = if rest.is_empty() {
                            self.expr(value, scope)?
                        } else {
                            let entry = self.reg();
                            self.emit(Inst::GetSlot { dst: entry, src: Src::Next, field, key });
                            self.update_path(entry, *vty, rest, value, scope)?
                        };
                        self.emit(Inst::PutSlot { field, key, src });
                        continue;
                    }
                    let current = match fields[i] {
                        Write::Reg(r) => r,
                        Write::MapAt { keys, vals, idx } => {
                            let dst = self.reg();
                            self.emit(Inst::Op3 { op: Op3::MapAt, dst, a: keys, b: vals, c: idx });
                            dst
                        }
                        Write::Copy => self.load_field(Src::Cur, i as u32),
                        Write::Done => self.load_field(Src::Next, i as u32),
                    };
                    fields[i] = Write::Reg(self.update_path(current, ty, rest, value, scope)?);
                }
                Ok(fields)
            }
            _ => {
                let v = self.expr(e, scope)?;
                Ok((0..n)
                    .map(|i| {
                        let dst = self.reg();
                        self.emit(Inst::Field { dst, src: v, index: i as u32 });
                        Write::Reg(dst)
                    })
                    .collect())
            }
        }
    }

    /// Before a key of the map field `i` is written into the next state: the field's slots
    /// there, copied from the current state or laid out from a value assigned to it before.
    fn start_field(&mut self, i: usize, write: &mut Write) {
        let field = i as u32;
        match *write {
            Write::Copy => self.emit(Inst::CopyField { field }),
            Write::Reg(src) => self.emit(Inst::StoreField { field, src }),
            Write::MapAt { keys, vals, idx } => {
                self.emit(Inst::StoreMapAt { field, keys, vals, idx })
            }
            Write::Done => {}
        }
        *write = Write::Done;
    }

    fn field_write(&mut self, i: usize, e: &Expr, scope: &mut Scope) -> R<Write> {
        if self.state_field_of(e, scope) == Some((Src::Cur, i as u32)) {
            return Ok(Write::Copy);
        }
        if self.code.layout.fields[i].keys.is_some()
            && let ExprKind::Local(l) = e.kind
            && let Some(Bind::MapAt { keys, vals, idx }) = scope.locals[l.index()]
        {
            return Ok(Write::MapAt { keys, vals, idx });
        }
        Ok(Write::Reg(self.expr(e, scope)?))
    }

    /// Returns whether `e` is a chain of `Map::update` / `let` / `if` / non-recursive helper
    /// calls rooted at `active_src`'s slotted map field `i` (so it can be emitted in-place with
    /// `CopyField` + `PutSlot` and zero heap map allocation). Unrolls `Update` and `Let` chains
    /// iteratively so deep multi-`EXCEPT` chains (`> 8` levels) stay slotted without blowing
    /// the compiler stack, while enforcing strict linearity on `Src::Next` aliases.
    fn can_slot_update(
        &self,
        i: usize,
        e: &Expr,
        scope: &Scope,
        active_src: Src,
        branch_depth: usize,
        budget: &mut usize,
    ) -> bool {
        const MAX_SLOT_BRANCH_DEPTH: usize = 64;
        if branch_depth > MAX_SLOT_BRANCH_DEPTH || *budget == 0 {
            return false;
        }
        let field = i as u32;
        let mut cur = e;
        let mut cur_scope = scope.clone();
        let mut cur_src = active_src;
        loop {
            if *budget == 0 {
                return false;
            }
            *budget -= 1;
            if self.state_field_of(cur, &cur_scope) == Some((cur_src, field)) {
                return true;
            }
            match &cur.kind {
                ExprKind::Update { .. } => {
                    let mut chain = Vec::new();
                    let mut base = cur;
                    while let ExprKind::Update { base: next_base, updates } = &base.kind {
                        if updates.is_empty()
                            || !updates
                                .iter()
                                .all(|(path, _)| matches!(path.first(), Some(PathStep::Index(_))))
                        {
                            return false;
                        }
                        chain.push(updates.as_slice());
                        base = next_base;
                    }
                    // When updating `Src::Next` in place, once any `PutSlot` mutates `Src::Next`,
                    // no later update key/value in the chain may read an older `Src::Next` alias.
                    if cur_src == Src::Next {
                        let base_is_alias =
                            self.state_field_of(base, &cur_scope) == Some((Src::Next, field));
                        let mut mutated = !base_is_alias;
                        for updates in chain.iter().rev() {
                            for (path, value) in *updates {
                                if mutated
                                    && (path_mentions_next_field(path, &cur_scope, field)
                                        || expr_mentions_next_field(value, &cur_scope, field, None))
                                {
                                    return false;
                                }
                                mutated = true;
                            }
                        }
                    }
                    cur = base;
                }
                ExprKind::Let { local, value, body } => {
                    let mut sub_budget = (*budget).min(256);
                    if self.can_slot_update(
                        i,
                        value,
                        &cur_scope,
                        cur_src,
                        branch_depth + 1,
                        &mut sub_budget,
                    ) {
                        let pure_alias =
                            self.state_field_of(value, &cur_scope) == Some((Src::Next, field));
                        if cur_src == Src::Next && !pure_alias {
                            if expr_mentions_next_field(body, &cur_scope, field, Some(*local)) {
                                return false;
                            }
                            clear_next_field_aliases(&mut cur_scope, field);
                        }
                        cur_scope.set(*local, Bind::StateField(Src::Next, field));
                        cur_src = Src::Next;
                    } else {
                        cur_scope.locals[local.index()] = None;
                    }
                    cur = body;
                }
                ExprKind::If { then, otherwise, .. } => {
                    return self.can_slot_update(
                        i,
                        then,
                        &cur_scope,
                        cur_src,
                        branch_depth + 1,
                        budget,
                    ) && self.can_slot_update(
                        i,
                        otherwise,
                        &cur_scope,
                        cur_src,
                        branch_depth + 1,
                        budget,
                    );
                }
                ExprKind::Call(f, args) => {
                    let func = &self.p.fns[f.index()];
                    if func.recursive || self.inlined + branch_depth >= MAX_INLINED {
                        return false;
                    }
                    let mut inner = Scope::new(func.locals.len());
                    let mut target_count = 0usize;
                    for (idx, arg) in args.iter().enumerate() {
                        if let Some((src, fidx)) = self.state_field_of(arg, &cur_scope) {
                            if src == cur_src && fidx == field {
                                target_count += 1;
                            }
                            inner.set(LocalId(idx as u32), Bind::StateField(src, fidx));
                        } else if let Some(src) = self.state_of(arg, &cur_scope) {
                            if src == cur_src {
                                target_count += 1;
                            }
                            inner.set(LocalId(idx as u32), Bind::State(src));
                        }
                    }
                    if target_count == 0 || (cur_src == Src::Next && target_count > 1) {
                        return false;
                    }
                    return self.can_slot_update(
                        i,
                        &func.body,
                        &inner,
                        cur_src,
                        branch_depth + 1,
                        budget,
                    );
                }
                _ => return false,
            }
        }
    }

    /// Emits an in-place slotted map update for state field `i` if `e` is rooted at
    /// `StateField(Src::Cur, i)`. Returns `true` if handled in place.
    fn try_slot_update(
        &mut self,
        i: usize,
        write: &mut Write,
        e: &Expr,
        scope: &mut Scope,
    ) -> R<bool> {
        if self.code.layout.fields[i].keys.is_none() || !matches!(*write, Write::Copy) {
            return Ok(false);
        }
        let mut budget = 1024;
        if !self.can_slot_update(i, e, scope, Src::Cur, 0, &mut budget) {
            return Ok(false);
        }
        self.emit_slot_update(i, write, e, scope, Src::Cur, 0)?;
        Ok(true)
    }

    fn emit_slot_update(
        &mut self,
        i: usize,
        write: &mut Write,
        e: &Expr,
        scope: &mut Scope,
        active_src: Src,
        branch_depth: usize,
    ) -> R<()> {
        let field = i as u32;
        let mut cur = e;
        let mut cur_scope = scope.clone();
        let mut cur_src = active_src;
        loop {
            if self.state_field_of(cur, &cur_scope) == Some((cur_src, field)) {
                return Ok(());
            }
            match &cur.kind {
                ExprKind::Update { .. } => {
                    let mut chain = Vec::new();
                    let mut base = cur;
                    while let ExprKind::Update { base: next_base, updates } = &base.kind {
                        chain.push(updates.as_slice());
                        base = next_base;
                    }
                    self.emit_slot_update(i, write, base, &mut cur_scope, cur_src, branch_depth)?;
                    let ty = self.p.state_fields()[i].ty;
                    let Type::Map(_, vty) = *self.p.ty(ty) else {
                        unreachable!("slotted field is a map");
                    };
                    for updates in chain.into_iter().rev() {
                        for (path, value) in updates {
                            let Some((PathStep::Index(key), rest)) = path.split_first() else {
                                unreachable!("checked by can_slot_update");
                            };
                            self.start_field(i, write);
                            let key = self.expr(key, &mut cur_scope)?;
                            let src = if rest.is_empty() {
                                self.expr(value, &mut cur_scope)?
                            } else {
                                let entry = self.reg();
                                self.emit(Inst::GetSlot { dst: entry, src: Src::Next, field, key });
                                self.update_path(entry, vty, rest, value, &mut cur_scope)?
                            };
                            self.emit(Inst::PutSlot { field, key, src });
                        }
                    }
                    return Ok(());
                }
                ExprKind::Let { local, value, body } => {
                    let mut budget = 256;
                    if self.can_slot_update(
                        i,
                        value,
                        &cur_scope,
                        cur_src,
                        branch_depth + 1,
                        &mut budget,
                    ) {
                        let pure_alias =
                            self.state_field_of(value, &cur_scope) == Some((Src::Next, field));
                        self.start_field(i, write);
                        self.emit_slot_update(
                            i,
                            write,
                            value,
                            &mut cur_scope,
                            cur_src,
                            branch_depth + 1,
                        )?;
                        if cur_src == Src::Next && !pure_alias {
                            clear_next_field_aliases(&mut cur_scope, field);
                        }
                        cur_scope.set(*local, Bind::StateField(Src::Next, field));
                        cur_src = Src::Next;
                    } else {
                        let bind = self.bind_value(value, &mut cur_scope)?;
                        cur_scope.set(*local, bind);
                    }
                    cur = body;
                }
                ExprKind::If { cond, then, otherwise } => {
                    self.start_field(i, write);
                    let c = self.expr(cond, &mut cur_scope)?;
                    let else_l = self.label();
                    let done = self.label();
                    self.emit(Inst::Test { cond: c, when: false, to: else_l });
                    let mut then_scope = cur_scope.clone();
                    self.emit_slot_update(
                        i,
                        write,
                        then,
                        &mut then_scope,
                        cur_src,
                        branch_depth + 1,
                    )?;
                    self.emit(Inst::Jump { to: done });
                    self.place(else_l);
                    let mut else_scope = cur_scope;
                    self.emit_slot_update(
                        i,
                        write,
                        otherwise,
                        &mut else_scope,
                        cur_src,
                        branch_depth + 1,
                    )?;
                    self.place(done);
                    return Ok(());
                }
                ExprKind::Call(f, args) => {
                    let func = &self.p.fns[f.index()];
                    let mut inner = Scope::new(func.locals.len());
                    for (idx, arg) in args.iter().enumerate() {
                        let bind = self.bind_value(arg, &mut cur_scope)?;
                        inner.set(LocalId(idx as u32), bind);
                    }
                    self.inlined += 1;
                    let res = self.emit_slot_update(
                        i,
                        write,
                        &func.body,
                        &mut inner,
                        cur_src,
                        branch_depth + 1,
                    );
                    self.inlined -= 1;
                    return res;
                }
                _ => unreachable!("checked by can_slot_update"),
            }
        }
    }

    /// Field `i` of an unbuilt state, as a value: a map with a slot per key is built.
    fn load_field(&mut self, src: Src, i: u32) -> Reg {
        self.read(src, i);
        let dst = self.reg();
        let f = self.code.layout.fields[i as usize];
        self.emit(match (f.keys, src) {
            (Some(_), _) => Inst::LoadField { dst, src, field: i },
            (None, Src::Cur) => Inst::LoadCur { dst, var: f.slot },
            (None, Src::Next) => Inst::LoadNext { dst, var: f.slot },
        });
        dst
    }

    /// The unbuilt state and field index that `e` aliases, if any.
    fn state_field_of(&self, e: &Expr, scope: &Scope) -> Option<(Src, u32)> {
        match &e.kind {
            ExprKind::Field(base, i) => Some((self.state_of(base, scope)?, *i)),
            ExprKind::Local(l) => match scope.locals[l.index()] {
                Some(Bind::StateField(src, i)) => Some((src, i)),
                _ => None,
            },
            _ => None,
        }
    }

    /// The unbuilt state and the field that `e` reads, if it is a map with a slot per key.
    fn map_field_of(&self, e: &Expr, scope: &Scope) -> Option<(Src, u32)> {
        let (src, i) = self.state_field_of(e, scope)?;
        self.code.layout.fields[i as usize].keys.map(|_| (src, i))
    }

    /// Prepares a map expression once for repeated key-presence probes (slotted field via
    /// `HasSlot`, or evaluated register via `HasKey`), preserving exact evaluation order.
    fn prepare_map_probe(&mut self, map: &Expr, scope: &mut Scope) -> R<MapProbe> {
        if let Some((src, field)) = self.map_field_of(map, scope) {
            Ok(MapProbe::Slot { src, field })
        } else {
            Ok(MapProbe::Register(self.expr(map, scope)?))
        }
    }

    /// Probes whether `key` is present in a prepared [`MapProbe`].
    fn emit_map_has_key(&mut self, probe: MapProbe, key: Reg) -> Reg {
        match probe {
            MapProbe::Slot { src, field } => {
                let dst = self.reg();
                self.read(src, field);
                self.emit(Inst::HasSlot { dst, src, field, key });
                dst
            }
            MapProbe::Register(map) => self.op2(Op2::HasKey, map, key),
        }
    }

    // Expressions.

    /// What a `let` or an argument binds: a state or a state field stays unbuilt if it is one.
    fn bind_value(&mut self, e: &Expr, scope: &mut Scope) -> R<Bind> {
        if let Some(src) = self.state_of(e, scope) {
            return Ok(Bind::State(src));
        }
        if let Some((src, i)) = self.state_field_of(e, scope) {
            return Ok(Bind::StateField(src, i));
        }
        Ok(Bind::Reg(self.expr(e, scope)?))
    }

    /// The state `e` reads its fields from, if it is a local bound to an unbuilt state.
    fn state_of(&self, e: &Expr, scope: &Scope) -> Option<Src> {
        match e.kind {
            ExprKind::Local(l) => match scope.locals[l.index()] {
                Some(Bind::State(src)) => Some(src),
                _ => None,
            },
            _ => None,
        }
    }

    /// Materialize a state once, taking any replacement fields from registers.
    fn build_state(&mut self, src: Src, replacements: &[Option<Reg>]) -> Reg {
        let n = self.p.state_fields().len();
        let b = self.builder();
        self.emit(Inst::BuildStart { b });
        for i in 0..n as u32 {
            let r = replacements
                .get(i as usize)
                .copied()
                .flatten()
                .unwrap_or_else(|| self.load_field(src, i));
            self.emit(Inst::BuildPush { b, src: r });
        }
        let dst = self.reg();
        self.emit(Inst::BuildFinish { b, dst, kind: Build::Tuple });
        dst
    }

    fn builder(&mut self) -> u32 {
        self.code.builders += 1;
        self.code.limited.push(None);
        self.code.builders - 1
    }

    /// A builder for what a comprehension over `domains` collects, a `kind`: limited to as
    /// many elements as the runtime builds unless one collection bounds its loops.
    fn collector<'d>(&mut self, kind: Build, domains: impl Iterator<Item = &'d Domain>) -> u32 {
        let b = self.builder();
        if unbounded(domains) {
            self.code.limited[b as usize] = Some(kind);
        }
        b
    }

    fn expr(&mut self, e: &Expr, scope: &mut Scope) -> R<Reg> {
        let saved = std::mem::replace(&mut self.span, e.span);
        let r = self.expr_kind(e, scope);
        self.span = saved;
        r
    }

    /// Computes which bindings in `deferred` (in definition order) are transitively needed
    /// by a root consumer identified by `root_uses`.
    fn deferred_needed(
        deferred: &[(LocalId, &Expr, Span)],
        mut root_uses: impl FnMut(LocalId) -> bool,
    ) -> Vec<bool> {
        let mut need = vec![false; deferred.len()];
        for i in (0..deferred.len()).rev() {
            if root_uses(deferred[i].0) {
                need[i] = true;
            }
            if need[i] {
                let val = deferred[i].1;
                for j in 0..i {
                    if !need[j] && expr_mentions(val, deferred[j].0) {
                        need[j] = true;
                    }
                }
            }
        }
        need
    }

    /// `e`, a `let` or an `if`. A block's lets nest each in the last, as an `if`'s `else if`s
    /// do, as deep as a spec writes them, deeper than wasm's stack holds in some engines
    /// (RFD0011), so down a chain of them in a loop, to the code the recursion would emit:
    /// each `if` moves its value into its register at the chain's end, the last `if` first.
    ///
    /// Strictly infallible costly `let` bindings are deferred across guards (`if` conditions
    /// and short-circuit `&&`/`||`/`==>`) so they never run on branches that do not use them.
    fn chain(&mut self, e: &Expr, scope: &mut Scope) -> R<Reg> {
        // Each `if` passed: its register, the label after it, and its span.
        let mut ifs = Vec::new();
        let mut deferred: Vec<(LocalId, &Expr, Span)> = Vec::new();
        let outer = scope.projections.len();
        let mut e = e;
        while matches!(e.kind, ExprKind::Let { .. } | ExprKind::If { .. }) {
            // As `expr` sets it for each expression it compiles. Neither is a literal.
            self.span = e.span;
            match &e.kind {
                ExprKind::Let { local, value, body } => {
                    if !deferred.is_empty() {
                        let need = Self::deferred_needed(&deferred, |l| expr_mentions(value, l));
                        let mut keep = Vec::new();
                        for (item, needed) in deferred.into_iter().zip(need) {
                            if needed {
                                self.span = item.2;
                                let bind = self.bind_value(item.1, scope)?;
                                scope.set(item.0, bind);
                            } else {
                                keep.push(item);
                            }
                        }
                        deferred = keep;
                        self.span = e.span;
                    }
                    if self.arms.is_none()
                        && self.state_of(value, scope).is_none()
                        && self.state_field_of(value, scope).is_none()
                        && self.costly(value)
                        && !self.hoist.can_fail(value)
                    {
                        deferred.push((*local, value, e.span));
                    } else {
                        let bind = self.bind_value(value, scope)?;
                        scope.set(*local, bind);
                    }
                    e = body;
                }
                ExprKind::If { cond, then, otherwise } => {
                    let mut then_deferred = Vec::new();
                    if !deferred.is_empty() {
                        let need_cond =
                            Self::deferred_needed(&deferred, |l| expr_mentions(cond, l));
                        let need_then =
                            Self::deferred_needed(&deferred, |l| expr_mentions(then, l));
                        let need_else =
                            Self::deferred_needed(&deferred, |l| expr_mentions(otherwise, l));
                        let mut else_deferred = Vec::new();
                        for (i, item) in deferred.into_iter().enumerate() {
                            if need_cond[i] || (need_then[i] && need_else[i]) {
                                self.span = item.2;
                                let bind = self.bind_value(item.1, scope)?;
                                scope.set(item.0, bind);
                            } else if need_then[i] {
                                then_deferred.push(item);
                            } else if need_else[i] {
                                else_deferred.push(item);
                            }
                        }
                        deferred = else_deferred;
                        self.span = e.span;
                    }
                    let start = self.code.insts.len();
                    let c = self.expr(cond, scope)?;
                    scope.remember_prefix(&self.code.insts[start..]);
                    let dst = self.reg();
                    let (other, end) = (self.label(), self.label());
                    self.emit(Inst::Test { cond: c, when: false, to: other });
                    self.hit(cond.span, crate::report::ArmKind::If, 0, 2);
                    let t = if then_deferred.is_empty() {
                        self.expr(then, scope)?
                    } else {
                        let mut then_scope = scope.clone();
                        self.expr_with_deferred(then, then_deferred, &mut then_scope)?
                    };
                    self.emit(Inst::Move { dst, src: t });
                    self.emit(Inst::Jump { to: end });
                    self.place(other);
                    self.hit(cond.span, crate::report::ArmKind::If, 1, 2);
                    ifs.push((dst, end, e.span));
                    e = otherwise;
                }
                _ => unreachable!("only a `let` or an `if` is in the chain"),
            }
        }
        let mut value = if deferred.is_empty() {
            self.expr(e, scope)?
        } else {
            self.expr_with_deferred(e, deferred, scope)?
        };
        for (dst, end, span) in ifs.into_iter().rev() {
            self.span = span;
            self.emit(Inst::Move { dst, src: value });
            self.place(end);
            value = dst;
        }
        scope.projections.truncate(outer);
        Ok(value)
    }

    /// Evaluates `e` with strictly infallible deferred `let` bindings, sinking them past
    /// short-circuit `&&`/`||`/`==>` left operands that do not mention them.
    fn expr_with_deferred(
        &mut self,
        mut e: &Expr,
        mut deferred: Vec<(LocalId, &Expr, Span)>,
        scope: &mut Scope,
    ) -> R<Reg> {
        let used = Self::deferred_needed(&deferred, |l| expr_mentions(e, l));
        deferred =
            deferred.into_iter().zip(used).filter_map(|(item, u)| u.then_some(item)).collect();
        let mut guards: Vec<(Reg, Label, Span)> = Vec::new();
        while !deferred.is_empty()
            && let ExprKind::Binary(op @ (BinOp::And | BinOp::Or | BinOp::Implies), lhs, rhs) =
                &e.kind
        {
            let need_lhs = Self::deferred_needed(&deferred, |l| expr_mentions(lhs, l));
            let mut rhs_deferred = Vec::new();
            for (item, needed) in deferred.into_iter().zip(need_lhs) {
                if needed {
                    let saved = std::mem::replace(&mut self.span, item.2);
                    let bind = self.bind_value(item.1, scope)?;
                    self.span = saved;
                    scope.set(item.0, bind);
                } else {
                    rhs_deferred.push(item);
                }
            }
            if rhs_deferred.is_empty() {
                deferred = rhs_deferred;
                break;
            }
            let (when, short_val) = match op {
                BinOp::And => (false, false),
                BinOp::Or => (true, true),
                BinOp::Implies => (false, true),
                _ => unreachable!("short-circuit op"),
            };
            let saved = std::mem::replace(&mut self.span, e.span);
            let x = self.expr(lhs, scope)?;
            let dst = self.fresh(Word::bool(short_val));
            let end = self.label();
            self.emit(Inst::Test { cond: x, when, to: end });
            self.span = saved;
            guards.push((dst, end, e.span));
            deferred = rhs_deferred;
            e = rhs;
        }
        for item in deferred {
            let saved = std::mem::replace(&mut self.span, item.2);
            let bind = self.bind_value(item.1, scope)?;
            self.span = saved;
            scope.set(item.0, bind);
        }
        let mut value = self.expr(e, scope)?;
        for (dst, end, span) in guards.into_iter().rev() {
            let saved = std::mem::replace(&mut self.span, span);
            self.emit(Inst::Move { dst, src: value });
            self.place(end);
            self.span = saved;
            value = dst;
        }
        Ok(value)
    }

    fn project_field(&mut self, base: &Expr, index: u32, scope: &mut Scope) -> R<Reg> {
        let src = self.expr(base, scope)?;
        if let Some(r) = scope.projected(Projection::Field(src, index)) {
            return Ok(r);
        }
        let dst = self.reg();
        self.emit(Inst::Field { dst, src, index });
        Ok(dst)
    }

    fn expr_kind(&mut self, e: &Expr, scope: &mut Scope) -> R<Reg> {
        let p = self.p;
        if self.is_literal(e) {
            let w = self.literal(e);
            return Ok(self.konst(w));
        }
        Ok(match &e.kind {
            ExprKind::Bool(b) => self.konst(Word::bool(*b)),
            ExprKind::Int(n) => {
                let w = self.heap.int(*n);
                self.konst(w)
            }
            ExprKind::BitVec(v) => {
                let w = self.heap.bitvec(*v);
                self.konst(w)
            }
            ExprKind::Float(v) => {
                let w = self.heap.float(*v);
                self.konst(w)
            }
            ExprKind::Rational(r) => {
                let w = self.heap.rational(*r);
                self.konst(w)
            }
            ExprKind::Char(c) => self.konst(Word::char(*c)),
            ExprKind::Str(s) => {
                let w = self.heap.string(s);
                self.konst(w)
            }
            ExprKind::Atom(ty, i) => self.konst(Word::atom(ty.0, *i)),
            ExprKind::Const(id) => self.konst(self.consts[id.index()]),
            ExprKind::Local(l) => match self.bound(scope, *l)? {
                Bind::Reg(r) => r,
                Bind::State(src) => self.build_state(src, &[]),
                Bind::StateField(src, i) => self.load_field(src, i),
                Bind::MapAt { keys, vals, idx } => {
                    let dst = self.reg();
                    self.emit(Inst::Op3 { op: Op3::MapAt, dst, a: keys, b: vals, c: idx });
                    dst
                }
            },
            ExprKind::Field(base, i) => match self.state_of(base, scope) {
                Some(src) => {
                    if src == Src::Cur
                        && self.code.layout.fields[*i as usize].keys.is_none()
                        && let Some(r) = scope.projected(Projection::Current(
                            self.code.layout.fields[*i as usize].slot,
                        ))
                    {
                        return Ok(r);
                    }
                    self.load_field(src, *i)
                }
                None => self.project_field(base, *i, scope)?,
            },
            ExprKind::Component(base, i) => self.project_field(base, *i, scope)?,

            ExprKind::Index(base, key)
                if let Some((src, field)) = self.map_field_of(base, scope) =>
            {
                let key = self.expr(key, scope)?;
                let dst = self.reg();
                self.read(src, field);
                self.emit(Inst::GetSlot { dst, src, field, key });
                dst
            }
            ExprKind::Index(base, key) => {
                let op = match p.ty(base.ty) {
                    Type::Map(..) => Op2::Get,
                    Type::Seq(_) => Op2::Index,
                    _ => return Err(self.error("indexing a value that isn't a map or a sequence")),
                };
                let (b, k) = (self.expr(base, scope)?, self.expr(key, scope)?);
                let read = match op {
                    Op2::Get => Projection::Get(b, k),
                    _ => Projection::Index(b, k),
                };
                scope.projected(read).unwrap_or_else(|| self.op2(op, b, k))
            }
            ExprKind::Unary(op, a) => {
                if *op == UnOp::Not
                    && let ExprKind::Binary(bop, lhs, rhs) = &a.kind
                    && let Some((negated, target)) = match_emptiness_binary(*bop, lhs, rhs, p)
                    && let Some(r) = self.try_emptiness(!negated, target, scope)?
                {
                    return Ok(r);
                }
                let a = self.expr(a, scope)?;
                self.op1(
                    match op {
                        UnOp::Not => Op1::Not,
                        UnOp::Neg => Op1::Neg,
                    },
                    a,
                )
            }
            ExprKind::Binary(op, a, b) => self.binary(*op, a, b, scope)?,
            ExprKind::Builtin(b, args) => {
                if let Builtin::BitVec(op) = b {
                    op.check_types(p, args, e.ty).map_err(|why| self.error(why))?;
                }
                self.builtin(*b, args, e.ty, scope)?
            }
            ExprKind::Call(f, args) => self.call(*f, args, scope)?,
            ExprKind::If { .. } | ExprKind::Let { .. } => self.chain(e, scope)?,
            ExprKind::Match { scrutinee, arms } => {
                if self.arms.is_none()
                    && let Some(dst) = self.try_deforest_match(scrutinee, arms, scope)?
                {
                    dst
                } else {
                    let v = self.expr(scrutinee, scope)?;
                    let dst = self.reg();
                    let end = self.label();
                    let of = arms.len() as u32;
                    for (i, (pattern, arm)) in arms.iter().enumerate() {
                        let next = self.label();
                        self.pattern(pattern, v, scrutinee.ty, scope, next)?;
                        self.hit(scrutinee.span, crate::report::ArmKind::Match, i as u32, of);
                        let r = self.expr(arm, scope)?;
                        self.emit(Inst::Move { dst, src: r });
                        self.emit(Inst::Jump { to: end });
                        self.place(next);
                    }
                    self.fail("no arm of the match matched");
                    self.place(end);
                    dst
                }
            }
            ExprKind::Struct(_, fields) | ExprKind::Tuple(fields) => {
                self.build(Build::Tuple, None, fields, scope)?
            }
            ExprKind::Ctor(ty, i, fields) if fields.is_empty() => self.konst(Word::ctor(ty.0, *i)),
            ExprKind::Ctor(ty, i, fields) if fields.len() == 1 => {
                let c = self.konst(Word::ctor(ty.0, *i));
                let p = self.expr(&fields[0], scope)?;
                self.op2(Op2::Ctor1, c, p)
            }
            ExprKind::Ctor(ty, i, fields) => {
                self.build(Build::Data, Some(Word::ctor(ty.0, *i)), fields, scope)?
            }
            ExprKind::Set(items) => self.build(Build::Set, None, items, scope)?,
            ExprKind::Seq(items) => self.build(Build::Seq, None, items, scope)?,
            ExprKind::Map(pairs) => {
                let b = self.builder();
                self.emit(Inst::BuildStart { b });
                for (k, v) in pairs {
                    let k = self.expr(k, scope)?;
                    self.emit(Inst::BuildPush { b, src: k });
                    let v = self.expr(v, scope)?;
                    self.emit(Inst::BuildPush { b, src: v });
                }
                let dst = self.reg();
                self.emit(Inst::BuildFinish { b, dst, kind: Build::Map });
                dst
            }
            ExprKind::Update { base, updates }
                if self.state_of(base, scope) == Some(Src::Cur)
                    && *p.ty(base.ty) == Type::Def(p.state)
                    && updates.iter().all(|(path, _)| {
                        matches!(path.first(), Some(PathStep::Field(i)) if (*i as usize) < p.state_fields().len())
                    }) =>
            {
                // A bound successor (including a fairness probe) needs only the
                // final tuple. Each path edits the previous version of its field,
                // while its keys and values still read the unchanged state.
                let mut fields = vec![None; p.state_fields().len()];
                for (path, value) in updates {
                    let Some((PathStep::Field(i), rest)) = path.split_first() else { unreachable!() };
                    let slot = &mut fields[*i as usize];
                    *slot = Some(if rest.is_empty() {
                        self.expr(value, scope)?
                    } else {
                        let current = slot.unwrap_or_else(|| self.load_field(Src::Cur, *i));
                        self.update_path(current, p.state_fields()[*i as usize].ty, rest, value, scope)?
                    });
                }
                self.build_state(Src::Cur, &fields)
            }
            ExprKind::Update { base, updates } => {
                let mut v = self.expr(base, scope)?;
                for (path, value) in updates {
                    v = self.update_path(v, base.ty, path, value, scope)?;
                }
                v
            }
            ExprKind::Quant { exists, binders, body } => {
                let dst = self.fresh(Word::bool(!exists));
                let out = self.label();
                let exists = *exists;
                if binders.len() == 1
                    && let Some(base) = self.subset_domain_base(&binders[0].1)
                    && let Some((guards, rem_body)) =
                        self.extract_subset_guards_quant(exists, binders[0].0, body)
                {
                    let local = binders[0].0;
                    self.each_bind_subsets_narrowed(base, &guards, scope, None, |c, scope, elem, _, _| {
                        scope.set(local, Bind::Reg(elem));
                        if let Some(rem) = &rem_body {
                            let b = c.expr(rem, scope)?;
                            let skip = c.label();
                            c.emit(Inst::Test { cond: b, when: !exists, to: skip });
                            c.emit(Inst::Const { dst, w: Word::bool(exists) });
                            c.emit(Inst::Jump { to: out });
                            c.place(skip);
                        } else {
                            // `exists r in D.subsets() { G(r) }`: any narrowed element witnesses it.
                            c.emit(Inst::Const { dst, w: Word::bool(exists) });
                            c.emit(Inst::Jump { to: out });
                        }
                        Ok(())
                    })?;
                    self.place(out);
                    return Ok(dst);
                }
                if binders.len() == 1
                    && let Some((keys_expr, vals_expr, maps_span)) = maps_domain_args(&binders[0].1)
                    && let Some((guards, rem_body)) =
                        self.extract_map_guards_quant(exists, binders[0].0, keys_expr, body)
                {
                    let local = binders[0].0;
                    self.each_bind_maps_narrowed(
                        keys_expr,
                        vals_expr,
                        maps_span,
                        &guards,
                        scope,
                        None,
                        false,
                        |c, scope, bind, _, _| {
                            scope.set(local, bind);
                            if let Some(rem) = &rem_body {
                                let b = c.expr(rem, scope)?;
                                let skip = c.label();
                                c.emit(Inst::Test { cond: b, when: !exists, to: skip });
                                c.emit(Inst::Const { dst, w: Word::bool(exists) });
                                c.emit(Inst::Jump { to: out });
                                c.place(skip);
                            } else {
                                c.emit(Inst::Const { dst, w: Word::bool(exists) });
                                c.emit(Inst::Jump { to: out });
                            }
                            Ok(())
                        },
                    )?;
                    self.place(out);
                    return Ok(dst);
                }
                // A domain is evaluated in full before the quantifier starts.
                // A failing body or dependent domain also observes canonical set order.
                let ordered = self.hoist.can_fail(body)
                    || binders
                        .iter()
                        .skip(1)
                        .any(|(_, d)| matches!(d, Domain::Set(s) if self.hoist.can_fail(s)));
                let mut test = |c: &mut Self, scope: &mut Scope| {
                    let b = c.expr(body, scope)?;
                    let skip = c.label();
                    // `all` goes on while its body holds, `any` while it doesn't.
                    c.emit(Inst::Test { cond: b, when: !exists, to: skip });
                    c.emit(Inst::Const { dst, w: Word::bool(exists) });
                    c.emit(Inst::Jump { to: out });
                    c.place(skip);
                    Ok(())
                };
                if ordered {
                    self.nest(binders, scope, &mut test)?;
                } else {
                    self.nest_unordered(binders, &[], scope, &mut test)?;
                }
                self.place(out);
                dst
            }
            ExprKind::Choose { local, domain, body } => {
                // O(1) Min / Max recognition:
                // `choose x in S { all y in S { x <= y } }` -> `S.min()`
                // `choose x in S { all y in S { y <= x } }` -> `S.max()`
                if let Domain::Set(set_expr) = domain.as_ref()
                    && let Some(op1) = match_choose_extremum(*local, set_expr, body, self.p)
                {
                    let s = self.expr(set_expr, scope)?;
                    let empty = self.konst(Word::EMPTY_SET);
                    let is_empty = self.op2(Op2::Eq, s, empty);
                    let nonempty = self.label();
                    self.emit(Inst::Test { cond: is_empty, when: false, to: nonempty });
                    self.fail("choose found no element for which its condition holds");
                    self.place(nonempty);
                    let dom = self.set_dom_of(set_expr.ty);
                    return Ok(self.op1_hint(op1, s, dom));
                }
                let dst = self.reg();
                let found = self.label();
                if let Some(base) = self.subset_domain_base(domain)
                    && let Some((guards, rem_body)) =
                        self.extract_subset_guards_expr(*local, body, true)
                {
                    self.each_bind_subsets_narrowed(base, &guards, scope, None, |c, scope, elem, _, _| {
                        scope.set(*local, Bind::Reg(elem));
                        if let Some(rem) = &rem_body {
                            let b = c.expr(rem, scope)?;
                            let skip = c.label();
                            c.emit(Inst::Test { cond: b, when: false, to: skip });
                            c.emit(Inst::Move { dst, src: elem });
                            c.emit(Inst::Jump { to: found });
                            c.place(skip);
                        } else {
                            c.emit(Inst::Move { dst, src: elem });
                            c.emit(Inst::Jump { to: found });
                        }
                        Ok(())
                    })?;
                } else if let Some((keys_expr, vals_expr, maps_span)) = maps_domain_args(domain)
                    && let Some((guards, rem_body)) =
                        self.extract_map_guards_expr(*local, keys_expr, body)
                {
                    self.each_bind_maps_narrowed(
                        keys_expr,
                        vals_expr,
                        maps_span,
                        &guards,
                        scope,
                        None,
                        false,
                        |c, scope, bind, _, _| {
                            let Bind::Reg(elem) = bind else {
                                unreachable!("non-deferred maps loop binds a register");
                            };
                            scope.set(*local, Bind::Reg(elem));
                            if let Some(rem) = &rem_body {
                                let b = c.expr(rem, scope)?;
                                let skip = c.label();
                                c.emit(Inst::Test { cond: b, when: false, to: skip });
                                c.emit(Inst::Move { dst, src: elem });
                                c.emit(Inst::Jump { to: found });
                                c.place(skip);
                            } else {
                                c.emit(Inst::Move { dst, src: elem });
                                c.emit(Inst::Jump { to: found });
                            }
                            Ok(())
                        },
                    )?;
                } else {
                    self.each(domain, scope, |c, scope, elem| {
                        scope.set(*local, Bind::Reg(elem));
                        let b = c.expr(body, scope)?;
                        let skip = c.label();
                        c.emit(Inst::Test { cond: b, when: false, to: skip });
                        c.emit(Inst::Move { dst, src: elem });
                        c.emit(Inst::Jump { to: found });
                        c.place(skip);
                        Ok(())
                    })?;
                }
                self.fail("choose found no element for which its condition holds");
                self.place(found);
                dst
            }
            ExprKind::SetOf { binders, filter, value } => {
                if !self.in_const
                    && self.arms.is_none()
                    && self.is_closed_const_root(e)
                    && let Some(w) = self.eval_const_expr(e, scope.locals.len())
                {
                    return Ok(self.konst(w));
                }
                if let Some((r1, r2)) = match_rel_join_setof(binders, filter.as_deref(), value) {
                    let r1_reg = self.expr(r1, scope)?;
                    let dst = self.reg();
                    let empty_lbl = self.label();
                    let done_lbl = self.label();
                    let len = self.op1(Op1::Len, r1_reg);
                    let zero = self.reg();
                    self.emit(Inst::Const { dst: zero, w: Word::int(0) });
                    let is_empty = self.op2(Op2::Eq, len, zero);
                    self.emit(Inst::Test { cond: is_empty, when: true, to: empty_lbl });
                    let r2_reg = self.expr(r2, scope)?;
                    let joined = self.op2(Op2::RelJoin, r1_reg, r2_reg);
                    self.emit(Inst::Move { dst, src: joined });
                    self.emit(Inst::Jump { to: done_lbl });
                    self.place(empty_lbl);
                    self.emit(Inst::Move { dst, src: r1_reg });
                    self.place(done_lbl);
                    return Ok(dst);
                }
                let b = self.collector(Build::Set, binders.iter().map(|(_, domain)| domain));
                let pure_body = filter.as_ref().is_none_or(|f| !self.hoist.can_fail(f))
                    && !self.hoist.can_fail(value);
                if pure_body
                    && binders.len() == 1
                    && filter.is_none()
                    && matches!(value.kind, ExprKind::Local(l) if l == binders[0].0)
                    && let Domain::Set(ds) = &binders[0].1
                    && !is_streamed(&binders[0].1)
                {
                    return self.expr(ds, scope);
                }
                self.emit(Inst::BuildStart { b });
                if binders.len() == 1
                    && let Some(flt) = filter.as_deref()
                    && let Some(base) = self.subset_domain_base(&binders[0].1)
                    && let Some((guards, rem_filter)) =
                        self.extract_subset_guards_expr(binders[0].0, flt, true)
                {
                    let local = binders[0].0;
                    self.each_bind_subsets_narrowed(base, &guards, scope, None, |c, scope, elem, _, _| {
                        scope.set(local, Bind::Reg(elem));
                        let skip = c.label();
                        if let Some(rem) = &rem_filter {
                            let t = c.expr(rem, scope)?;
                            c.emit(Inst::Test { cond: t, when: false, to: skip });
                        }
                        let v = c.expr(value, scope)?;
                        c.emit(Inst::BuildPush { b, src: v });
                        c.place(skip);
                        Ok(())
                    })?;
                } else if binders.len() == 1
                    && let Some(flt) = filter.as_deref()
                    && let Some((keys_expr, vals_expr, maps_span)) = maps_domain_args(&binders[0].1)
                    && let Some((guards, rem_filter)) =
                        self.extract_map_guards_expr(binders[0].0, keys_expr, flt)
                {
                    let local = binders[0].0;
                    self.each_bind_maps_narrowed(
                        keys_expr,
                        vals_expr,
                        maps_span,
                        &guards,
                        scope,
                        None,
                        false,
                        |c, scope, bind, _, _| {
                            scope.set(local, bind);
                            let skip = c.label();
                            if let Some(rem) = &rem_filter {
                                let t = c.expr(rem, scope)?;
                                c.emit(Inst::Test { cond: t, when: false, to: skip });
                            }
                            let v = c.expr(value, scope)?;
                            c.emit(Inst::BuildPush { b, src: v });
                            c.place(skip);
                            Ok(())
                        },
                    )?;
                } else {
                    let mut push_elem = |c: &mut Self, scope: &mut Scope| {
                        let skip = c.label();
                        if let Some(filter) = filter {
                            let t = c.expr(filter, scope)?;
                            c.emit(Inst::Test { cond: t, when: false, to: skip });
                        }
                        let v = c.expr(value, scope)?;
                        c.emit(Inst::BuildPush { b, src: v });
                        c.place(skip);
                        Ok(())
                    };
                    if pure_body {
                        self.nest_unordered(binders, &[], scope, &mut push_elem)?;
                    } else {
                        self.nest(binders, scope, &mut push_elem)?;
                }
                }
                let dst = self.reg();
                self.emit(Inst::BuildFinish { b, dst, kind: Build::Set });
                dst
            }
            ExprKind::MapOf { local, domain, value } => {
                if !self.in_const
                    && self.arms.is_none()
                    && self.is_closed_const_root(e)
                    && let Some(w) = self.eval_const_expr(e, scope.locals.len())
                {
                    return Ok(self.konst(w));
                }
                let b = self.collector(Build::SortedMap, std::iter::once(&**domain));
                self.emit(Inst::BuildStart { b });
                self.each(domain, scope, |c, scope, elem| {
                    scope.set(*local, Bind::Reg(elem));
                    let v = c.expr(value, scope)?;
                    c.emit(Inst::BuildPush { b, src: elem });
                    c.emit(Inst::BuildPush { b, src: v });
                    Ok(())
                })?;
                let dst = self.reg();
                // A domain is a set, iterated in order, so the keys come sorted and distinct.
                self.emit(Inst::BuildFinish { b, dst, kind: Build::SortedMap });
                dst
            }
            ExprKind::Enabled(action, args) => self.enabled(*action, args, scope)?,
        })
    }

    /// Whether `e`'s value needs no state, no local and nothing that can fail: integer
    /// arithmetic that doesn't overflow or divide by zero, and sets, sequences, tuples, structs
    /// and constructors of literals and constants, and ranges between known integers of at most
    /// `FOLD_MAX` of them. Such a value is built once, when compiling.
    fn is_literal(&self, e: &Expr) -> bool {
        let leaf = |e: &Expr| match &e.kind {
            ExprKind::Bool(_)
            | ExprKind::Int(_)
            | ExprKind::BitVec(_)
            | ExprKind::Float(_)
            | ExprKind::Rational(_)
            | ExprKind::Char(_)
            | ExprKind::Str(_)
            | ExprKind::Atom(..) => true,
            ExprKind::Const(id) => id.index() < self.consts.len(),
            ExprKind::Ctor(_, _, fields) => fields.is_empty(),
            _ => false,
        };
        let all = |items: &[Expr]| items.iter().all(|item| leaf(item) || self.is_literal(item));
        match &e.kind {
            ExprKind::Unary(UnOp::Neg, _) | ExprKind::Binary(..) => self.known_int(e).is_some(),
            ExprKind::Set(items)
            | ExprKind::Seq(items)
            | ExprKind::Tuple(items)
            | ExprKind::Struct(_, items) => all(items),
            ExprKind::Ctor(_, _, fields) => !fields.is_empty() && all(fields),
            ExprKind::Builtin(Builtin::RangeSet, args) => {
                match (self.known_int(&args[0]), self.known_int(&args[1])) {
                    (Some(lo), Some(hi)) => hi < lo || (hi as i128 - lo as i128) < FOLD_MAX as i128,
                    _ => false,
                }
            }
            ExprKind::Builtin(Builtin::RangeSetExcl, args) => {
                match (self.known_int(&args[0]), self.known_int(&args[1])) {
                    (Some(lo), Some(hi)) => hi <= lo || hi.abs_diff(lo) <= FOLD_MAX as u64,
                    _ => false,
                }
            }
            _ => false,
        }
    }

    /// The integer `e` is, if it is a literal, a constant, or arithmetic on them that doesn't
    /// fail: what `Heap::arith` would give.
    fn known_int(&self, e: &Expr) -> Option<i64> {
        known_int_with(e, &|id| self.consts.get(id.index())?.as_small())
    }

    /// The value of `e`, a leaf or one for which `is_literal` holds.
    fn literal(&mut self, e: &Expr) -> Word {
        let all = |c: &mut Self, items: &[Expr]| -> Vec<Word> {
            items.iter().map(|item| c.literal(item)).collect()
        };
        match &e.kind {
            ExprKind::Bool(b) => Word::bool(*b),
            ExprKind::BitVec(v) => self.heap.bitvec(*v),
            ExprKind::Float(v) => self.heap.float(*v),
            ExprKind::Rational(r) => self.heap.rational(*r),
            ExprKind::Char(c) => Word::char(*c),
            ExprKind::Str(s) => self.heap.string(s),
            ExprKind::Atom(ty, i) => Word::atom(ty.0, *i),
            ExprKind::Const(id) => self.consts[id.index()],
            ExprKind::Int(_) | ExprKind::Unary(..) | ExprKind::Binary(..) => {
                let n = self.known_int(e).expect("a known integer");
                self.heap.int(n)
            }
            ExprKind::Ctor(ty, i, fields) if fields.is_empty() => Word::ctor(ty.0, *i),
            ExprKind::Ctor(ty, i, fields) => {
                let fields = all(self, fields);
                self.heap.data(Word::ctor(ty.0, *i), &fields)
            }
            ExprKind::Struct(_, fields) | ExprKind::Tuple(fields) => {
                let fields = all(self, fields);
                self.heap.tuple(&fields)
            }
            ExprKind::Set(items) => {
                let mut items = all(self, items);
                self.heap.set(&mut items)
            }
            ExprKind::Seq(items) => {
                let items = all(self, items);
                self.heap.seq(&items)
            }
            ExprKind::Builtin(Builtin::RangeSet, args) => {
                let (lo, hi) = (self.literal(&args[0]), self.literal(&args[1]));
                self.heap.range(lo, hi).expect("a range of at most FOLD_MAX integers")
            }
            ExprKind::Builtin(Builtin::RangeSetExcl, args) => {
                let (lo, hi) = (self.literal(&args[0]), self.literal(&args[1]));
                self.heap.range_excl(lo, hi).expect("a range of at most FOLD_MAX integers")
            }
            kind => unreachable!("not a literal: {kind:?}"),
        }
    }

    fn build(
        &mut self,
        kind: Build,
        first: Option<Word>,
        items: &[Expr],
        scope: &mut Scope,
    ) -> R<Reg> {
        let b = self.builder();
        self.emit(Inst::BuildStart { b });
        if let Some(w) = first {
            let r = self.konst(w);
            self.emit(Inst::BuildPush { b, src: r });
        }
        for item in items {
            let r = self.expr(item, scope)?;
            self.emit(Inst::BuildPush { b, src: r });
        }
        let dst = self.reg();
        self.emit(Inst::BuildFinish { b, dst, kind });
        Ok(dst)
    }

    /// In `x || (FLAG == "mode" && ...)`, the entire right operand is
    /// false when its first guard is false. Dually, a leading true guard
    /// decides a disjunction under `&&`. Never skip a demanded prefix.
    fn short_identity(&mut self, mut right: &Expr, identity: bool) -> bool {
        let chain = if identity { BinOp::Or } else { BinOp::And };
        while let ExprKind::Binary(op, first, _) = &right.kind
            && *op == chain
        {
            right = first;
        }
        let known = match &right.kind {
            ExprKind::Bool(v) => Some(*v),
            ExprKind::Const(id) => self.consts.get(id.index()).and_then(|w| w.as_bool()),
            ExprKind::Binary(op @ (BinOp::Eq | BinOp::Ne), a, b) => {
                let (id, literal) = match (&a.kind, &b.kind) {
                    (ExprKind::Const(id), ExprKind::Str(s))
                    | (ExprKind::Str(s), ExprKind::Const(id)) => (id, s),
                    _ => return false,
                };
                self.consts
                    .get(id.index())
                    .map(|w| (*w == self.heap.string(literal)) == (*op == BinOp::Eq))
            }
            _ => None,
        };
        known == Some(identity)
    }

    fn binary(&mut self, op: BinOp, a: &Expr, b: &Expr, scope: &mut Scope) -> R<Reg> {
        // Fast path 0: unified emptiness / non-emptiness / disjointness checks
        // (`s.is_empty()`, `s == {}`, `s != {}`, `s.len() == 0`, `s.len() > 0`, etc.).
        if let Some((negated, target)) = match_emptiness_binary(op, a, b, self.p)
            && let Some(r) = self.try_emptiness(negated, target, scope)?
        {
            return Ok(r);
        }
        // Fast path 1: tuple/struct literal equality `(a1..ak) == (b1..bk)` (e.g. TLA+'s
        // `UNCHANGED <<...>>`) or `e == (b1..bk)`: compare fields directly without building
        // and interning temporary tuples.
        if matches!(op, BinOp::Eq | BinOp::Ne)
            && let Some(r) = self.try_tuple_eq(op == BinOp::Ne, a, b, scope)?
        {
            return Ok(r);
        }
        // Fast path 2: lazy `a <= b` without constructing intermediate sets, preserving
        // exact build limits, error order, and branchless `Op2::Subset` on plain bitsets.
        if op == BinOp::Subset
            && let Some(r) = self.try_subset(a, b, scope)?
        {
            return Ok(r);
        }
        let Some(then) = after_left(op, a, b) else {
            if op == BinOp::In {
                return self.membership(a, b, scope);
            }
            // `{x} | s`, without building `{x}`: `x` first, so operands are evaluated in order.
            let x = only_element(a).expect("`{x} | s`");
            let (x, s) = (self.expr(x, scope)?, self.expr(b, scope)?);
            let dom = self.set_dom_of(b.ty);
            return Ok(self.op2_hint(Op2::With, s, x, dom));
        };
        // A chain such as `a || b || c` or `a + b + c` nests down its left side as deep as it
        // is long, deeper than wasm's stack holds in some engines (RFD0011). So down that side
        // in a loop, while each level compiles its left operand first, and then each level's
        // own code, the deepest's first: the code the recursion would emit, at each level's
        // span. Stop before a binary node with its own fast path (emptiness / subset) so left
        // operands of `&&`/`||`/`==>` still hit `try_emptiness`.
        let mut levels = vec![(self.span, then)];
        let mut left = a;
        while let ExprKind::Binary(op, a, b) = &left.kind
            && !self.is_literal(left)
            && match_emptiness_binary(*op, a, b, self.p).is_none()
            && *op != BinOp::Subset
            && let Some(then) = after_left(*op, a, b)
        {
            levels.push((left.span, then));
            left = a;
        }
        let span = self.span;
        let outer = scope.projections.len();
        let start = self.code.insts.len();
        let mut x = self.expr(left, scope)?;
        scope.remember_prefix(&self.code.insts[start..]);
        for (at, then) in levels.into_iter().rev() {
            self.span = at;
            x = match then {
                AfterLeft::Short { when, value, right } => {
                    // Keep x, including its evaluation errors, in x || false and x && true.
                    if when == value && self.short_identity(right, !when) {
                        continue;
                    }
                    // `x` decides it when `x == when`, and then the result is `value`.
                    let dst = self.fresh(Word::bool(value));
                    let end = self.label();
                    self.emit(Inst::Test { cond: x, when, to: end });
                    let y = self.expr(right, scope)?;
                    self.emit(Inst::Move { dst, src: y });
                    self.place(end);
                    dst
                }
                AfterLeft::Op2 { op, right } => {
                    let y = self.expr(right, scope)?;
                    let dom = match op {
                        Op2::Union | Op2::Intersect | Op2::Diff | Op2::Subset => {
                            self.set_dom_of(right.ty)
                        }
                        Op2::With | Op2::Without => self.elem_set_dom(right.ty),
                        _ => SetDom::Dynamic,
                    };
                    self.op2_hint(op, x, y, dom)
                }
            };
        }
        scope.projections.truncate(outer);
        self.span = span;
        Ok(x)
    }

    /// Lazy `a <= b` without materializing intermediate sets (`{e1..ek}`, `SetOf`, `elements()`,
    /// `union_all()`, `Range`, `A1 | A2`, `B1 & B2`, `m.keys()`), skipping compile-time literal
    /// LHS and plain set algebra on `AlwaysAtom`/`AlwaysCtor` bitsets where `Op2::Subset` is
    /// already 4 branchless instructions in Cranelift JIT.
    fn try_subset(&mut self, a: &Expr, b: &Expr, scope: &mut Scope) -> R<Option<Reg>> {
        let dom = self.set_dom_of(b.ty);
        // Empty set literal: `{} <= b` is always true (evaluate `b` only if it can fail).
        if let ExprKind::Set(items) = &a.kind
            && items.is_empty()
        {
            if self.hoist.can_fail(b) {
                let _ = self.expr(b, scope)?;
            }
            return Ok(Some(self.konst(Word::TRUE)));
        }
        // Small set literal `{e1, ..., ek} <= b` -> `(e1 in b) && ... && (ek in b)`.
        // Skip when `{e1..ek}` is already a compile-time constant on an always-bitset domain
        // and `b` is plain, where `Op2::Subset(konst, b)` is 4 branchless instructions.
        if let ExprKind::Set(items) = &a.kind
            && items.len() <= 8
            && !(self.is_literal(a) && self.is_always_bitset(b.ty) && !self.is_lazy_set_expr(b))
        {
            let mut item_regs = Vec::with_capacity(items.len());
            for item in items {
                item_regs.push(self.expr(item, scope)?);
            }
            let dst = self.fresh(Word::bool(true));
            let end = self.label();
            if let ExprKind::Builtin(Builtin::Keys, key_args) = &b.kind {
                let probe = self.prepare_map_probe(&key_args[0], scope)?;
                for item_r in item_regs {
                    let hit = self.emit_map_has_key(probe, item_r);
                    let ok = self.label();
                    self.emit(Inst::Test { cond: hit, when: true, to: ok });
                    self.emit(Inst::Const { dst, w: Word::bool(false) });
                    self.emit(Inst::Jump { to: end });
                    self.place(ok);
                }
            } else if matches!(
                b.kind,
                ExprKind::Builtin(Builtin::RangeSet | Builtin::RangeSetExcl, _)
            ) {
                let Some((lo, hi, _, inclusive)) = self.eval_range_checked(b, scope)? else {
                    unreachable!("matched range");
                };
                let hi_op = if inclusive { Op2::Le } else { Op2::Lt };
                for item_r in item_regs {
                    let ge = self.op2(Op2::Le, lo, item_r);
                    let fail = self.label();
                    self.emit(Inst::Test { cond: ge, when: false, to: fail });
                    let le = self.op2(hi_op, item_r, hi);
                    let ok = self.label();
                    self.emit(Inst::Test { cond: le, when: true, to: ok });
                    self.place(fail);
                    self.emit(Inst::Const { dst, w: Word::bool(false) });
                    self.emit(Inst::Jump { to: end });
                    self.place(ok);
                }
            } else {
                let s_reg = self.expr(b, scope)?;
                for item_r in item_regs {
                    let hit = self.op2_hint(Op2::In, item_r, s_reg, dom);
                    let ok = self.label();
                    self.emit(Inst::Test { cond: hit, when: true, to: ok });
                    self.emit(Inst::Const { dst, w: Word::bool(false) });
                    self.emit(Inst::Jump { to: end });
                    self.place(ok);
                }
            }
            self.place(end);
            return Ok(Some(dst));
        }
        // `seq.elements() <= b` -> `all x in seq { x in b }`.
        if let ExprKind::Builtin(Builtin::Elements, args) = &a.kind {
            let seq_reg = self.expr(&args[0], scope)?;
            let b_reg = self.expr(b, scope)?;
            let dst = self.fresh(Word::bool(true));
            let fail = self.label();
            let done = self.label();
            let it = self.code.iters;
            self.code.iters += 1;
            self.emit(Inst::IterStart { it, src: seq_reg });
            self.hint_last(SetDom::NeverBitset);
            let (top, ldone) = (self.label(), self.label());
            let elem = self.reg();
            self.place(top);
            self.emit(Inst::IterNext { it, dst: elem, done: ldone });
            let hit = self.op2_hint(Op2::In, elem, b_reg, dom);
            self.emit(Inst::Test { cond: hit, when: false, to: fail });
            self.emit(Inst::Jump { to: top });
            self.place(ldone);
            self.emit(Inst::Jump { to: done });
            self.place(fail);
            self.emit(Inst::Const { dst, w: Word::bool(false) });
            self.place(done);
            return Ok(Some(dst));
        }
        // `S.union_all() <= b` -> `all t in S { t <= b }`.
        if let ExprKind::Builtin(Builtin::UnionAll, args) = &a.kind {
            let dst = self.fresh(Word::bool(true));
            let fail = self.label();
            let done = self.label();
            let outer_expr = &args[0];
            if !self.is_closed_const_root(outer_expr)
                && let ExprKind::SetOf { binders, filter, value } = &outer_expr.kind
                && self.setof_infallible(binders, filter.as_deref(), value)
            {
                let b_reg = self.expr(b, scope)?;
                let mut inner_scope = scope.clone();
                self.nest_unordered(binders, &[], &mut inner_scope, &mut |c, s| {
                    let skip = c.label();
                    if let Some(f) = filter {
                        let t = c.expr(f, s)?;
                        c.emit(Inst::Test { cond: t, when: false, to: skip });
                    }
                    let inner = c.expr(value, s)?;
                    let ok = c.op2_hint(Op2::Subset, inner, b_reg, dom);
                    c.emit(Inst::Test { cond: ok, when: false, to: fail });
                    c.place(skip);
                    Ok(())
                })?;
            } else {
                let outer_reg = self.expr(outer_expr, scope)?;
                let b_reg = self.expr(b, scope)?;
                let outer_dom = self.set_dom_of(outer_expr.ty);
                let it = self.code.iters;
                self.code.iters += 1;
                self.emit(Inst::IterStart { it, src: outer_reg });
                self.hint_last(outer_dom);
                let (top, ldone) = (self.label(), self.label());
                let inner = self.reg();
                self.place(top);
                self.emit(Inst::IterNext { it, dst: inner, done: ldone });
                let ok = self.op2_hint(Op2::Subset, inner, b_reg, dom);
                self.emit(Inst::Test { cond: ok, when: false, to: fail });
                self.emit(Inst::Jump { to: top });
                self.place(ldone);
            }
            self.emit(Inst::Jump { to: done });
            self.place(fail);
            self.emit(Inst::Const { dst, w: Word::bool(false) });
            self.place(done);
            return Ok(Some(dst));
        }
        // Infallible bounded `SetOf <= b` -> stream `SetOf` checking `value in b`.
        if let ExprKind::SetOf { binders, filter, value } = &a.kind
            && !self.is_closed_const_root(a)
            && self.setof_infallible(binders, filter.as_deref(), value)
        {
            let b_reg = self.expr(b, scope)?;
            let dst = self.fresh(Word::bool(true));
            let fail = self.label();
            let done = self.label();
            self.nest_unordered(binders, &[], scope, &mut |c, s| {
                let skip = c.label();
                if let Some(f) = filter {
                    let t = c.expr(f, s)?;
                    c.emit(Inst::Test { cond: t, when: false, to: skip });
                }
                let v = c.expr(value, s)?;
                let ok = c.op2_hint(Op2::In, v, b_reg, dom);
                c.emit(Inst::Test { cond: ok, when: false, to: fail });
                c.place(skip);
                Ok(())
            })?;
            self.emit(Inst::Jump { to: done });
            self.place(fail);
            self.emit(Inst::Const { dst, w: Word::bool(false) });
            self.place(done);
            return Ok(Some(dst));
        }
        // Range on LHS: `(lo..=hi) <= b` (O(1) if `b` is also a range, else `IterRange`).
        if matches!(a.kind, ExprKind::Builtin(Builtin::RangeSet | Builtin::RangeSetExcl, _)) {
            let Some((lo1, hi1, len1, incl1)) = self.eval_range_checked(a, scope)? else {
                unreachable!("matched range");
            };
            let zero = self.konst(Word::int(0));
            let dst = self.fresh(Word::bool(true));
            let fail = self.label();
            let done = self.label();
            if matches!(b.kind, ExprKind::Builtin(Builtin::RangeSet | Builtin::RangeSetExcl, _)) {
                let Some((lo2, hi2, len2, incl2)) = self.eval_range_checked(b, scope)? else {
                    unreachable!("matched range");
                };
                let e1 = self.op2(Op2::Eq, len1, zero);
                self.emit(Inst::Test { cond: e1, when: true, to: done });
                let e2 = self.op2(Op2::Eq, len2, zero);
                self.emit(Inst::Test { cond: e2, when: true, to: fail });
                let lo_ok = self.op2(Op2::Le, lo2, lo1);
                self.emit(Inst::Test { cond: lo_ok, when: false, to: fail });
                let one = self.konst(Word::int(1));
                let hi1_i = if incl1 { hi1 } else { self.op2(Op2::Sub, hi1, one) };
                let hi2_i = if incl2 { hi2 } else { self.op2(Op2::Sub, hi2, one) };
                let hi_ok = self.op2(Op2::Le, hi1_i, hi2_i);
                self.emit(Inst::Test { cond: hi_ok, when: false, to: fail });
            } else {
                let b_reg = self.expr(b, scope)?;
                let e1 = self.op2(Op2::Eq, len1, zero);
                self.emit(Inst::Test { cond: e1, when: true, to: done });
                let it = self.code.iters;
                self.code.iters += 1;
                self.emit(Inst::IterRange { it, lo: lo1, hi: hi1, inclusive: incl1 });
                let (top, ldone) = (self.label(), self.label());
                let elem = self.reg();
                self.place(top);
                self.emit(Inst::IterNext { it, dst: elem, done: ldone });
                let hit = self.op2_hint(Op2::In, elem, b_reg, dom);
                self.emit(Inst::Test { cond: hit, when: false, to: fail });
                self.emit(Inst::Jump { to: top });
                self.place(ldone);
            }
            self.emit(Inst::Jump { to: done });
            self.place(fail);
            self.emit(Inst::Const { dst, w: Word::bool(false) });
            self.place(done);
            return Ok(Some(dst));
        }
        // `(a1 | a2) <= b` <-> `(a1 <= b) && (a2 <= b)` (skip plain AlwaysAtom/AlwaysCtor).
        if let ExprKind::Binary(BinOp::Union, a1, a2) = &a.kind
            && !(self.is_always_bitset(a.ty)
                && !self.is_lazy_set_expr(a1)
                && !self.is_lazy_set_expr(a2)
                && !self.is_lazy_set_expr(b))
        {
            let a1_reg = self.expr(a1, scope)?;
            let a2_reg = self.expr(a2, scope)?;
            let b_reg = self.expr(b, scope)?;
            let dst = self.fresh(Word::bool(false));
            let done = self.label();
            let ok1 = self.op2_hint(Op2::Subset, a1_reg, b_reg, dom);
            self.emit(Inst::Test { cond: ok1, when: false, to: done });
            let ok2 = self.op2_hint(Op2::Subset, a2_reg, b_reg, dom);
            self.emit(Inst::Move { dst, src: ok2 });
            self.place(done);
            return Ok(Some(dst));
        }
        // `a <= (b1 & b2)` <-> `(a <= b1) && (a <= b2)` (skip plain AlwaysAtom/AlwaysCtor).
        if let ExprKind::Binary(BinOp::Intersect, b1, b2) = &b.kind
            && !(self.is_always_bitset(b.ty)
                && !self.is_lazy_set_expr(a)
                && !self.is_lazy_set_expr(b1)
                && !self.is_lazy_set_expr(b2))
        {
            let a_reg = self.expr(a, scope)?;
            let b1_reg = self.expr(b1, scope)?;
            let b2_reg = self.expr(b2, scope)?;
            let dst = self.fresh(Word::bool(false));
            let done = self.label();
            let ok1 = self.op2_hint(Op2::Subset, a_reg, b1_reg, dom);
            self.emit(Inst::Test { cond: ok1, when: false, to: done });
            let ok2 = self.op2_hint(Op2::Subset, a_reg, b2_reg, dom);
            self.emit(Inst::Move { dst, src: ok2 });
            self.place(done);
            return Ok(Some(dst));
        }
        // `a <= (lo..=hi)` / `a <= (lo..hi)` -> O(1) `a == {} || (lo <= a.min() && a.max() <(=) hi)`.
        if matches!(b.kind, ExprKind::Builtin(Builtin::RangeSet | Builtin::RangeSetExcl, _)) {
            let a_reg = self.expr(a, scope)?;
            let Some((lo, hi, _, inclusive)) = self.eval_range_checked(b, scope)? else {
                unreachable!("matched range");
            };
            let dst = self.fresh(Word::bool(true));
            let fail = self.label();
            let done = self.label();
            let empty = self.konst(Word::EMPTY_SET);
            let is_empty = self.op2(Op2::Eq, a_reg, empty);
            self.emit(Inst::Test { cond: is_empty, when: true, to: done });
            let a_dom = self.set_dom_of(a.ty);
            let min_v = self.op1_hint(Op1::Min, a_reg, a_dom);
            let lo_ok = self.op2(Op2::Le, lo, min_v);
            self.emit(Inst::Test { cond: lo_ok, when: false, to: fail });
            let max_v = self.op1_hint(Op1::Max, a_reg, a_dom);
            let hi_ok = self.op2(if inclusive { Op2::Le } else { Op2::Lt }, max_v, hi);
            self.emit(Inst::Test { cond: hi_ok, when: true, to: done });
            self.place(fail);
            self.emit(Inst::Const { dst, w: Word::bool(false) });
            self.place(done);
            return Ok(Some(dst));
        }
        // `a <= m.keys()` -> `all x in a { m.contains_key(x) }`.
        if let ExprKind::Builtin(Builtin::Keys, key_args) = &b.kind {
            let a_reg = self.expr(a, scope)?;
            let probe = self.prepare_map_probe(&key_args[0], scope)?;
            let dst = self.fresh(Word::bool(true));
            let fail = self.label();
            let done = self.label();
            let a_dom = self.set_dom_of(a.ty);
            let it = self.code.iters;
            self.code.iters += 1;
            self.emit(Inst::IterStart { it, src: a_reg });
            self.hint_last(a_dom);
            let (top, ldone) = (self.label(), self.label());
            let elem = self.reg();
            self.place(top);
            self.emit(Inst::IterNext { it, dst: elem, done: ldone });
            let hit = self.emit_map_has_key(probe, elem);
            self.emit(Inst::Test { cond: hit, when: false, to: fail });
            self.emit(Inst::Jump { to: top });
            self.place(ldone);
            self.emit(Inst::Jump { to: done });
            self.place(fail);
            self.emit(Inst::Const { dst, w: Word::bool(false) });
            self.place(done);
            return Ok(Some(dst));
        }
        Ok(None)
    }

    /// Compiles `(a1..ak) == (b1..bk)` (or `e == (b1..bk)` / `(a1..ak) == e`) without
    /// constructing and interning temporary tuples.
    fn try_tuple_eq(&mut self, ne: bool, a: &Expr, b: &Expr, scope: &mut Scope) -> R<Option<Reg>> {
        // Both states already exist as fields. Comparing them need not build
        // and intern two tuples per edge (in particular for fairness of next).
        // load_field also records the reads and reconstructs a slotted map.
        if let (Some(lhs), Some(rhs)) = (self.state_of(a, scope), self.state_of(b, scope)) {
            let result = self.fresh(Word::bool(ne));
            let different = self.label();
            for i in 0..self.p.state_fields().len() as u32 {
                let x = self.load_field(lhs, i);
                let y = self.load_field(rhs, i);
                let eq = self.op2(Op2::Eq, x, y);
                self.emit(Inst::Test { cond: eq, when: false, to: different });
            }
            self.emit(Inst::Const { dst: result, w: Word::bool(!ne) });
            self.place(different);
            return Ok(Some(result));
        }
        fn fields_of(e: &Expr) -> Option<&[Expr]> {
            match &e.kind {
                ExprKind::Tuple(fs) | ExprKind::Struct(_, fs) if !fs.is_empty() => Some(fs),
                _ => None,
            }
        }
        fn simple_infallible(e: &Expr) -> bool {
            match &e.kind {
                ExprKind::Local(_) | ExprKind::Const(_) | ExprKind::Bool(_) | ExprKind::Int(_) => {
                    true
                }
                ExprKind::Field(inner, _) => simple_infallible(inner),
                _ => false,
            }
        }
        match (fields_of(a), fields_of(b)) {
            (Some(fa), Some(fb)) if fa.len() == fb.len() => {
                let all_simple =
                    fa.iter().all(simple_infallible) && fb.iter().all(simple_infallible);
                if all_simple {
                    let dst = self.fresh(Word::bool(!ne));
                    let end = self.label();
                    for (ea, eb) in fa.iter().zip(fb) {
                        let ra = self.expr(ea, scope)?;
                        let rb = self.expr(eb, scope)?;
                        let eq = self.op2(Op2::Eq, ra, rb);
                        let cont = self.label();
                        self.emit(Inst::Test { cond: eq, when: true, to: cont });
                        self.emit(Inst::Const { dst, w: Word::bool(ne) });
                        self.emit(Inst::Jump { to: end });
                        self.place(cont);
                    }
                    self.place(end);
                    return Ok(Some(dst));
                }
                // Preserve exact left-to-right evaluation of all subexpressions before comparing.
                let mut ra = Vec::with_capacity(fa.len());
                for ea in fa {
                    ra.push(self.expr(ea, scope)?);
                }
                let mut rb = Vec::with_capacity(fb.len());
                for eb in fb {
                    rb.push(self.expr(eb, scope)?);
                }
                let dst = self.fresh(Word::bool(!ne));
                let end = self.label();
                for (x, y) in ra.into_iter().zip(rb) {
                    let eq = self.op2(Op2::Eq, x, y);
                    let cont = self.label();
                    self.emit(Inst::Test { cond: eq, when: true, to: cont });
                    self.emit(Inst::Const { dst, w: Word::bool(ne) });
                    self.emit(Inst::Jump { to: end });
                    self.place(cont);
                }
                self.place(end);
                Ok(Some(dst))
            }
            (Some(fa), None) => {
                let mut ra = Vec::with_capacity(fa.len());
                for ea in fa {
                    ra.push(self.expr(ea, scope)?);
                }
                let rb = self.expr(b, scope)?;
                let dst = self.fresh(Word::bool(!ne));
                let end = self.label();
                for (i, x) in ra.into_iter().enumerate() {
                    let y = self.reg();
                    self.emit(Inst::Field { dst: y, src: rb, index: i as u32 });
                    let eq = self.op2(Op2::Eq, x, y);
                    let cont = self.label();
                    self.emit(Inst::Test { cond: eq, when: true, to: cont });
                    self.emit(Inst::Const { dst, w: Word::bool(ne) });
                    self.emit(Inst::Jump { to: end });
                    self.place(cont);
                }
                self.place(end);
                Ok(Some(dst))
            }
            (None, Some(fb)) => {
                let ra = self.expr(a, scope)?;
                let mut rb = Vec::with_capacity(fb.len());
                for eb in fb {
                    rb.push(self.expr(eb, scope)?);
                }
                let dst = self.fresh(Word::bool(!ne));
                let end = self.label();
                for (i, y) in rb.into_iter().enumerate() {
                    let x = self.reg();
                    self.emit(Inst::Field { dst: x, src: ra, index: i as u32 });
                    let eq = self.op2(Op2::Eq, x, y);
                    let cont = self.label();
                    self.emit(Inst::Test { cond: eq, when: true, to: cont });
                    self.emit(Inst::Const { dst, w: Word::bool(ne) });
                    self.emit(Inst::Jump { to: end });
                    self.place(cont);
                }
                self.place(end);
                Ok(Some(dst))
            }
            _ => Ok(None),
        }
    }

    /// Updates mutable accumulator `best` (initialized to `Word::ABSENT`) with candidate `cand`,
    /// keeping the minimum (`!is_max`) or maximum (`is_max`).
    fn emit_extremum_update(&mut self, is_max: bool, best: Reg, cand: Reg) {
        let absent = self.konst(Word::ABSENT);
        let is_first = self.op2(Op2::Eq, best, absent);
        let take = self.label();
        let keep = self.label();
        self.emit(Inst::Test { cond: is_first, when: true, to: take });
        let cmp = self.op2(if is_max { Op2::Gt } else { Op2::Lt }, cand, best);
        self.emit(Inst::Test { cond: cmp, when: false, to: keep });
        self.place(take);
        self.emit(Inst::Move { dst: best, src: cand });
        self.place(keep);
    }

    /// Emits an empty-set check on `best == Word::ABSENT` raising the exact `min`/`max` error.
    fn emit_extremum_guard(&mut self, is_max: bool, best: Reg) {
        let absent = self.konst(Word::ABSENT);
        let is_empty = self.op2(Op2::Eq, best, absent);
        let ok = self.label();
        self.emit(Inst::Test { cond: is_empty, when: false, to: ok });
        self.fail(if is_max { "max of an empty set" } else { "min of an empty set" });
        self.place(ok);
    }

    /// Lazy `min()` / `max()` on `Range`, `{e1..ek}`, `elements()`, `union_all()`, and `SetOf`
    /// without materializing intermediate sets, preserving exact empty-set error strings,
    /// `MAX_ELEMENTS` checks, and left-to-right / canonical error evaluation order.
    fn try_extremum(&mut self, is_max: bool, set: &Expr, scope: &mut Scope) -> R<Option<Reg>> {
        let empty_msg = if is_max { "max of an empty set" } else { "min of an empty set" };
        let cmp_op = if is_max { Op2::Gt } else { Op2::Lt };
        match &set.kind {
            ExprKind::Builtin(range @ (Builtin::RangeSet | Builtin::RangeSetExcl), bounds) => {
                let inclusive = *range == Builtin::RangeSet;
                let lo = self.expr(&bounds[0], scope)?;
                let hi = self.expr(&bounds[1], scope)?;
                let outer = std::mem::replace(&mut self.span, set.span);
                let len =
                    self.op2(if inclusive { Op2::RangeLen } else { Op2::RangeLenExcl }, lo, hi);
                self.span = outer;
                let zero = self.konst(Word::int(0));
                let is_empty = self.op2(Op2::Eq, len, zero);
                let ok = self.label();
                self.emit(Inst::Test { cond: is_empty, when: false, to: ok });
                self.fail(empty_msg);
                self.place(ok);
                if !is_max {
                    return Ok(Some(lo));
                }
                if inclusive {
                    return Ok(Some(hi));
                }
                let one = self.konst(Word::int(1));
                Ok(Some(self.op2(Op2::Sub, hi, one)))
            }
            ExprKind::Set(items) => {
                if items.is_empty() {
                    self.fail(empty_msg);
                    return Ok(Some(self.fresh(Word::FALSE)));
                }
                if items.len() == 1 {
                    return Ok(Some(self.expr(&items[0], scope)?));
                }
                if self.is_literal(set) {
                    let w = self.literal(set);
                    let ext = if is_max { self.heap.max(w) } else { self.heap.min(w) };
                    if let Ok(v) = ext {
                        return Ok(Some(self.konst(v)));
                    }
                    self.fail(empty_msg);
                    return Ok(Some(self.fresh(Word::FALSE)));
                }
                let first = self.expr(&items[0], scope)?;
                let best = self.reg();
                self.emit(Inst::Move { dst: best, src: first });
                for item in &items[1..] {
                    let v = self.expr(item, scope)?;
                    let better = self.op2(cmp_op, v, best);
                    let keep = self.label();
                    self.emit(Inst::Test { cond: better, when: false, to: keep });
                    self.emit(Inst::Move { dst: best, src: v });
                    self.place(keep);
                }
                Ok(Some(best))
            }
            ExprKind::Builtin(Builtin::Elements, args) => {
                let seq_reg = self.expr(&args[0], scope)?;
                let best = self.fresh(Word::ABSENT);
                let it = self.code.iters;
                self.code.iters += 1;
                self.emit(Inst::IterStart { it, src: seq_reg });
                self.hint_last(SetDom::NeverBitset);
                let (top, done) = (self.label(), self.label());
                let elem = self.reg();
                self.place(top);
                self.emit(Inst::IterNext { it, dst: elem, done });
                self.emit_extremum_update(is_max, best, elem);
                self.emit(Inst::Jump { to: top });
                self.place(done);
                self.emit_extremum_guard(is_max, best);
                Ok(Some(best))
            }
            ExprKind::Builtin(Builtin::UnionAll, args) => {
                let outer_reg = self.expr(&args[0], scope)?;
                let best = self.fresh(Word::ABSENT);
                let empty_set = self.konst(Word::EMPTY_SET);
                let outer_dom = self.set_dom_of(args[0].ty);
                let inner_dom = self.set_dom_of(set.ty);
                let it = self.code.iters;
                self.code.iters += 1;
                self.emit(Inst::IterStart { it, src: outer_reg });
                self.hint_last(outer_dom);
                let (top, done) = (self.label(), self.label());
                let inner = self.reg();
                self.place(top);
                self.emit(Inst::IterNext { it, dst: inner, done });
                let is_empty = self.op2(Op2::Eq, inner, empty_set);
                self.emit(Inst::Test { cond: is_empty, when: true, to: top });
                let cand =
                    self.op1_hint(if is_max { Op1::Max } else { Op1::Min }, inner, inner_dom);
                self.emit_extremum_update(is_max, best, cand);
                self.emit(Inst::Jump { to: top });
                self.place(done);
                self.emit_extremum_guard(is_max, best);
                Ok(Some(best))
            }
            ExprKind::SetOf { binders, filter, value } => {
                if !self.in_const
                    && self.arms.is_none()
                    && self.is_closed_const_root(set)
                    && let Some(w) = self.eval_const_expr(set, scope.locals.len())
                {
                    let ext = if is_max { self.heap.max(w) } else { self.heap.min(w) };
                    if let Ok(v) = ext {
                        return Ok(Some(self.konst(v)));
                    }
                    self.fail(empty_msg);
                    return Ok(Some(self.fresh(Word::FALSE)));
                }
                let single_id = binders.len() == 1
                    && matches!(value.kind, ExprKind::Local(l) if l == binders[0].0);
                let bounded = self.setof_bounded(binders);
                if !bounded && !single_id {
                    return Ok(None);
                }
                let best = self.fresh(Word::ABSENT);
                if single_id {
                    let (local, dom) = &binders[0];
                    let filter_pure = filter.as_ref().is_none_or(|f| !self.hoist.can_fail(f));
                    let done_early = self.label();
                    let count_and_limit = (!bounded).then(|| {
                        (
                            self.fresh(Word::int(0)),
                            self.konst(Word::int(MAX_ELEMENTS as i32)),
                            self.konst(Word::int(1)),
                        )
                    });
                    self.each(dom, scope, |c, scope, elem| {
                        scope.set(*local, Bind::Reg(elem));
                        let skip = c.label();
                        if let Some(f) = filter {
                            let t = c.expr(f, scope)?;
                            c.emit(Inst::Test { cond: t, when: false, to: skip });
                        }
                        if let Some((count, max_el, one)) = count_and_limit {
                            let over = c.op2(Op2::Eq, count, max_el);
                            let ok_lim = c.label();
                            c.emit(Inst::Test { cond: over, when: false, to: ok_lim });
                            let outer_span = std::mem::replace(&mut c.span, set.span);
                            c.fail("this set has more elements than spock builds");
                            c.span = outer_span;
                            c.place(ok_lim);
                            let next_c = c.op2(Op2::Add, count, one);
                            c.emit(Inst::Move { dst: count, src: next_c });
                        }
                        if !is_max {
                            if bounded && filter_pure {
                                c.emit(Inst::Move { dst: best, src: elem });
                                c.emit(Inst::Jump { to: done_early });
                            } else {
                                let absent = c.konst(Word::ABSENT);
                                let is_first = c.op2(Op2::Eq, best, absent);
                                c.emit(Inst::Test { cond: is_first, when: false, to: skip });
                                c.emit(Inst::Move { dst: best, src: elem });
                            }
                        } else {
                            c.emit(Inst::Move { dst: best, src: elem });
                        }
                        c.place(skip);
                        Ok(())
                    })?;
                    self.place(done_early);
                    self.emit_extremum_guard(is_max, best);
                    return Ok(Some(best));
                }
                let pure_body = filter.as_ref().is_none_or(|f| !self.hoist.can_fail(f))
                    && !self.hoist.can_fail(value);
                let mut body = |c: &mut Self, scope: &mut Scope| {
                    let skip = c.label();
                    if let Some(f) = filter {
                        let t = c.expr(f, scope)?;
                        c.emit(Inst::Test { cond: t, when: false, to: skip });
                    }
                    let v = c.expr(value, scope)?;
                    c.emit_extremum_update(is_max, best, v);
                    c.place(skip);
                    Ok(())
                };
                if pure_body {
                    self.nest_unordered(binders, &[], scope, &mut body)?;
                } else {
                    self.nest(binders, scope, &mut body)?;
                }
                self.emit_extremum_guard(is_max, best);
                Ok(Some(best))
            }
            _ => Ok(None),
        }
    }

    /// Jumps to `hit` if built sets `a_reg` and `b_reg` (of type `s_ty`) share any element.
    ///
    /// One `Op2::Disjoint` (never errors, builds nothing, stops at the first shared element):
    /// a bytecode loop probing the larger set with `Op2::In` per element of the smaller was
    /// 0.57-0.80x of building `a & b` on two 40-element `Set<Row>`s (issue #122).
    fn emit_reg_overlap_jump(&mut self, a_reg: Reg, b_reg: Reg, s_ty: Ty, hit: Label) {
        let dom = self.set_dom_of(s_ty);
        let disjoint = self.op2_hint(Op2::Disjoint, a_reg, b_reg, dom);
        self.emit(Inst::Test { cond: disjoint, when: false, to: hit });
    }

    /// Evaluates range bounds and checks `RangeLen`/`RangeLenExcl` at `range_span` (enforcing
    /// exact `MAX_ELEMENTS` errors without building the range), returning `(lo, hi, len, inclusive)`.
    fn eval_range_checked(
        &mut self,
        range_expr: &Expr,
        scope: &mut Scope,
    ) -> R<Option<(Reg, Reg, Reg, bool)>> {
        let (inclusive, bounds) = match &range_expr.kind {
            ExprKind::Builtin(Builtin::RangeSet, args) => (true, args),
            ExprKind::Builtin(Builtin::RangeSetExcl, args) => (false, args),
            _ => return Ok(None),
        };
        let lo = self.expr(&bounds[0], scope)?;
        let hi = self.expr(&bounds[1], scope)?;
        let outer = std::mem::replace(&mut self.span, range_expr.span);
        let len = self.op2(if inclusive { Op2::RangeLen } else { Op2::RangeLenExcl }, lo, hi);
        self.span = outer;
        Ok(Some((lo, hi, len, inclusive)))
    }

    /// Disjointness `(a & b).is_empty()` (`!negated`) or `!(a & b).is_empty()` (`negated`)
    /// without building the intersection set, skipping plain `AlwaysAtom`/`AlwaysCtor` bitsets.
    fn try_disjoint(
        &mut self,
        negated: bool,
        a: &Expr,
        b: &Expr,
        s_ty: Ty,
        scope: &mut Scope,
    ) -> R<Reg> {
        let dom = self.set_dom_of(s_ty);
        // Plain AlwaysAtom / AlwaysCtor bitsets: `Op2::Intersect` + `Eq EMPTY_SET` is ~5 CPU insns.
        if self.is_always_bitset(s_ty) && !self.is_lazy_set_expr(a) && !self.is_lazy_set_expr(b) {
            let a_reg = self.expr(a, scope)?;
            let b_reg = self.expr(b, scope)?;
            let inter = self.op2_hint(Op2::Intersect, a_reg, b_reg, dom);
            let empty = self.konst(Word::EMPTY_SET);
            return Ok(self.op2(if negated { Op2::Ne } else { Op2::Eq }, inter, empty));
        }
        let dst = self.fresh(Word::bool(!negated));
        let hit = self.label();
        let done = self.label();
        // Small non-literal set literals: `{e1..ek} & b` (and `{e1..ek} & {f1..fm}`).
        if let ExprKind::Set(items_a) = &a.kind
            && !self.is_literal(a)
            && items_a.len() <= 8
        {
            let mut a_regs = Vec::with_capacity(items_a.len());
            for item in items_a {
                a_regs.push(self.expr(item, scope)?);
            }
            if let ExprKind::Set(items_b) = &b.kind
                && !self.is_literal(b)
                && items_b.len() <= 8
            {
                let mut b_regs = Vec::with_capacity(items_b.len());
                for item in items_b {
                    b_regs.push(self.expr(item, scope)?);
                }
                for &ar in &a_regs {
                    for &br in &b_regs {
                        let eq = self.op2(Op2::Eq, ar, br);
                        self.emit(Inst::Test { cond: eq, when: true, to: hit });
                    }
                }
            } else {
                let b_reg = self.expr(b, scope)?;
                for ar in a_regs {
                    let mem = self.op2_hint(Op2::In, ar, b_reg, dom);
                    self.emit(Inst::Test { cond: mem, when: true, to: hit });
                }
            }
            self.emit(Inst::Jump { to: done });
            self.place(hit);
            self.emit(Inst::Const { dst, w: Word::bool(negated) });
            self.place(done);
            return Ok(dst);
        }
        // Range on either or both sides (enforcing exact `RangeLen` build-limit checks).
        if matches!(a.kind, ExprKind::Builtin(Builtin::RangeSet | Builtin::RangeSetExcl, _)) {
            let Some((lo1, hi1, len1, incl1)) = self.eval_range_checked(a, scope)? else {
                unreachable!("matched range");
            };
            let zero = self.konst(Word::int(0));
            if matches!(b.kind, ExprKind::Builtin(Builtin::RangeSet | Builtin::RangeSetExcl, _)) {
                let Some((lo2, hi2, len2, incl2)) = self.eval_range_checked(b, scope)? else {
                    unreachable!("matched range");
                };
                let e1 = self.op2(Op2::Eq, len1, zero);
                self.emit(Inst::Test { cond: e1, when: true, to: done });
                let e2 = self.op2(Op2::Eq, len2, zero);
                self.emit(Inst::Test { cond: e2, when: true, to: done });
                let one = self.konst(Word::int(1));
                let hi1_i = if incl1 { hi1 } else { self.op2(Op2::Sub, hi1, one) };
                let hi2_i = if incl2 { hi2 } else { self.op2(Op2::Sub, hi2, one) };
                let c1 = self.op2(Op2::Le, lo1, hi2_i);
                self.emit(Inst::Test { cond: c1, when: false, to: done });
                let c2 = self.op2(Op2::Le, lo2, hi1_i);
                self.emit(Inst::Test { cond: c2, when: true, to: hit });
            } else {
                let b_reg = self.expr(b, scope)?;
                let e1 = self.op2(Op2::Eq, len1, zero);
                self.emit(Inst::Test { cond: e1, when: true, to: done });
                let it = self.code.iters;
                self.code.iters += 1;
                self.emit(Inst::IterStart { it, src: b_reg });
                self.hint_last(dom);
                let (top, ldone) = (self.label(), self.label());
                let elem = self.reg();
                self.place(top);
                self.emit(Inst::IterNext { it, dst: elem, done: ldone });
                let ge = self.op2(Op2::Le, lo1, elem);
                self.emit(Inst::Test { cond: ge, when: false, to: top });
                let hi_ok = self.op2(if incl1 { Op2::Le } else { Op2::Lt }, elem, hi1);
                self.emit(Inst::Test { cond: hi_ok, when: true, to: hit });
                self.emit(Inst::Jump { to: top });
                self.place(ldone);
            }
            self.emit(Inst::Jump { to: done });
            self.place(hit);
            self.emit(Inst::Const { dst, w: Word::bool(negated) });
            self.place(done);
            return Ok(dst);
        }
        if matches!(b.kind, ExprKind::Builtin(Builtin::RangeSet | Builtin::RangeSetExcl, _)) {
            let a_reg = self.expr(a, scope)?;
            let Some((lo2, hi2, len2, incl2)) = self.eval_range_checked(b, scope)? else {
                unreachable!("matched range");
            };
            let zero = self.konst(Word::int(0));
            let e2 = self.op2(Op2::Eq, len2, zero);
            self.emit(Inst::Test { cond: e2, when: true, to: done });
            let it = self.code.iters;
            self.code.iters += 1;
            self.emit(Inst::IterStart { it, src: a_reg });
            self.hint_last(dom);
            let (top, ldone) = (self.label(), self.label());
            let elem = self.reg();
            self.place(top);
            self.emit(Inst::IterNext { it, dst: elem, done: ldone });
            let ge = self.op2(Op2::Le, lo2, elem);
            self.emit(Inst::Test { cond: ge, when: false, to: top });
            let hi_ok = self.op2(if incl2 { Op2::Le } else { Op2::Lt }, elem, hi2);
            self.emit(Inst::Test { cond: hi_ok, when: true, to: hit });
            self.emit(Inst::Jump { to: top });
            self.place(ldone);
            self.emit(Inst::Jump { to: done });
            self.place(hit);
            self.emit(Inst::Const { dst, w: Word::bool(negated) });
            self.place(done);
            return Ok(dst);
        }
        // `seq.elements()` on either side.
        if let ExprKind::Builtin(Builtin::Elements, args) = &a.kind {
            let seq_reg = self.expr(&args[0], scope)?;
            let b_reg = self.expr(b, scope)?;
            let it = self.code.iters;
            self.code.iters += 1;
            self.emit(Inst::IterStart { it, src: seq_reg });
            self.hint_last(SetDom::NeverBitset);
            let (top, ldone) = (self.label(), self.label());
            let elem = self.reg();
            self.place(top);
            self.emit(Inst::IterNext { it, dst: elem, done: ldone });
            let mem = self.op2_hint(Op2::In, elem, b_reg, dom);
            self.emit(Inst::Test { cond: mem, when: true, to: hit });
            self.emit(Inst::Jump { to: top });
            self.place(ldone);
        } else if let ExprKind::Builtin(Builtin::Elements, args) = &b.kind {
            let a_reg = self.expr(a, scope)?;
            let seq_reg = self.expr(&args[0], scope)?;
            let it = self.code.iters;
            self.code.iters += 1;
            self.emit(Inst::IterStart { it, src: seq_reg });
            self.hint_last(SetDom::NeverBitset);
            let (top, ldone) = (self.label(), self.label());
            let elem = self.reg();
            self.place(top);
            self.emit(Inst::IterNext { it, dst: elem, done: ldone });
            let mem = self.op2_hint(Op2::In, elem, a_reg, dom);
            self.emit(Inst::Test { cond: mem, when: true, to: hit });
            self.emit(Inst::Jump { to: top });
            self.place(ldone);
        } else if let ExprKind::Builtin(Builtin::UnionAll, args) = &a.kind {
            let outer_reg = self.expr(&args[0], scope)?;
            let b_reg = self.expr(b, scope)?;
            let outer_dom = self.set_dom_of(args[0].ty);
            let it = self.code.iters;
            self.code.iters += 1;
            self.emit(Inst::IterStart { it, src: outer_reg });
            self.hint_last(outer_dom);
            let (top, ldone) = (self.label(), self.label());
            let inner = self.reg();
            self.place(top);
            self.emit(Inst::IterNext { it, dst: inner, done: ldone });
            self.emit_reg_overlap_jump(inner, b_reg, s_ty, hit);
            self.emit(Inst::Jump { to: top });
            self.place(ldone);
        } else if let ExprKind::Builtin(Builtin::UnionAll, args) = &b.kind {
            let a_reg = self.expr(a, scope)?;
            let outer_dom = Domain::Set(args[0].clone());
            self.each(&outer_dom, scope, |c, _, inner| {
                c.emit_reg_overlap_jump(a_reg, inner, s_ty, hit);
                Ok(())
            })?;
        } else if let ExprKind::SetOf { binders, filter, value } = &a.kind
            && !self.is_closed_const_root(a)
            && self.setof_infallible(binders, filter.as_deref(), value)
        {
            let b_reg = self.expr(b, scope)?;
            self.nest_unordered(binders, &[], scope, &mut |c, scope| {
                let skip = c.label();
                if let Some(f) = filter {
                    let t = c.expr(f, scope)?;
                    c.emit(Inst::Test { cond: t, when: false, to: skip });
                }
                let v = c.expr(value, scope)?;
                let mem = c.op2_hint(Op2::In, v, b_reg, dom);
                c.emit(Inst::Test { cond: mem, when: true, to: hit });
                c.place(skip);
                Ok(())
            })?;
        } else if let ExprKind::SetOf { binders, filter, value } = &b.kind
            && !self.is_closed_const_root(b)
            && self.setof_infallible(binders, filter.as_deref(), value)
        {
            let a_reg = self.expr(a, scope)?;
            self.nest_unordered(binders, &[], scope, &mut |c, scope| {
                let skip = c.label();
                if let Some(f) = filter {
                    let t = c.expr(f, scope)?;
                    c.emit(Inst::Test { cond: t, when: false, to: skip });
                }
                let v = c.expr(value, scope)?;
                let mem = c.op2_hint(Op2::In, v, a_reg, dom);
                c.emit(Inst::Test { cond: mem, when: true, to: hit });
                c.place(skip);
                Ok(())
            })?;
        } else {
            let a_reg = self.expr(a, scope)?;
            let b_reg = self.expr(b, scope)?;
            self.emit_reg_overlap_jump(a_reg, b_reg, s_ty, hit);
        }
        self.emit(Inst::Jump { to: done });
        self.place(hit);
        self.emit(Inst::Const { dst, w: Word::bool(negated) });
        self.place(done);
        Ok(dst)
    }

    /// Emits emptiness (`!negated`) or non-emptiness (`negated`) of collection `s`,
    /// always returning a boolean register.
    fn emit_emptiness(&mut self, negated: bool, s: &Expr, scope: &mut Scope) -> R<Reg> {
        if let Some(r) = self.try_emptiness(negated, s, scope)? {
            return Ok(r);
        }
        let v = self.expr(s, scope)?;
        let dom = self.set_dom_of(s.ty);
        let len = self.op1_hint(Op1::Len, v, dom);
        let zero = self.konst(Word::int(0));
        Ok(self.op2(if negated { Op2::Ne } else { Op2::Eq }, len, zero))
    }

    /// Unified emptiness / non-emptiness lowering for sets (and `elements()`/`keys()`),
    /// eliminating intermediate set construction while skipping plain `AlwaysAtom`/`AlwaysCtor`
    /// bitsets and preserving `can_fail` and `tests/build_limit.rs`.
    fn try_emptiness(&mut self, negated: bool, s: &Expr, scope: &mut Scope) -> R<Option<Reg>> {
        match &s.kind {
            ExprKind::Binary(BinOp::Diff, a, b) => {
                // `(A - B).is_empty() <-> A <= B` (faster on every `SetDom`, including bitsets).
                let sub = self.binary(BinOp::Subset, a, b, scope)?;
                Ok(Some(if negated { self.op1(Op1::Not, sub) } else { sub }))
            }
            ExprKind::Binary(BinOp::Intersect, a, b) => {
                Ok(Some(self.try_disjoint(negated, a, b, s.ty, scope)?))
            }
            ExprKind::Binary(BinOp::Union, a, b) => {
                if self.is_always_bitset(s.ty)
                    && !self.is_lazy_set_expr(a)
                    && !self.is_lazy_set_expr(b)
                {
                    let a_reg = self.expr(a, scope)?;
                    let b_reg = self.expr(b, scope)?;
                    let dom = self.set_dom_of(s.ty);
                    let u = self.op2_hint(Op2::Union, a_reg, b_reg, dom);
                    let empty = self.konst(Word::EMPTY_SET);
                    return Ok(Some(self.op2(if negated { Op2::Ne } else { Op2::Eq }, u, empty)));
                }
                if !self.hoist.can_fail(b) {
                    let a_empty = self.emit_emptiness(false, a, scope)?;
                    let dst = self.fresh(Word::bool(negated));
                    let done = self.label();
                    self.emit(Inst::Test { cond: a_empty, when: false, to: done });
                    let b_res = self.emit_emptiness(negated, b, scope)?;
                    self.emit(Inst::Move { dst, src: b_res });
                    self.place(done);
                    return Ok(Some(dst));
                }
                let a_empty = self.emit_emptiness(false, a, scope)?;
                let b_empty = self.emit_emptiness(false, b, scope)?;
                let dst = self.fresh(Word::bool(negated));
                let done = self.label();
                self.emit(Inst::Test { cond: a_empty, when: false, to: done });
                self.emit(Inst::Test { cond: b_empty, when: false, to: done });
                self.emit(Inst::Const { dst, w: Word::bool(!negated) });
                self.place(done);
                Ok(Some(dst))
            }
            ExprKind::SetOf { binders, filter, value } => {
                if !self.in_const
                    && self.arms.is_none()
                    && self.is_closed_const_root(s)
                    && let Some(w) = self.eval_const_expr(s, scope.locals.len())
                {
                    return Ok(Some(self.konst(Word::bool((w == Word::EMPTY_SET) ^ negated))));
                }
                if !self.setof_bounded(binders) {
                    return Ok(None);
                }
                let value_pure = !self.hoist.can_fail(value);
                if filter.is_none() && value_pure && binders.len() == 1 {
                    match &binders[0].1 {
                        Domain::Set(ds) => {
                            return Ok(Some(self.emit_emptiness(negated, ds, scope)?));
                        }
                        Domain::Type(ty) => {
                            let w = self.type_values(*ty)?;
                            return Ok(Some(
                                self.konst(Word::bool((w == Word::EMPTY_SET) ^ negated)),
                            ));
                        }
                    }
                }
                let dst = self.fresh(Word::bool(!negated));
                if self.setof_infallible(binders, filter.as_deref(), value) {
                    let done = self.label();
                    self.nest_unordered(binders, &[], scope, &mut |c, scope| {
                        let skip = c.label();
                        if let Some(f) = filter {
                            let t = c.expr(f, scope)?;
                            c.emit(Inst::Test { cond: t, when: false, to: skip });
                        }
                        c.emit(Inst::Const { dst, w: Word::bool(negated) });
                        c.emit(Inst::Jump { to: done });
                        c.place(skip);
                        Ok(())
                    })?;
                    self.place(done);
                    return Ok(Some(dst));
                }
                self.nest(binders, scope, &mut |c, scope| {
                    let skip = c.label();
                    if let Some(f) = filter {
                        let t = c.expr(f, scope)?;
                        c.emit(Inst::Test { cond: t, when: false, to: skip });
                    }
                    let _ = c.expr(value, scope)?;
                    c.emit(Inst::Const { dst, w: Word::bool(negated) });
                    c.place(skip);
                    Ok(())
                })?;
                Ok(Some(dst))
            }
            ExprKind::Builtin(Builtin::UnionAll, args) => {
                let dst = self.fresh(Word::bool(!negated));
                let done = self.label();
                let empty_set = self.konst(Word::EMPTY_SET);
                let outer_expr = &args[0];
                if !self.is_closed_const_root(outer_expr)
                    && let ExprKind::SetOf { binders, filter, value } = &outer_expr.kind
                    && self.setof_infallible(binders, filter.as_deref(), value)
                {
                    let mut inner_scope = scope.clone();
                    self.nest_unordered(binders, &[], &mut inner_scope, &mut |c, s| {
                        let skip = c.label();
                        if let Some(f) = filter {
                            let t = c.expr(f, s)?;
                            c.emit(Inst::Test { cond: t, when: false, to: skip });
                        }
                        let inner = c.expr(value, s)?;
                        let is_empty = c.op2(Op2::Eq, inner, empty_set);
                        c.emit(Inst::Test { cond: is_empty, when: true, to: skip });
                        c.emit(Inst::Const { dst, w: Word::bool(negated) });
                        c.emit(Inst::Jump { to: done });
                        c.place(skip);
                        Ok(())
                    })?;
                } else if let ExprKind::Builtin(Builtin::Elements, seq_args) = &outer_expr.kind {
                    let seq_reg = self.expr(&seq_args[0], scope)?;
                    let it = self.code.iters;
                    self.code.iters += 1;
                    self.emit(Inst::IterStart { it, src: seq_reg });
                    self.hint_last(SetDom::NeverBitset);
                    let (top, ldone) = (self.label(), self.label());
                    let inner = self.reg();
                    self.place(top);
                    self.emit(Inst::IterNext { it, dst: inner, done: ldone });
                    let is_empty = self.op2(Op2::Eq, inner, empty_set);
                    self.emit(Inst::Test { cond: is_empty, when: true, to: top });
                    self.emit(Inst::Const { dst, w: Word::bool(negated) });
                    self.emit(Inst::Jump { to: done });
                    self.place(ldone);
                } else {
                    let outer_reg = self.expr(outer_expr, scope)?;
                    let outer_dom = self.set_dom_of(outer_expr.ty);
                    let it = self.code.iters;
                    self.code.iters += 1;
                    self.emit(Inst::IterStart { it, src: outer_reg });
                    self.hint_last(outer_dom);
                    let (top, ldone) = (self.label(), self.label());
                    let inner = self.reg();
                    self.place(top);
                    self.emit(Inst::IterNext { it, dst: inner, done: ldone });
                    let is_empty = self.op2(Op2::Eq, inner, empty_set);
                    self.emit(Inst::Test { cond: is_empty, when: true, to: top });
                    self.emit(Inst::Const { dst, w: Word::bool(negated) });
                    self.emit(Inst::Jump { to: done });
                    self.place(ldone);
                }
                self.place(done);
                Ok(Some(dst))
            }
            ExprKind::Builtin(Builtin::Elements, args) => {
                let seq_reg = self.expr(&args[0], scope)?;
                let len = self.op1_hint(Op1::Len, seq_reg, SetDom::NeverBitset);
                let zero = self.konst(Word::int(0));
                Ok(Some(self.op2(if negated { Op2::Ne } else { Op2::Eq }, len, zero)))
            }
            ExprKind::Builtin(Builtin::Keys, args) => {
                let map_reg = self.expr(&args[0], scope)?;
                let len = self.op1_hint(Op1::Len, map_reg, SetDom::NeverBitset);
                let zero = self.konst(Word::int(0));
                Ok(Some(self.op2(if negated { Op2::Ne } else { Op2::Eq }, len, zero)))
            }
            ExprKind::Builtin(Builtin::RangeSet | Builtin::RangeSetExcl, _) => {
                if let Some(n) = self.known_range_count(s)
                    && n <= MAX_ELEMENTS as u64
                {
                    return Ok(Some(self.konst(Word::bool((n == 0) ^ negated))));
                }
                let Some((_, _, len, _)) = self.eval_range_checked(s, scope)? else {
                    unreachable!("matched range");
                };
                let zero = self.konst(Word::int(0));
                Ok(Some(self.op2(if negated { Op2::Ne } else { Op2::Eq }, len, zero)))
            }
            ExprKind::Builtin(Builtin::Maps, map_args) => {
                let (keys, vals) =
                    (self.expr(&map_args[0], scope)?, self.expr(&map_args[1], scope)?);
                let outer = std::mem::replace(&mut self.span, s.span);
                let len = self.op2(Op2::MapsLen, keys, vals);
                self.span = outer;
                let zero = self.konst(Word::int(0));
                Ok(Some(self.op2(if negated { Op2::Ne } else { Op2::Eq }, len, zero)))
            }
            ExprKind::Builtin(Builtin::Subsets, sub_args) => {
                let src = self.expr(&sub_args[0], scope)?;
                let outer = std::mem::replace(&mut self.span, s.span);
                let len = self.op1(Op1::SubsetsLen, src);
                self.span = outer;
                let zero = self.konst(Word::int(0));
                Ok(Some(self.op2(if negated { Op2::Ne } else { Op2::Eq }, len, zero)))
            }
            ExprKind::Set(items) => {
                for item in items {
                    let _ = self.expr(item, scope)?;
                }
                Ok(Some(self.konst(Word::bool(items.is_empty() ^ negated))))
            }
            _ if matches!(self.p.ty(s.ty), Type::Set(_)) => {
                let v = self.expr(s, scope)?;
                let empty = self.konst(Word::EMPTY_SET);
                Ok(Some(self.op2(if negated { Op2::Ne } else { Op2::Eq }, v, empty)))
            }
            _ => Ok(None),
        }
    }

    /// Membership test `x_reg in Domain::Type(dom_ty)` without materializing `Range` / exact
    /// finite nominal types, falling back to `type_values` when subtyping (`Range` inside a
    /// compound type) makes runtime narrowing necessary.
    fn membership_type(&mut self, x_reg: Reg, dom_ty: Ty) -> R<Reg> {
        match self.p.ty(dom_ty) {
            Type::Bool => Ok(self.konst(Word::TRUE)),
            Type::Range { lo, hi } => {
                let (lo_w, hi_w) = (self.consts[lo.index()], self.consts[hi.index()]);
                // Enforce the exact compile-time range build limit without allocating the range.
                let _ = self.heap.range_len(lo_w, hi_w, true).map_err(|e| e.at(self.span))?;
                let lo_r = self.konst(lo_w);
                let hi_r = self.konst(hi_w);
                let dst = self.op2(Op2::Le, lo_r, x_reg);
                let end = self.label();
                self.emit(Inst::Test { cond: dst, when: false, to: end });
                self.emit(Inst::Op2 { op: Op2::Le, dst, a: x_reg, b: hi_r });
                self.place(end);
                Ok(dst)
            }
            Type::Def(id) => match &self.p.def(*id).kind {
                TypeDefKind::Atoms(_) => Ok(self.konst(Word::TRUE)),
                TypeDefKind::Variant(ctors) if ctors.iter().all(|c| c.fields.is_empty()) => {
                    Ok(self.konst(Word::TRUE))
                }
                _ => {
                    let w = self.type_values(dom_ty)?;
                    let s_reg = self.konst(w);
                    let dom = self.elem_set_dom(dom_ty);
                    Ok(self.op2_hint(Op2::In, x_reg, s_reg, dom))
                }
            },
            _ => {
                let w = self.type_values(dom_ty)?;
                let s_reg = self.konst(w);
                let dom = self.elem_set_dom(dom_ty);
                Ok(self.op2_hint(Op2::In, x_reg, s_reg, dom))
            }
        }
    }

    /// Membership test `x_reg in dom` for either `Domain::Type` or `Domain::Set`.
    fn membership_domain(&mut self, x_reg: Reg, dom: &Domain, scope: &mut Scope) -> R<Reg> {
        match dom {
            Domain::Type(ty) => self.membership_type(x_reg, *ty),
            Domain::Set(ds) => {
                if self.range_or_expr_infallible(ds) {
                    self.membership_reg(x_reg, ds, scope)
                } else {
                    let d_reg = self.expr(ds, scope)?;
                    let d_dom = self.set_dom_of(ds.ty);
                    Ok(self.op2_hint(Op2::In, x_reg, d_reg, d_dom))
                }
            }
        }
    }

    /// O(k) membership test for `x in { Tuple/Struct/Ctor(...) for binders if filter }`
    /// without building the Cartesian product, preserving `MAX_ELEMENTS` and error semantics.
    fn try_cartesian_membership(
        &mut self,
        x_reg: Reg,
        set_span: Span,
        binders: &[(LocalId, Domain)],
        filter: Option<&Expr>,
        value: &Expr,
        scope: &mut Scope,
    ) -> R<Option<Reg>> {
        let (ctor_tag, elems): (Option<Word>, &[Expr]) = match &value.kind {
            ExprKind::Tuple(elems) | ExprKind::Struct(_, elems) => (None, elems),
            ExprKind::Ctor(tid, var, elems) => (Some(Word::ctor(tid.0, *var)), elems),
            _ => return Ok(None),
        };
        if binders.is_empty() || elems.is_empty() {
            return Ok(None);
        }
        if let Some(f) = filter
            && self.hoist.can_fail(f)
        {
            return Ok(None);
        }
        // Map each binder to its first direct field occurrence in `elems`.
        let mut binder_field = Vec::with_capacity(binders.len());
        let mut is_binding_field = vec![false; elems.len()];
        for (local, _) in binders {
            let Some(pos) = elems.iter().enumerate().find_map(|(i, e)| {
                (!is_binding_field[i] && matches!(e.kind, ExprKind::Local(l) if l == *local))
                    .then_some(i)
            }) else {
                return Ok(None);
            };
            binder_field.push(pos);
            is_binding_field[pos] = true;
        }
        // Any non-binding field must be infallible so short-circuiting cannot hide an error.
        for (i, e) in elems.iter().enumerate() {
            if !is_binding_field[i] && self.hoist.can_fail(e) {
                return Ok(None);
            }
        }
        // Every domain must be infallible so short-circuiting cannot hide a domain error.
        for (_, dom) in binders {
            if let Domain::Set(ds) = dom
                && !self.range_or_expr_infallible(ds)
            {
                return Ok(None);
            }
        }
        // Preserve `MAX_ELEMENTS` build-limit errors on multi-binder comprehensions (unless
        // matching the exact legacy unfiltered in-order `Tuple` over independent `Domain::Set`s).
        let binders_independent = binders.iter().enumerate().all(|(idx, (_, dom))| {
            let prev = &binders[..idx];
            let Domain::Set(ds) = dom else { return true };
            let mut dep = false;
            ds.visit(&mut |n| {
                if let ExprKind::Local(l) = n.kind
                    && prev.iter().any(|(pl, _)| *pl == l)
                {
                    dep = true;
                }
            });
            !dep
        });
        let is_legacy_tuple = filter.is_none()
            && matches!(value.kind, ExprKind::Tuple(_))
            && elems.len() == binders.len()
            && elems
                .iter()
                .zip(binders)
                .all(|(e, (l, _))| matches!(e.kind, ExprKind::Local(el) if el == *l))
            && binders_independent
            && binders
                .iter()
                .all(|(_, dom)| matches!(dom, Domain::Set(ds) if !self.hoist.can_fail(ds)));
        let need_runtime_limit_check =
            binders.len() > 1 && !is_legacy_tuple && !self.setof_bounded(binders);
        if need_runtime_limit_check
            && (filter.is_some()
                || !binders_independent
                || binders.iter().any(|(_, dom)| match dom {
                    Domain::Type(_) => false,
                    Domain::Set(ds) => {
                        !matches!(
                            ds.kind,
                            ExprKind::Builtin(Builtin::RangeSet | Builtin::RangeSetExcl, _)
                        ) && self.is_lazy_set_expr(ds)
                    }
                }))
        {
            return Ok(None);
        }
        let dst = self.fresh(Word::bool(false));
        let done = self.label();
        let mut pre_evals: Vec<Option<(Reg, SetDom)>> = Vec::new();
        if need_runtime_limit_check {
            // Exact runtime cardinality check for unfiltered independent Cartesian products:
            // `value` injects every binder into a distinct field, so `|S| == prod |D_i|`.
            // Check zero factors first (so `0 * 50000` returns `false` with no error), then
            // multiply step-by-step with `prod <= MAX_ELEMENTS` (each product <= 2^48 + 2^24,
            // never overflowing `SMALL_MAX`).
            let mut lens = Vec::with_capacity(binders.len());
            pre_evals.reserve(binders.len());
            for (_, dom) in binders {
                match dom {
                    Domain::Type(ty) => {
                        let n = match self.known_type_card(*ty, 0) {
                            Some(c) => c,
                            None => {
                                let w = self.type_values(*ty)?;
                                crate::rt::set_len(self.heap.store, w) as u64
                            }
                        };
                        let clamped = n.min(MAX_ELEMENTS as u64 + 1) as i32;
                        lens.push(self.konst(Word::int(clamped)));
                        pre_evals.push(None);
                    }
                    Domain::Set(ds) => {
                        if let Some(n) = self.known_range_count(ds) {
                            let clamped = n.min(MAX_ELEMENTS as u64 + 1) as i32;
                            lens.push(self.konst(Word::int(clamped)));
                            pre_evals.push(None);
                        } else {
                            let d_reg = self.expr(ds, scope)?;
                            let d_dom = self.set_dom_of(ds.ty);
                            let len = self.op1_hint(Op1::Len, d_reg, d_dom);
                            lens.push(len);
                            pre_evals.push(Some((d_reg, d_dom)));
                        }
                    }
                }
            }
            let zero = self.konst(Word::int(0));
            for &len in &lens {
                let is_zero = self.op2(Op2::Eq, len, zero);
                self.emit(Inst::Test { cond: is_zero, when: true, to: done });
            }
            let limit = self.konst(Word::int(MAX_ELEMENTS as i32));
            let mut prod = lens[0];
            let init_over = self.op2(Op2::Gt, prod, limit);
            let init_ok = self.label();
            self.emit(Inst::Test { cond: init_over, when: false, to: init_ok });
            let outer_span = std::mem::replace(&mut self.span, set_span);
            self.fail("this set has more elements than spock builds");
            self.span = outer_span;
            self.place(init_ok);
            for &len in &lens[1..] {
                prod = self.op2(Op2::Mul, prod, len);
                let over = self.op2(Op2::Gt, prod, limit);
                let ok = self.label();
                self.emit(Inst::Test { cond: over, when: false, to: ok });
                let outer_span = std::mem::replace(&mut self.span, set_span);
                self.fail("this set has more elements than spock builds");
                self.span = outer_span;
                self.place(ok);
            }
        }
        if let Some(tag_w) = ctor_tag {
            let ctor = self.op1(Op1::CtorOf, x_reg);
            let expected = self.konst(tag_w);
            let eq = self.op2(Op2::Eq, ctor, expected);
            self.emit(Inst::Test { cond: eq, when: false, to: done });
        }
        let mut inner_scope = scope.clone();
        for (b_idx, (local, dom)) in binders.iter().enumerate() {
            let f_idx = binder_field[b_idx] as u32;
            let comp = self.reg();
            if ctor_tag.is_some() {
                self.emit(Inst::Payload { dst: comp, src: x_reg, index: f_idx });
            } else {
                self.emit(Inst::Field { dst: comp, src: x_reg, index: f_idx });
            }
            let mem = if let Some((d_reg, d_dom)) = pre_evals.get(b_idx).and_then(|p| *p) {
                self.op2_hint(Op2::In, comp, d_reg, d_dom)
            } else {
                self.membership_domain(comp, dom, &mut inner_scope)?
            };
            self.emit(Inst::Test { cond: mem, when: false, to: done });
            inner_scope.set(*local, Bind::Reg(comp));
        }
        for (f_idx, elem) in elems.iter().enumerate() {
            if is_binding_field[f_idx] {
                continue;
            }
            let comp = self.reg();
            if ctor_tag.is_some() {
                self.emit(Inst::Payload { dst: comp, src: x_reg, index: f_idx as u32 });
            } else {
                self.emit(Inst::Field { dst: comp, src: x_reg, index: f_idx as u32 });
            }
            let expected = self.expr(elem, &mut inner_scope)?;
            let eq = self.op2(Op2::Eq, comp, expected);
            self.emit(Inst::Test { cond: eq, when: false, to: done });
        }
        if let Some(f) = filter {
            let pass = self.expr(f, &mut inner_scope)?;
            self.emit(Inst::Test { cond: pass, when: false, to: done });
        }
        self.emit(Inst::Const { dst, w: Word::bool(true) });
        self.place(done);
        Ok(Some(dst))
    }

    /// `x in s`, without building `s` when it is a range or the subsets of a set.
    fn membership(&mut self, x: &Expr, s: &Expr, scope: &mut Scope) -> R<Reg> {
        let x_reg = self.expr(x, scope)?;
        self.membership_reg(x_reg, s, scope)
    }

    fn membership_reg(&mut self, x_reg: Reg, s: &Expr, scope: &mut Scope) -> R<Reg> {
        match &s.kind {
            ExprKind::SetOf { binders, filter, value } => {
                // Single-binder identity `SetOf`: `x in { y for y in D if P(y) } <-> x in D && P(x)`
                // in O(1) when bounded and `P` cannot fail (preserving `comprehension_filter_counterexample`).
                if binders.len() == 1
                    && matches!(value.kind, ExprKind::Local(l) if l == binders[0].0)
                    && self.setof_bounded(binders)
                    && filter.as_ref().is_none_or(|f| !self.hoist.can_fail(f))
                    && !(self.is_closed_const_root(s) && self.is_always_bitset(s.ty))
                {
                    let (local, dom) = &binders[0];
                    let in_dom = self.membership_domain(x_reg, dom, scope)?;
                    if let Some(f) = filter {
                        let dst = self.fresh(Word::bool(false));
                        let done = self.label();
                        self.emit(Inst::Test { cond: in_dom, when: false, to: done });
                        let mut inner_scope = scope.clone();
                        inner_scope.set(*local, Bind::Reg(x_reg));
                        let pass = self.expr(f, &mut inner_scope)?;
                        self.emit(Inst::Move { dst, src: pass });
                        self.place(done);
                        return Ok(dst);
                    }
                    return Ok(in_dom);
                }
                // Cartesian product membership: `x in { Tuple/Struct/Ctor(...) for ... if P }`
                // checks each component directly in O(k) instead of building the product.
                if let Some(dst) = self.try_cartesian_membership(
                    x_reg,
                    s.span,
                    binders,
                    filter.as_deref(),
                    value,
                    scope,
                )? {
                    return Ok(dst);
                }
                // Membership consumes the completed set. Short circuit only
                // when all its elements, domains, filters, and build limits are total.
                if self.is_closed_const_root(s)
                    || !self.setof_infallible(binders, filter.as_deref(), value)
                {
                    let dom = self.set_dom_of(s.ty);
                    let sv = self.expr(s, scope)?;
                    return Ok(self.op2_hint(Op2::In, x_reg, sv, dom));
                }
                let dst = self.fresh(Word::bool(false));
                let found = self.label();
                self.nest_unordered(binders, &[], scope, &mut |c, scope| {
                    let skip = c.label();
                    if let Some(f) = filter {
                        let t = c.expr(f, scope)?;
                        c.emit(Inst::Test { cond: t, when: false, to: skip });
                    }
                    let v = c.expr(value, scope)?;
                    let eq = c.op2(Op2::Eq, v, x_reg);
                    c.emit(Inst::Test { cond: eq, when: false, to: skip });
                    c.emit(Inst::Const { dst, w: Word::bool(true) });
                    c.emit(Inst::Jump { to: found });
                    c.place(skip);
                    Ok(())
                })?;
                self.place(found);
                Ok(dst)
            }
            ExprKind::Binary(op @ (BinOp::Union | BinOp::Intersect | BinOp::Diff), a, b)
                if !(self.is_always_bitset(s.ty)
                    && !self.is_lazy_set_expr(a)
                    && !self.is_lazy_set_expr(b)) =>
            {
                let dom = self.set_dom_of(s.ty);
                let in_a = if !self.hoist.can_fail(a) {
                    self.membership_reg(x_reg, a, scope)?
                } else {
                    let a_reg = self.expr(a, scope)?;
                    self.op2_hint(Op2::In, x_reg, a_reg, dom)
                };
                let short_when = *op == BinOp::Union;
                let dst = self.fresh(Word::bool(short_when));
                let done = self.label();
                if !self.hoist.can_fail(b) {
                    self.emit(Inst::Test { cond: in_a, when: short_when, to: done });
                    let in_b = self.membership_reg(x_reg, b, scope)?;
                    let res_b = if *op == BinOp::Diff { self.op1(Op1::Not, in_b) } else { in_b };
                    self.emit(Inst::Move { dst, src: res_b });
                } else {
                    // Evaluate `b` unconditionally so any error / build limit in `b` still fires.
                    let b_reg = self.expr(b, scope)?;
                    self.emit(Inst::Test { cond: in_a, when: short_when, to: done });
                    let in_b = self.op2_hint(Op2::In, x_reg, b_reg, dom);
                    let res_b = if *op == BinOp::Diff { self.op1(Op1::Not, in_b) } else { in_b };
                    self.emit(Inst::Move { dst, src: res_b });
                }
                self.place(done);
                Ok(dst)
            }
            ExprKind::Builtin(Builtin::Keys, args) => {
                let probe = self.prepare_map_probe(&args[0], scope)?;
                Ok(self.emit_map_has_key(probe, x_reg))
            }
            ExprKind::Call(f, args)
                if !self.in_const
                    && self.arms.is_none()
                    && self.inlined < MAX_INLINED
                    && !self.p.fns[f.index()].recursive
                    && !self.p.fns[f.index()].name.starts_with("$rel_")
                    && !(self.cur_memo.is_some()
                        && self.costly(&self.p.fns[f.index()].body)
                        && (args.is_empty()
                            || (args.len() == 1
                                && self.state_of(&args[0], scope) == Some(Src::Cur))))
                    && !(args.iter().all(|a| self.is_closed_const_root(a))
                        && self.is_closed_const_root(s))
                    && self.is_lazy_set_expr(&self.p.fns[f.index()].body) =>
            {
                let func = &self.p.fns[f.index()];
                let mut inner_scope = Scope::new(func.locals.len());
                for (i, arg) in args.iter().enumerate() {
                    let bind = self.bind_value(arg, scope)?;
                    inner_scope.set(LocalId(i as u32), bind);
                }
                self.inlined += 1;
                let res = self.membership_reg(x_reg, &func.body, &mut inner_scope);
                self.inlined -= 1;
                res
            }
            ExprKind::Builtin(Builtin::RangeSet, args) => {
                let (lo, hi) = (self.expr(&args[0], scope)?, self.expr(&args[1], scope)?);
                let dst = self.op2(Op2::Le, lo, x_reg);
                let end = self.label();
                self.emit(Inst::Test { cond: dst, when: false, to: end });
                self.emit(Inst::Op2 { op: Op2::Le, dst, a: x_reg, b: hi });
                self.place(end);
                Ok(dst)
            }
            ExprKind::Builtin(Builtin::RangeSetExcl, args) => {
                let (lo, hi) = (self.expr(&args[0], scope)?, self.expr(&args[1], scope)?);
                let dst = self.op2(Op2::Le, lo, x_reg);
                let end = self.label();
                self.emit(Inst::Test { cond: dst, when: false, to: end });
                self.emit(Inst::Op2 { op: Op2::Lt, dst, a: x_reg, b: hi });
                self.place(end);
                Ok(dst)
            }
            ExprKind::Builtin(Builtin::Elements, args) => {
                let seq_reg = self.expr(&args[0], scope)?;
                let dst = self.fresh(Word::bool(false));
                let found = self.label();
                let it = self.code.iters;
                self.code.iters += 1;
                self.emit(Inst::IterStart { it, src: seq_reg });
                self.hint_last(SetDom::NeverBitset);
                let (top, done) = (self.label(), self.label());
                let elem = self.reg();
                self.place(top);
                self.emit(Inst::IterNext { it, dst: elem, done });
                let eq = self.op2(Op2::Eq, elem, x_reg);
                self.emit(Inst::Test { cond: eq, when: false, to: top });
                self.emit(Inst::Const { dst, w: Word::bool(true) });
                self.emit(Inst::Jump { to: found });
                self.place(done);
                self.place(found);
                Ok(dst)
            }
            ExprKind::Builtin(Builtin::UnionAll, args) => {
                let dst = self.fresh(Word::bool(false));
                let found = self.label();
                let inner_dom = self.set_dom_of(s.ty);
                let outer_expr = &args[0];
                if !self.is_closed_const_root(outer_expr)
                    && let ExprKind::SetOf { binders, filter, value } = &outer_expr.kind
                    && self.setof_infallible(binders, filter.as_deref(), value)
                {
                    let mut inner_scope = scope.clone();
                    self.nest_unordered(binders, &[], &mut inner_scope, &mut |c, s_scope| {
                        let skip = c.label();
                        if let Some(f) = filter {
                            let t = c.expr(f, s_scope)?;
                            c.emit(Inst::Test { cond: t, when: false, to: skip });
                        }
                        let hit = if c.is_lazy_set_expr(value) && !c.hoist.can_fail(value) {
                            c.membership_reg(x_reg, value, s_scope)?
                        } else {
                            let inner = c.expr(value, s_scope)?;
                            c.op2_hint(Op2::In, x_reg, inner, inner_dom)
                        };
                        c.emit(Inst::Test { cond: hit, when: false, to: skip });
                        c.emit(Inst::Const { dst, w: Word::bool(true) });
                        c.emit(Inst::Jump { to: found });
                        c.place(skip);
                        Ok(())
                    })?;
                } else if let ExprKind::Builtin(Builtin::Elements, seq_args) = &outer_expr.kind {
                    let seq_reg = self.expr(&seq_args[0], scope)?;
                    let it = self.code.iters;
                    self.code.iters += 1;
                    self.emit(Inst::IterStart { it, src: seq_reg });
                    self.hint_last(SetDom::NeverBitset);
                    let (top, done) = (self.label(), self.label());
                    let inner = self.reg();
                    self.place(top);
                    self.emit(Inst::IterNext { it, dst: inner, done });
                    let hit = self.op2_hint(Op2::In, x_reg, inner, inner_dom);
                    self.emit(Inst::Test { cond: hit, when: false, to: top });
                    self.emit(Inst::Const { dst, w: Word::bool(true) });
                    self.emit(Inst::Jump { to: found });
                    self.place(done);
                } else {
                    let outer_reg = self.expr(outer_expr, scope)?;
                    let outer_dom = self.set_dom_of(outer_expr.ty);
                    let it = self.code.iters;
                    self.code.iters += 1;
                    self.emit(Inst::IterStart { it, src: outer_reg });
                    self.hint_last(outer_dom);
                    let (top, done) = (self.label(), self.label());
                    let inner = self.reg();
                    self.place(top);
                    self.emit(Inst::IterNext { it, dst: inner, done });
                    let hit = self.op2_hint(Op2::In, x_reg, inner, inner_dom);
                    self.emit(Inst::Test { cond: hit, when: false, to: top });
                    self.emit(Inst::Const { dst, w: Word::bool(true) });
                    self.emit(Inst::Jump { to: found });
                    self.place(done);
                }
                self.place(found);
                Ok(dst)
            }
            ExprKind::Builtin(Builtin::Subsets, args) => {
                let t = self.expr(&args[0], scope)?;
                let dom = self.set_dom_of(args[0].ty);
                Ok(self.op2_hint(Op2::Subset, x_reg, t, dom))
            }
            ExprKind::Builtin(Builtin::Maps, args) => {
                let (keys, vals) = (self.expr(&args[0], scope)?, self.expr(&args[1], scope)?);
                let dst = self.reg();
                self.emit(Inst::Op3 { op: Op3::InMaps, dst, a: x_reg, b: keys, c: vals });
                Ok(dst)
            }
            _ => {
                let dom = self.set_dom_of(s.ty);
                let s = self.expr(s, scope)?;
                Ok(self.op2_hint(Op2::In, x_reg, s, dom))
            }
        }
    }

    /// Counts a single-binder identity `SetOf` (`{ x for x in D if P(x) }.len()` or `S.count(p)`,
    /// possibly wrapped in `let` bindings from HOF lowering) in a loop without materializing the
    /// set, preserving exact filter evaluation order and `MAX_ELEMENTS` build-limit errors.
    fn try_setof_len(&mut self, set: &Expr, scope: &mut Scope) -> R<Option<Reg>> {
        // Check before emitting any `let` prelude bindings so fallback never double-evaluates.
        let mut cursor = set;
        while let ExprKind::Let { body, .. } = &cursor.kind {
            cursor = body;
        }
        let ExprKind::SetOf { binders, .. } = &cursor.kind else {
            return Ok(None);
        };
        if binders.len() != 1 {
            return Ok(None);
        }
        let ExprKind::SetOf { value, .. } = &cursor.kind else {
            unreachable!();
        };
        if !matches!(value.kind, ExprKind::Local(l) if l == binders[0].0) {
            return Ok(None);
        }
        let mut inner_scope = scope.clone();
        let mut expr = set;
        while let ExprKind::Let { local, value: let_val, body } = &expr.kind {
            let bind = self.bind_value(let_val, &mut inner_scope)?;
            inner_scope.set(*local, bind);
            expr = body;
        }
        let ExprKind::SetOf { binders, filter, .. } = &expr.kind else {
            unreachable!("verified above");
        };
        if !self.in_const
            && self.arms.is_none()
            && self.is_closed_const_root(expr)
            && let Some(w) = self.eval_const_expr(expr, inner_scope.locals.len())
        {
            let n = crate::rt::set_len(self.heap.store, w) as i64;
            let nw = self.heap.int(n);
            return Ok(Some(self.konst(nw)));
        }
        let (local, dom) = &binders[0];
        if filter.is_none() {
            if !is_streamed(dom) {
                return match dom {
                    Domain::Set(ds) => {
                        let s = self.expr(ds, &mut inner_scope)?;
                        let s_dom = self.set_dom_of(ds.ty);
                        Ok(Some(self.op1_hint(Op1::Len, s, s_dom)))
                    }
                    Domain::Type(ty) => {
                        let w = self.type_values(*ty)?;
                        let n = crate::rt::set_len(self.heap.store, w) as i64;
                        let nw = self.heap.int(n);
                        Ok(Some(self.konst(nw)))
                    }
                };
            }
            if let Some(n) = self.known_domain_max_len(dom)
                && n <= MAX_ELEMENTS as u64
            {
                let nw = self.heap.int(n as i64);
                return Ok(Some(self.konst(nw)));
            }
        }
        let bounded = self.setof_bounded(binders);
        let count = self.fresh(Word::int(0));
        let one = self.konst(Word::int(1));
        let max_el = (!bounded).then(|| self.konst(Word::int(MAX_ELEMENTS as i32)));
        let setof_span = expr.span;
        self.each(dom, &mut inner_scope, |c, scope, elem| {
            scope.set(*local, Bind::Reg(elem));
            let skip = c.label();
            if let Some(f) = filter {
                let t = c.expr(f, scope)?;
                c.emit(Inst::Test { cond: t, when: false, to: skip });
            }
            if let Some(max_el) = max_el {
                let over = c.op2(Op2::Eq, count, max_el);
                let ok_lim = c.label();
                c.emit(Inst::Test { cond: over, when: false, to: ok_lim });
                let outer = std::mem::replace(&mut c.span, setof_span);
                c.fail("this set has more elements than spock builds");
                c.span = outer;
                c.place(ok_lim);
            }
            let next = c.op2(Op2::Add, count, one);
            c.emit(Inst::Move { dst: count, src: next });
            c.place(skip);
            Ok(())
        })?;
        Ok(Some(count))
    }

    fn builtin(&mut self, b: Builtin, args: &[Expr], ret_ty: Ty, scope: &mut Scope) -> R<Reg> {
        if let (Builtin::HasKey, [map, key]) = (b, args)
            && let Some((src, field)) = self.map_field_of(map, scope)
        {
            let key = self.expr(key, scope)?;
            let dst = self.reg();
            self.read(src, field);
            self.emit(Inst::HasSlot { dst, src, field, key });
            return Ok(dst);
        }
        // How many elements a range has is its bounds' to say: the set isn't built to be
        // counted, though one too large to build is the same error, where the range is. A
        // loop that counts a range each time round kept every one it built (128 MB each at
        // 2^24 elements) until the check ended.
        if let (Builtin::Len, [set]) = (b, args) {
            match &set.kind {
                ExprKind::Builtin(range @ (Builtin::RangeSet | Builtin::RangeSetExcl), bounds) => {
                    let (lo, hi) = (self.expr(&bounds[0], scope)?, self.expr(&bounds[1], scope)?);
                    let op =
                        if *range == Builtin::RangeSet { Op2::RangeLen } else { Op2::RangeLenExcl };
                    let outer = std::mem::replace(&mut self.span, set.span);
                    let dst = self.op2(op, lo, hi);
                    self.span = outer;
                    return Ok(dst);
                }
                ExprKind::Builtin(Builtin::Maps, map_args) => {
                    let (keys, vals) =
                        (self.expr(&map_args[0], scope)?, self.expr(&map_args[1], scope)?);
                    let outer = std::mem::replace(&mut self.span, set.span);
                    let dst = self.op2(Op2::MapsLen, keys, vals);
                    self.span = outer;
                    return Ok(dst);
                }
                ExprKind::Builtin(Builtin::Subsets, sub_args) => {
                    let src = self.expr(&sub_args[0], scope)?;
                    let outer = std::mem::replace(&mut self.span, set.span);
                    let dst = self.op1(Op1::SubsetsLen, src);
                    self.span = outer;
                    return Ok(dst);
                }
                ExprKind::Builtin(Builtin::Keys, key_args) => {
                    let map = self.expr(&key_args[0], scope)?;
                    return Ok(self.op1_hint(Op1::Len, map, SetDom::NeverBitset));
                }
                ExprKind::SetOf { .. } | ExprKind::Let { .. } => {
                    if let Some(r) = self.try_setof_len(set, scope)? {
                        return Ok(r);
                    }
                }
                _ => {}
            }
        }
        if let (ext @ (Builtin::Min | Builtin::Max), [set]) = (b, args)
            && let Some(r) = self.try_extremum(ext == Builtin::Max, set, scope)?
        {
            return Ok(r);
        }
        if let Builtin::Contract { owner, post } = b {
            let cond = self.expr(&args[0], scope)?;
            let passed = self.label();
            self.emit(Inst::Test { cond, when: true, to: passed });
            // Only materialize the receiver and other diagnostic values on failure.
            // The validation pass restricts these arguments to already bound locals.
            let values =
                args[1..].iter().map(|a| Ok((self.expr(a, scope)?, a.ty))).collect::<R<_>>()?;
            let message = self.code.messages.len() as u32;
            self.code.messages.push(crate::code::Failure::Contract {
                name: owner.name(self.p).to_owned(),
                post,
                values,
            });
            self.emit(Inst::Fail { message });
            self.place(passed);
            return Ok(cond);
        }
        let regs: Vec<Reg> = args.iter().map(|a| self.expr(a, scope)).collect::<R<_>>()?;
        let arg = |i: usize| regs[i];
        Ok(match b {
            Builtin::Contract { .. } => unreachable!(),
            Builtin::Len => {
                let dom = self.set_dom_of(args[0].ty);
                self.op1_hint(Op1::Len, arg(0), dom)
            }
            Builtin::Keys => self.op1(Op1::Keys, arg(0)),
            Builtin::HasKey => self.op2(Op2::HasKey, arg(0), arg(1)),
            Builtin::Remove => self.op2(Op2::Remove, arg(0), arg(1)),
            Builtin::RangeSet => self.op2(Op2::Range, arg(0), arg(1)),
            Builtin::RangeSetExcl => self.op2(Op2::RangeExcl, arg(0), arg(1)),
            Builtin::UnionAll => self.op1(Op1::UnionAll, arg(0)),
            Builtin::Subsets => self.op1(Op1::Subsets, arg(0)),
            Builtin::Maps => self.op2(Op2::Maps, arg(0), arg(1)),
            Builtin::Push => self.op2(Op2::Push, arg(0), arg(1)),
            Builtin::Head => self.op1(Op1::Head, arg(0)),
            Builtin::Tail => self.op1(Op1::Tail, arg(0)),
            Builtin::Slice => {
                let dst = self.reg();
                self.emit(Inst::Op3 { op: Op3::Slice, dst, a: arg(0), b: arg(1), c: arg(2) });
                dst
            }
            Builtin::Elements => self.op1(Op1::Elements, arg(0)),
            Builtin::Min => {
                let dom = self.set_dom_of(args[0].ty);
                self.op1_hint(Op1::Min, arg(0), dom)
            }
            Builtin::Max => {
                let dom = self.set_dom_of(args[0].ty);
                self.op1_hint(Op1::Max, arg(0), dom)
            }
            Builtin::ToNat => self.op1(Op1::ToNat, arg(0)),
            Builtin::BitVec(op) => {
                let dst = self.reg();
                self.emit(Inst::BitVec { op, dst, a: arg(0), b: regs.get(1).copied() });
                dst
            }
            Builtin::Float(op) => {
                let dst = self.reg();
                self.emit(Inst::Float { op, dst, a: arg(0), b: regs.get(1).copied() });
                dst
            }
            Builtin::Rational(op) => {
                let dst = self.reg();
                self.emit(Inst::Rational { op, dst, a: arg(0), b: regs.get(1).copied() });
                dst
            }
            Builtin::Text(op) => {
                let dst = self.reg();
                let option_ty = match self.p.ty(ret_ty) {
                    Type::Def(id) => Some(id.0),
                    _ => None,
                };
                self.emit(Inst::Text {
                    op,
                    dst,
                    a: arg(0),
                    b: regs.get(1).copied(),
                    c: regs.get(2).copied(),
                    option_ty,
                });
                dst
            }
        })
    }

    /// Constructor-destructor fusion (deforestation) for `Option` / `Result` / `?` and
    /// simple enum matches: when `scrutinee` directly yields `Ctor(...)` (possibly through
    /// `let`, an inlined non-recursive helper call, or a 2-arm `if/else` like `if ok { Ok(v) }
    /// else { Err(e) }`), dispatch directly to the matching arm without heap-allocating the
    /// intermediate `Data` constructor.
    fn try_deforest_match(
        &mut self,
        scrutinee: &Expr,
        arms: &[(Pattern, Expr)],
        scope: &mut Scope,
    ) -> R<Option<Reg>> {
        let simple_arms = arms.iter().all(|(p, _)| match p {
            Pattern::Wild => true,
            Pattern::Ctor(_, _, sub) => {
                sub.iter().all(|s| matches!(s, Pattern::Bind(_) | Pattern::Wild))
            }
            _ => false,
        });
        if !simple_arms || !self.can_deforest_ctor(scrutinee, arms.len() <= 2, 0) {
            return Ok(None);
        }
        let dst = self.reg();
        self.emit_deforest_match(scrutinee, None, arms, scope, dst)?;
        Ok(Some(dst))
    }

    fn can_deforest_ctor(&self, e: &Expr, allow_if: bool, depth: usize) -> bool {
        if depth > 6 {
            return false;
        }
        match &e.kind {
            ExprKind::Ctor(..) => true,
            ExprKind::Let { body, .. } => self.can_deforest_ctor(body, allow_if, depth + 1),
            ExprKind::If { then, otherwise, .. } if allow_if => {
                // Only branch-split once so nested `if`s cannot duplicate arm code exponentially.
                self.can_deforest_ctor(then, false, depth + 1)
                    && self.can_deforest_ctor(otherwise, false, depth + 1)
            }
            ExprKind::Call(f, _) => {
                let func = &self.p.fns[f.index()];
                !func.recursive
                    && self.inlined + depth < MAX_INLINED
                    && self.can_deforest_ctor(&func.body, allow_if, depth + 1)
            }
            _ => false,
        }
    }

    fn emit_deforest_match(
        &mut self,
        scrutinee: &Expr,
        mut scr_scope: Option<&mut Scope>,
        arms: &[(Pattern, Expr)],
        arm_scope: &mut Scope,
        dst: Reg,
    ) -> R<()> {
        match &scrutinee.kind {
            ExprKind::Ctor(tid, var, fields) => {
                // Evaluate every payload field strictly left-to-right (preserving any eval error).
                let mut binds = Vec::with_capacity(fields.len());
                for f in fields {
                    let s = match scr_scope.as_deref_mut() {
                        Some(s) => s,
                        None => arm_scope,
                    };
                    binds.push(self.bind_value(f, s)?);
                }
                for (pat, arm) in arms {
                    match pat {
                        Pattern::Wild => {
                            let r = self.expr(arm, arm_scope)?;
                            self.emit(Inst::Move { dst, src: r });
                            return Ok(());
                        }
                        Pattern::Ctor(pt, pv, sub) if pt == tid && pv == var => {
                            let mut branch_scope = arm_scope.clone();
                            for (sp, bind) in sub.iter().zip(binds) {
                                if let Pattern::Bind(l) = sp {
                                    branch_scope.set(*l, bind);
                                }
                            }
                            let r = self.expr(arm, &mut branch_scope)?;
                            self.emit(Inst::Move { dst, src: r });
                            return Ok(());
                        }
                        _ => {}
                    }
                }
                self.fail("no arm of the match matched");
                Ok(())
            }
            ExprKind::Let { local, value, body } => {
                if let Some(s) = scr_scope {
                    let mut next_scr = s.clone();
                    let bind = self.bind_value(value, &mut next_scr)?;
                    next_scr.set(*local, bind);
                    self.emit_deforest_match(body, Some(&mut next_scr), arms, arm_scope, dst)
                } else {
                    let mut next_arm = arm_scope.clone();
                    let bind = self.bind_value(value, &mut next_arm)?;
                    next_arm.set(*local, bind);
                    self.emit_deforest_match(body, None, arms, &mut next_arm, dst)
                }
            }
            ExprKind::If { cond, then, otherwise } => {
                let c = {
                    let s = match scr_scope.as_deref_mut() {
                        Some(s) => s,
                        None => arm_scope,
                    };
                    self.expr(cond, s)?
                };
                let (other, end) = (self.label(), self.label());
                self.emit(Inst::Test { cond: c, when: false, to: other });
                let mut then_arm = arm_scope.clone();
                let mut then_scr = scr_scope.as_deref().cloned();
                self.emit_deforest_match(then, then_scr.as_mut(), arms, &mut then_arm, dst)?;
                self.emit(Inst::Jump { to: end });
                self.place(other);
                let mut else_arm = arm_scope.clone();
                let mut else_scr = scr_scope.as_deref().cloned();
                self.emit_deforest_match(otherwise, else_scr.as_mut(), arms, &mut else_arm, dst)?;
                self.place(end);
                Ok(())
            }
            ExprKind::Call(f, args) => {
                let func = &self.p.fns[f.index()];
                let mut inner = Scope::new(func.locals.len());
                for (idx, arg) in args.iter().enumerate() {
                    let s = match scr_scope.as_deref_mut() {
                        Some(s) => s,
                        None => arm_scope,
                    };
                    let bind = self.bind_value(arg, s)?;
                    inner.set(LocalId(idx as u32), bind);
                }
                self.inlined += 1;
                let res =
                    self.emit_deforest_match(&func.body, Some(&mut inner), arms, arm_scope, dst);
                self.inlined -= 1;
                res
            }
            _ => unreachable!("checked by can_deforest_ctor"),
        }
    }

    /// Compiles recursive set max/min folds (e.g. PaxosCommit's `maximum_max`) into O(1)
    /// `Op1::Max` / `Op1::Min` combined with the empty-set base value.
    #[allow(clippy::too_many_arguments)]
    fn try_set_extremum_fold(
        &mut self,
        f: FnId,
        args: &[Expr],
        s_idx: usize,
        s_local: LocalId,
        base_expr: &Expr,
        otherwise: &Expr,
        scope: &mut Scope,
    ) -> R<Option<Reg>> {
        let func = &self.p.fns[f.index()];
        let is_choose_s = |e: &Expr| {
            matches!(
                &e.kind,
                ExprKind::Choose { domain, body, .. }
                    if matches!(body.kind, ExprKind::Bool(true))
                        && matches!(domain.as_ref(), Domain::Set(d) if matches!(d.kind, ExprKind::Local(l) if l == s_local))
            )
        };
        let (x_local_opt, branch_expr) = match &otherwise.kind {
            ExprKind::Let { local, value, body } if is_choose_s(value) => {
                (Some(*local), body.as_ref())
            }
            _ => (None, otherwise),
        };
        let ExprKind::If { cond, then, otherwise: els } = &branch_expr.kind else {
            return Ok(None);
        };
        let is_elem = |e: &Expr| -> bool {
            match x_local_opt {
                Some(xl) => matches!(e.kind, ExprKind::Local(l) if l == xl),
                None => is_choose_s(e),
            }
        };
        let is_rec = |e: &Expr| -> bool {
            let ExprKind::Call(cf, cargs) = &e.kind else {
                return false;
            };
            if *cf != f || cargs.len() != args.len() {
                return false;
            }
            cargs.iter().enumerate().all(|(i, ca)| {
                if i == s_idx {
                    matches!(
                        &ca.kind,
                        ExprKind::Binary(BinOp::Diff, a, b)
                            if matches!(a.kind, ExprKind::Local(l) if l == s_local)
                                && matches!(&b.kind, ExprKind::Set(xs) if xs.len() == 1 && is_elem(&xs[0]))
                    )
                } else {
                    matches!(ca.kind, ExprKind::Local(l) if l == LocalId(i as u32))
                }
            })
        };
        let ExprKind::Binary(cmp_op, lhs, rhs) = &cond.kind else {
            return Ok(None);
        };
        // Determine whether this computes max or min over `(elem, rec)`.
        let is_max = match cmp_op {
            BinOp::Ge | BinOp::Gt
                if is_elem(lhs) && is_rec(rhs) && is_elem(then) && is_rec(els) =>
            {
                true
            }
            BinOp::Le | BinOp::Lt
                if is_rec(lhs) && is_elem(rhs) && is_elem(then) && is_rec(els) =>
            {
                true
            }
            BinOp::Le | BinOp::Lt
                if is_elem(lhs) && is_rec(rhs) && is_rec(then) && is_elem(els) =>
            {
                true
            }
            BinOp::Ge | BinOp::Gt
                if is_rec(lhs) && is_elem(rhs) && is_rec(then) && is_elem(els) =>
            {
                true
            }
            BinOp::Le | BinOp::Lt
                if is_elem(lhs) && is_rec(rhs) && is_elem(then) && is_rec(els) =>
            {
                false
            }
            BinOp::Ge | BinOp::Gt
                if is_rec(lhs) && is_elem(rhs) && is_elem(then) && is_rec(els) =>
            {
                false
            }
            BinOp::Ge | BinOp::Gt
                if is_elem(lhs) && is_rec(rhs) && is_rec(then) && is_elem(els) =>
            {
                false
            }
            BinOp::Le | BinOp::Lt
                if is_rec(lhs) && is_elem(rhs) && is_rec(then) && is_elem(els) =>
            {
                false
            }
            _ => return Ok(None),
        };
        let mut base_ok = true;
        base_expr.visit(&mut |n| {
            if matches!(n.kind, ExprKind::Call(cf, _) if cf == f)
                || matches!(n.kind, ExprKind::Local(l) if l == s_local)
            {
                base_ok = false;
            }
        });
        if !base_ok {
            return Ok(None);
        }
        let mut sub = Scope::new(func.locals.len());
        let mut s_reg = 0;
        for (i, a) in args.iter().enumerate() {
            let r = self.expr(a, scope)?;
            if i == s_idx {
                s_reg = r;
            }
            sub.set(LocalId(i as u32), Bind::Reg(r));
        }
        let base_reg = self.expr(base_expr, &mut sub)?;
        let dst = self.reg();
        self.emit(Inst::Move { dst, src: base_reg });
        let len_r = self.reg();
        self.emit(Inst::Op1 { op: Op1::Len, dst: len_r, a: s_reg });
        let zero = self.konst(Word::int(0));
        let empty = self.reg();
        self.emit(Inst::Op2 { op: Op2::Eq, dst: empty, a: len_r, b: zero });
        let done = self.label();
        self.emit(Inst::Test { cond: empty, when: true, to: done });
        let ext = self.reg();
        self.emit(Inst::Op1 { op: if is_max { Op1::Max } else { Op1::Min }, dst: ext, a: s_reg });
        let take_ext = self.reg();
        self.emit(Inst::Op2 {
            op: if is_max { Op2::Ge } else { Op2::Le },
            dst: take_ext,
            a: ext,
            b: base_reg,
        });
        self.emit(Inst::Test { cond: take_ext, when: false, to: done });
        self.emit(Inst::Move { dst, src: ext });
        self.place(done);
        Ok(Some(dst))
    }

    /// Compiles a recursive set-fold function
    /// `fn F(a0.., s) { if s.is_empty() { base } else { let x = choose x in s { true }; term(x) <op> F(a0.., s - {x}) } }`
    /// into a zero-allocation inline `IterStart(s)` accumulator loop.
    fn try_set_fold_loop(&mut self, f: FnId, args: &[Expr], scope: &mut Scope) -> R<Option<Reg>> {
        // Inside a compiled function body, ambient call depth can already be nonzero:
        // folding a recursive callee into a loop here would skip the runtime `MAX_DEPTH`
        // check for that ambient depth. Keep the ordinary `CallFn` recursion instead.
        if self.in_fn {
            return Ok(None);
        }
        let func = &self.p.fns[f.index()];
        let ExprKind::If { cond, then: base_expr, otherwise } = &func.body.kind else {
            return Ok(None);
        };
        let s_param: Option<usize> = match &cond.kind {
            ExprKind::Binary(BinOp::Eq, lhs, rhs) => {
                let len_local = |e: &Expr| match &e.kind {
                    ExprKind::Builtin(Builtin::Len, a) => match a[0].kind {
                        ExprKind::Local(l) if l.index() < args.len() => Some(l.index()),
                        _ => None,
                    },
                    _ => None,
                };
                let set_local = |e: &Expr| match e.kind {
                    ExprKind::Local(l) if l.index() < args.len() => Some(l.index()),
                    _ => None,
                };
                let is_zero = |e: &Expr| matches!(e.kind, ExprKind::Int(0));
                let is_empty_set = |e: &Expr| matches!(&e.kind, ExprKind::Set(xs) if xs.is_empty());
                if is_zero(rhs) {
                    len_local(lhs)
                } else if is_zero(lhs) {
                    len_local(rhs)
                } else if is_empty_set(rhs) {
                    set_local(lhs)
                } else if is_empty_set(lhs) {
                    set_local(rhs)
                } else {
                    None
                }
            }
            _ => None,
        };
        let Some(s_idx) = s_param else {
            return Ok(None);
        };
        let s_local = LocalId(s_idx as u32);
        // Fast path: recursive set max/min of the shape
        // `if s.is_empty() { base } else if choose(s) >= f(s - {choose(s)}) { choose(s) } else { f(s - {choose(s)}) }`
        // (with or without `let x = choose(s)`), which is O(2^|s|) if left unoptimized!
        // Reduces directly to O(1) `if s.is_empty() { base } else { max(s.max(), base) }`.
        if let Some(res) =
            self.try_set_extremum_fold(f, args, s_idx, s_local, base_expr, otherwise, scope)?
        {
            return Ok(Some(res));
        }
        let ExprKind::Let { local: x_local, value: x_val, body: step_body } = &otherwise.kind
        else {
            return Ok(None);
        };
        let ExprKind::Choose { domain, body: cbody, .. } = &x_val.kind else {
            return Ok(None);
        };
        if !matches!(cbody.kind, ExprKind::Bool(true))
            || !matches!(domain.as_ref(), Domain::Set(d) if matches!(d.kind, ExprKind::Local(l) if l == s_local))
        {
            return Ok(None);
        }
        let ExprKind::Binary(bin_op, lhs, rhs) = &step_body.kind else {
            return Ok(None);
        };
        let op2 = match bin_op {
            BinOp::Add => Op2::Add,
            BinOp::Mul => Op2::Mul,
            BinOp::Union => Op2::Union,
            BinOp::Intersect => Op2::Intersect,
            _ => return Ok(None),
        };
        let is_rec_call = |e: &Expr| -> bool {
            let ExprKind::Call(cf, cargs) = &e.kind else {
                return false;
            };
            if *cf != f || cargs.len() != args.len() {
                return false;
            }
            cargs.iter().enumerate().all(|(i, ca)| {
                if i == s_idx {
                    matches!(
                        &ca.kind,
                        ExprKind::Binary(BinOp::Diff, a, b)
                            if matches!(a.kind, ExprKind::Local(l) if l == s_local)
                                && matches!(&b.kind, ExprKind::Set(xs) if xs.len() == 1 && matches!(xs[0].kind, ExprKind::Local(lx) if lx == *x_local))
                    )
                } else {
                    matches!(ca.kind, ExprKind::Local(l) if l == LocalId(i as u32))
                }
            })
        };
        let is_right_rec = is_rec_call(rhs);
        let term_expr = if is_right_rec {
            lhs.as_ref()
        } else if is_rec_call(lhs) {
            rhs.as_ref()
        } else {
            return Ok(None);
        };
        let mut ok = true;
        let check = |e: &Expr, ok: &mut bool| {
            e.visit(&mut |n| {
                if matches!(n.kind, ExprKind::Call(cf, _) if cf == f)
                    || matches!(n.kind, ExprKind::Local(l) if l == s_local)
                {
                    *ok = false;
                }
            });
        };
        check(term_expr, &mut ok);
        check(base_expr.as_ref(), &mut ok);
        if !ok {
            return Ok(None);
        }
        // Preserve evaluation order of fallible expressions:
        // - `term <op> F(s - {x})` evaluates terms in ascending order before `base`; the loop
        //   evaluates `base` first, so `base` must be infallible.
        // - `F(s - {x}) <op> term` evaluates `base` then terms in descending order; the loop
        //   runs in ascending order, so `term` must be infallible.
        if is_right_rec {
            if self.hoist.can_fail(base_expr) {
                return Ok(None);
            }
        } else if self.hoist.can_fail(term_expr) {
            return Ok(None);
        }
        let mut sub = Scope::new(func.locals.len());
        let mut arg_regs = Vec::with_capacity(args.len());
        let mut s_reg = 0;
        for (i, a) in args.iter().enumerate() {
            let r = self.expr(a, scope)?;
            if i == s_idx {
                s_reg = r;
            }
            arg_regs.push(r);
            sub.set(LocalId(i as u32), Bind::Reg(r));
        }

        // The loop replaces `len` nested calls to `f`. Preserve the runtime recursion
        // limit: at `len >= MAX_DEPTH` the original recursion fails before reaching the
        // base case. For a right-recursive fold with a fallible term, a term error can
        // still happen before that depth error, so fall back to the real recursive call
        // there instead of failing early.
        let right_rec_fallible_term = is_right_rec && self.hoist.can_fail(term_expr);
        let needs_fallback = matches!(op2, Op2::Add | Op2::Mul) || right_rec_fallible_term;
        let fallback = needs_fallback.then(|| self.label());
        let s_dom = self.set_dom_of(args[s_idx].ty);
        let len_r = self.op1_hint(Op1::Len, s_reg, s_dom);
        let max_depth = self.konst(Word::int(crate::vm::MAX_DEPTH as i32));
        let too_deep = self.op2(Op2::Ge, len_r, max_depth);
        if right_rec_fallible_term {
            let fallback = fallback.expect("fallback label");
            self.emit(Inst::Test { cond: too_deep, when: true, to: fallback });
        } else {
            let depth_ok = self.label();
            self.emit(Inst::Test { cond: too_deep, when: false, to: depth_ok });
            self.fail(&format!("a recursion deeper than {} calls", crate::vm::MAX_DEPTH));
            self.place(depth_ok);
        }
        let base_r = self.expr(base_expr.as_ref(), &mut sub)?;
        let acc = self.reg();
        self.emit(Inst::Move { dst: acc, src: base_r });

        // For `Add`/`Mul`, track the saturating magnitude (`sum |t|` or `prod max(|t|, 1)`,
        // base included). While it fits in `i64`, no evaluation order can overflow and the
        // loop's result is exact; if it saturates (`-1`), fall back to the original `CallFn`.
        let mag_guard = match op2 {
            Op2::Add | Op2::Mul => {
                let mag_op = if op2 == Op2::Add { Op2::AddMag } else { Op2::MulMag };
                let init_w = Word::int(if op2 == Op2::Add { 0 } else { 1 });
                let mag_init = self.konst(init_w);
                let mag = self.op2(mag_op, mag_init, base_r);
                let sentinel = self.konst(Word::int(-1));
                let fallback = fallback.expect("fallback label");
                let base_sat = self.op2(Op2::Eq, mag, sentinel);
                self.emit(Inst::Test { cond: base_sat, when: true, to: fallback });
                Some((mag_op, mag, sentinel))
            }
            _ => None,
        };

        let it = self.code.iters;
        self.code.iters += 1;
        self.emit(Inst::IterStart { it, src: s_reg });
        self.hint_last(s_dom);
        let (top, done) = (self.label(), self.label());
        let elem = self.reg();
        self.place(top);
        self.emit(Inst::IterNext { it, dst: elem, done });
        sub.set(*x_local, Bind::Reg(elem));
        let t = self.expr(term_expr, &mut sub)?;
        if let Some((mag_op, mag, sentinel)) = mag_guard {
            let next_mag = self.op2(mag_op, mag, t);
            self.emit(Inst::Move { dst: mag, src: next_mag });
            let sat = self.op2(Op2::Eq, mag, sentinel);
            let fallback = fallback.expect("fallback label");
            self.emit(Inst::Test { cond: sat, when: true, to: fallback });
        }
        let next_acc = self.op2(op2, acc, t);
        self.emit(Inst::Move { dst: acc, src: next_acc });
        self.emit(Inst::Jump { to: top });
        self.place(done);
        if let Some(fallback) = fallback {
            let end = self.label();
            self.emit(Inst::Jump { to: end });
            self.place(fallback);
            let func_idx = self.function_index(Subroutine { function: f, current: false });
            let start = self.code.args.len() as u32;
            self.code.args.extend(arg_regs);
            self.emit(Inst::CallFn { func: func_idx, args: start, dst: acc });
            self.place(end);
        }
        Ok(Some(acc))
    }

    fn call(&mut self, f: FnId, args: &[Expr], scope: &mut Scope) -> R<Reg> {
        let p = self.p;
        let func = &p.fns[f.index()];
        if args.is_empty()
            && !self.in_const
            && self.arms.is_none()
            && !(self.in_fn && self.reaches_recursive(f))
        {
            if let Some(cached) = self.const_fns.get(&f).copied() {
                if let Some(w) = cached {
                    return Ok(self.konst(w));
                }
            } else {
                let folded = if self.is_closed_const_root(&func.body) {
                    self.eval_const_expr(&func.body, func.locals.len())
                } else {
                    None
                };
                self.const_fns.insert(f, folded);
                if let Some(w) = folded {
                    return Ok(self.konst(w));
                }
            }
            // If a costly 0-arg closed pure function exceeded the compile-time fold budget
            // (e.g. `test()` in `MCReachabilityTestAllGraphs`, or R11), memoize it once per VM
            // lifetime using a flag register (initially `Word::FALSE`, set to `Word::TRUE` only
            // after evaluation succeeds so runtime errors stay lazy and uncached).
            if !self.in_fn
                && !func.recursive
                && !self.vm_memo_active.contains(&f)
                && self.costly(&func.body)
            {
                let (val_reg, flag_reg, thunk_lbl) = match self.vm_memo.get(&f).copied() {
                    Some(triple) => triple,
                    None => {
                        let v = self.reg();
                        let fl = self.reg();
                        let l = self.label();
                        self.vm_memo.insert(f, (v, fl, l));
                        self.vm_memo_pending.push((f, v, fl, l));
                        (v, fl, l)
                    }
                };
                let hit = self.label();
                self.emit(Inst::Test { cond: flag_reg, when: true, to: hit });
                self.emit(Inst::Call { to: thunk_lbl });
                self.place(hit);
                return Ok(val_reg);
            }
        }
        if !args.is_empty()
            && !self.in_const
            && self.arms.is_none()
            && !(self.in_fn && self.reaches_recursive(f))
            && args.iter().all(|a| self.is_closed_const_root(a))
        {
            let synthetic =
                Expr { kind: ExprKind::Call(f, args.to_vec()), ty: func.ret, span: self.span };
            if self.is_closed_const_root(&synthetic)
                && let Some(w) = self.eval_const_expr(&synthetic, scope.locals.len())
            {
                return Ok(self.konst(w));
            }
        }
        if func.name.starts_with("$rel_closure_") && args.len() == 1 {
            let rel = self.expr(&args[0], scope)?;
            return Ok(self.op1(Op1::RelClosure, rel));
        }
        if func.name.starts_with("$rel_reach_") && args.len() == 2 {
            let rel = self.expr(&args[0], scope)?;
            let roots = self.expr(&args[1], scope)?;
            return Ok(self.op2(Op2::RelReachable, rel, roots));
        }
        if args.len() == 1
            && self.cur_memo.is_some()
            && !self.in_const
            && self.arms.is_none()
            && !func.recursive
            && !self.cur_memo_active.contains(&f)
            && self.state_of(&args[0], scope) == Some(Src::Cur)
            && self.costly(&func.body)
        {
            let existing = self.cur_memo.as_ref().and_then(|m| m.get(&f).copied());
            let (cache_reg, thunk_lbl) = match existing {
                Some(pair) => pair,
                None => {
                    let r = self.reg();
                    let l = self.label();
                    if let Some(m) = &mut self.cur_memo {
                        m.insert(f, (r, l));
                    }
                    self.cur_memo_pending.push((f, r, l));
                    (r, l)
                }
            };
            let absent = self.konst(Word::ABSENT);
            let is_absent = self.op2(Op2::Eq, cache_reg, absent);
            let hit = self.label();
            self.emit(Inst::Test { cond: is_absent, when: false, to: hit });
            self.emit(Inst::Call { to: thunk_lbl });
            self.place(hit);
            return Ok(cache_reg);
        }
        if func.recursive
            && !self.in_const
            && self.arms.is_none()
            && let Some(res) = self.try_set_fold_loop(f, args, scope)?
        {
            return Ok(res);
        }
        if func.recursive
            && !self.in_const
            && self.arms.is_none()
            && self.inlined < MAX_INLINED
            && let Some(res) = self.try_seq_from_loop(f, args, scope)?
        {
            return Ok(res);
        }
        if func.recursive
            && !self.in_const
            && self.arms.is_none()
            && self.inlined < MAX_INLINED
            && let Some(res) = self.try_tail_rec_loop(f, args, scope)?
        {
            return Ok(res);
        }
        if func.recursive || self.inlined >= MAX_INLINED {
            // A recursive method need not allocate and intern a tuple for its
            // receiver on every call. The VM's current state is immutable for
            // the entire entry, including recursive calls. A recursive call on
            // a *different* state selects the ordinary subroutine instead.
            let current = func.recursive
                && self.arms.is_none()
                && args.first().and_then(|a| self.state_of(a, scope)) == Some(Src::Cur);
            if current && let Some(reads) = &mut self.reads {
                // The subroutine is compiled later. Conservatively retain the
                // same dependency on the full state as building the tuple.
                *reads = Fields::ALL;
            }
            let args = &args[usize::from(current)..];
            let regs: Vec<Reg> = args.iter().map(|a| self.expr(a, scope)).collect::<R<_>>()?;
            let func = self.function_index(Subroutine { function: f, current });
            let start = self.code.args.len() as u32;
            self.code.args.extend(regs);
            let dst = self.reg();
            self.emit(Inst::CallFn { func, args: start, dst });
            return Ok(dst);
        }
        let mut inner = Scope::new(func.locals.len());
        for (i, arg) in args.iter().enumerate() {
            let bind = self.bind_value(arg, scope)?;
            inner.set(LocalId(i as u32), bind);
        }
        self.inlined += 1;
        let r = self.expr(&func.body, &mut inner);
        self.inlined -= 1;
        r
    }

    /// Compiles recursive sequence builders of the shape
    /// `fn f(n: Int, ...) -> Seq<T> { if n <= 0 { [] } else { f(n - 1, ...).push(elem(n)) } }`
    /// into a zero-recursion `BuildStart(Seq)` + `IterRange(1..=n)` + `BuildPush` + `BuildFinish(Seq)`.
    fn try_seq_from_loop(&mut self, f: FnId, args: &[Expr], scope: &mut Scope) -> R<Option<Reg>> {
        if args.iter().any(|a| self.state_of(a, scope).is_some()) {
            return Ok(None);
        }
        let func = &self.p.fns[f.index()];
        let ExprKind::If { cond, then: empty_expr, otherwise } = &func.body.kind else {
            return Ok(None);
        };
        if !matches!(&empty_expr.kind, ExprKind::Seq(xs) if xs.is_empty()) {
            return Ok(None);
        }
        // Match `n <= 0` or `0 >= n` or `n == 0`.
        let n_idx = match &cond.kind {
            ExprKind::Binary(BinOp::Le | BinOp::Eq, lhs, rhs)
                if matches!(rhs.kind, ExprKind::Int(0)) =>
            {
                match lhs.kind {
                    ExprKind::Local(l) if l.index() < args.len() => Some(l.index()),
                    _ => None,
                }
            }
            ExprKind::Binary(BinOp::Ge | BinOp::Eq, lhs, rhs)
                if matches!(lhs.kind, ExprKind::Int(0)) =>
            {
                match rhs.kind {
                    ExprKind::Local(l) if l.index() < args.len() => Some(l.index()),
                    _ => None,
                }
            }
            _ => None,
        };
        let Some(n_idx) = n_idx else {
            return Ok(None);
        };
        let n_local = LocalId(n_idx as u32);
        let ExprKind::Builtin(Builtin::Push, push_args) = &otherwise.kind else {
            return Ok(None);
        };
        if push_args.len() != 2 {
            return Ok(None);
        }
        let ExprKind::Call(cf, cargs) = &push_args[0].kind else {
            return Ok(None);
        };
        if *cf != f || cargs.len() != args.len() {
            return Ok(None);
        }
        let args_ok = cargs.iter().enumerate().all(|(i, ca)| {
            if i == n_idx {
                matches!(
                    &ca.kind,
                    ExprKind::Binary(BinOp::Sub, a, b)
                        if matches!(a.kind, ExprKind::Local(l) if l == n_local)
                            && matches!(b.kind, ExprKind::Int(1))
                )
            } else {
                matches!(ca.kind, ExprKind::Local(l) if l == LocalId(i as u32))
            }
        });
        if !args_ok {
            return Ok(None);
        }
        let elem_expr = &push_args[1];
        let mut elem_has_rec = false;
        elem_expr.visit(&mut |n| {
            if matches!(n.kind, ExprKind::Call(cf, _) if cf == f) {
                elem_has_rec = true;
            }
        });
        if elem_has_rec {
            return Ok(None);
        }
        let mut sub = Scope::new(func.locals.len());
        let mut n_reg = 0;
        for (i, a) in args.iter().enumerate() {
            let r = self.expr(a, scope)?;
            if i == n_idx {
                n_reg = r;
            }
            sub.set(LocalId(i as u32), Bind::Reg(r));
        }
        let b = self.builder();
        self.emit(Inst::BuildStart { b });
        let it = self.code.iters;
        self.code.iters += 1;
        let one = self.konst(Word::int(1));
        self.emit(Inst::IterRange { it, lo: one, hi: n_reg, inclusive: true });
        let (top, done) = (self.label(), self.label());
        let idx_reg = self.reg();
        self.place(top);
        self.emit(Inst::IterNext { it, dst: idx_reg, done });
        sub.set(n_local, Bind::Reg(idx_reg));
        self.inlined += 1;
        let v = self.expr(elem_expr, &mut sub);
        self.inlined -= 1;
        let v = v?;
        self.emit(Inst::BuildPush { b, src: v });
        self.emit(Inst::Jump { to: top });
        self.place(done);
        let dst = self.reg();
        self.emit(Inst::BuildFinish { b, dst, kind: Build::Seq });
        Ok(Some(dst))
    }

    /// Compiles 100% tail-recursive functions (e.g. `__seq_map`, `__seq_filter`, `__seq_flat_map`,
    /// `_fold_seq_0`) into a flat inline register-update `Jump` loop with zero `CallFn`/`RetFn`
    /// frame overhead. When a parameter is an empty-sequence accumulator that only receives
    /// `push`/`concat` updates and is returned in every base case, it is promoted to a private
    /// `Build::Seq` builder with a single final intern instead of copying/interning every prefix.
    fn try_tail_rec_loop(&mut self, f: FnId, args: &[Expr], scope: &mut Scope) -> R<Option<Reg>> {
        fn has_call(e: &Expr, f: FnId) -> bool {
            let mut found = false;
            e.visit(&mut |n| {
                if matches!(n.kind, ExprKind::Call(cf, _) if cf == f) {
                    found = true;
                }
            });
            found
        }
        fn mentions_local(e: &Expr, target: LocalId) -> bool {
            let mut found = false;
            e.visit(&mut |n| {
                if matches!(n.kind, ExprKind::Local(l) if l == target) {
                    found = true;
                }
            });
            found
        }
        fn pat_binds_local(pat: &Pattern, target: LocalId) -> bool {
            match pat {
                Pattern::Bind(l) => *l == target,
                Pattern::Struct(_, ps)
                | Pattern::Tuple(ps)
                | Pattern::Ctor(_, _, ps)
                | Pattern::Or(ps) => ps.iter().any(|p| pat_binds_local(p, target)),
                _ => false,
            }
        }
        fn valid_seq_acc_update(e: &Expr, acc: LocalId) -> bool {
            match &e.kind {
                ExprKind::Local(l) => *l == acc,
                ExprKind::Builtin(Builtin::Push, xs) if xs.len() == 2 => {
                    matches!(xs[0].kind, ExprKind::Local(l) if l == acc)
                        && !mentions_local(&xs[1], acc)
                }
                ExprKind::Binary(BinOp::Concat, lhs, rhs) => {
                    matches!(lhs.kind, ExprKind::Local(l) if l == acc) && !mentions_local(rhs, acc)
                }
                ExprKind::If { cond, then, otherwise } => {
                    !mentions_local(cond, acc)
                        && valid_seq_acc_update(then, acc)
                        && valid_seq_acc_update(otherwise, acc)
                }
                _ => false,
            }
        }
        fn valid_seq_acc_body(e: &Expr, f: FnId, acc_idx: usize, acc: LocalId) -> bool {
            match &e.kind {
                ExprKind::Call(cf, cargs) if *cf == f => cargs.iter().enumerate().all(|(i, a)| {
                    if i == acc_idx {
                        valid_seq_acc_update(a, acc)
                    } else {
                        !mentions_local(a, acc)
                    }
                }),
                ExprKind::If { cond, then, otherwise } => {
                    !mentions_local(cond, acc)
                        && valid_seq_acc_body(then, f, acc_idx, acc)
                        && valid_seq_acc_body(otherwise, f, acc_idx, acc)
                }
                ExprKind::Let { local, value, body } => {
                    !mentions_local(value, acc)
                        && *local != acc
                        && valid_seq_acc_body(body, f, acc_idx, acc)
                }
                ExprKind::Match { scrutinee, arms } => {
                    !mentions_local(scrutinee, acc)
                        && arms.iter().all(|(pat, arm)| {
                            !pat_binds_local(pat, acc) && valid_seq_acc_body(arm, f, acc_idx, acc)
                        })
                }
                _ => matches!(e.kind, ExprKind::Local(l) if l == acc),
            }
        }
        fn only_tail_calls(e: &Expr, f: FnId, arity: usize) -> bool {
            match &e.kind {
                ExprKind::Call(cf, cargs) if *cf == f => {
                    cargs.len() == arity && cargs.iter().all(|a| !has_call(a, f))
                }
                ExprKind::If { cond, then, otherwise } => {
                    !has_call(cond, f)
                        && only_tail_calls(then, f, arity)
                        && only_tail_calls(otherwise, f, arity)
                }
                ExprKind::Let { value, body, .. } => {
                    !has_call(value, f) && only_tail_calls(body, f, arity)
                }
                ExprKind::Match { scrutinee, arms } => {
                    !has_call(scrutinee, f)
                        && arms.iter().all(|(_, arm)| only_tail_calls(arm, f, arity))
                }
                _ => !has_call(e, f),
            }
        }
        // A tail loop may read the current state directly, including on its
        // first invocation from an entry. Avoid a frame just to reach the loop.
        let current = args.first().and_then(|a| self.state_of(a, scope)) == Some(Src::Cur);
        if args[usize::from(current)..].iter().any(|a| self.state_of(a, scope).is_some()) {
            return Ok(None);
        }
        let func = &self.p.fns[f.index()];
        if !has_call(&func.body, f) || !only_tail_calls(&func.body, f, args.len()) {
            return Ok(None);
        }
        if current {
            let mut forwarded = true;
            func.body.visit(&mut |e| {
                if let ExprKind::Call(callee, actual) = &e.kind {
                    if *callee == f {
                        forwarded &= matches!(actual[0].kind, ExprKind::Local(LocalId(0)));
                    } else if !self.in_fn && self.reaches_recursive(*callee) {
                        // Keep the original frame around nested recursion so
                        // its call-depth limit and demanded errors are unchanged.
                        forwarded = false;
                    }
                }
            });
            if !forwarded {
                return Ok(None);
            }
        }
        let seq_acc_idx = args.iter().enumerate().find_map(|(i, a)| {
            if matches!(&a.kind, ExprKind::Seq(xs) if xs.is_empty())
                && valid_seq_acc_body(&func.body, f, i, LocalId(i as u32))
            {
                Some(i)
            } else {
                None
            }
        });
        let seq_acc = seq_acc_idx.map(|idx| (idx, self.builder()));
        let mut param_regs = Vec::with_capacity(args.len());
        let mut sub = Scope::new(func.locals.len());
        for (i, a) in args.iter().enumerate() {
            if i == 0 && current {
                sub.set(LocalId(0), Bind::State(Src::Cur));
                param_regs.push(None);
                continue;
            }
            if let Some((acc_idx, b)) = seq_acc
                && i == acc_idx
            {
                self.emit(Inst::BuildStart { b });
                param_regs.push(None);
                continue;
            }
            let init_r = self.expr(a, scope)?;
            let p_reg = self.reg();
            self.emit(Inst::Move { dst: p_reg, src: init_r });
            param_regs.push(Some(p_reg));
            sub.set(LocalId(i as u32), Bind::Reg(p_reg));
        }
        let dst = self.reg();
        let top = self.label();
        let done = self.label();
        self.place(top);
        self.inlined += 1;
        let res =
            self.emit_tail_body(&func.body, f, &param_regs, seq_acc, top, done, dst, &mut sub);
        self.inlined -= 1;
        res?;
        self.place(done);
        Ok(Some(dst))
    }

    fn emit_seq_acc_update(&mut self, e: &Expr, b: u32, scope: &mut Scope) -> R<()> {
        match &e.kind {
            ExprKind::Local(_) => Ok(()),
            ExprKind::Builtin(Builtin::Push, xs) => {
                let v = self.expr(&xs[1], scope)?;
                self.emit(Inst::BuildPush { b, src: v });
                Ok(())
            }
            ExprKind::Binary(BinOp::Concat, _, piece) => {
                let seq_r = self.expr(piece, scope)?;
                let it = self.code.iters;
                self.code.iters += 1;
                self.emit(Inst::IterStart { it, src: seq_r });
                self.hint_last(SetDom::NeverBitset);
                let (ltop, ldone) = (self.label(), self.label());
                let el = self.reg();
                self.place(ltop);
                self.emit(Inst::IterNext { it, dst: el, done: ldone });
                self.emit(Inst::BuildPush { b, src: el });
                self.emit(Inst::Jump { to: ltop });
                self.place(ldone);
                Ok(())
            }
            ExprKind::If { cond, then, otherwise } => {
                let c = self.expr(cond, scope)?;
                let els = self.label();
                let end = self.label();
                self.emit(Inst::Test { cond: c, when: false, to: els });
                self.emit_seq_acc_update(then, b, &mut scope.clone())?;
                self.emit(Inst::Jump { to: end });
                self.place(els);
                self.emit_seq_acc_update(otherwise, b, &mut scope.clone())?;
                self.place(end);
                Ok(())
            }
            _ => unreachable!("validated by valid_seq_acc_update"),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_tail_body(
        &mut self,
        e: &Expr,
        f: FnId,
        param_regs: &[Option<Reg>],
        seq_acc: Option<(usize, u32)>,
        top: Label,
        done: Label,
        dst: Reg,
        scope: &mut Scope,
    ) -> R<()> {
        match &e.kind {
            ExprKind::Call(cf, cargs) if *cf == f => {
                let mut moves = Vec::with_capacity(cargs.len());
                let mut overwritten = std::collections::HashSet::new();
                for (i, ca) in cargs.iter().enumerate() {
                    if let Some((acc_idx, b)) = seq_acc
                        && i == acc_idx
                    {
                        self.emit_seq_acc_update(ca, b, scope)?;
                        continue;
                    }
                    let Some(dst) = param_regs[i] else { continue };
                    let mut src = self.expr(ca, scope)?;
                    if dst == src {
                        continue;
                    }
                    // Parameters change simultaneously. The value of a bare parameter
                    // can still live in its own register, as in f(b, a). Save it
                    // before the preceding move to that register takes effect.
                    if overwritten.contains(&src) {
                        let saved = self.reg();
                        self.emit(Inst::Move { dst: saved, src });
                        src = saved;
                    }
                    moves.push((dst, src));
                    overwritten.insert(dst);
                }
                for (dst, src) in moves {
                    self.emit(Inst::Move { dst, src });
                }
                self.emit(Inst::Jump { to: top });
                Ok(())
            }
            ExprKind::If { cond, then, otherwise } => {
                let c = self.expr(cond, scope)?;
                let els = self.label();
                self.emit(Inst::Test { cond: c, when: false, to: els });
                self.emit_tail_body(
                    then,
                    f,
                    param_regs,
                    seq_acc,
                    top,
                    done,
                    dst,
                    &mut scope.clone(),
                )?;
                self.place(els);
                self.emit_tail_body(
                    otherwise,
                    f,
                    param_regs,
                    seq_acc,
                    top,
                    done,
                    dst,
                    &mut scope.clone(),
                )
            }
            ExprKind::Let { local, value, body } => {
                let mut inner = scope.clone();
                let bind = self.bind_value(value, &mut inner)?;
                inner.set(*local, bind);
                self.emit_tail_body(body, f, param_regs, seq_acc, top, done, dst, &mut inner)
            }
            ExprKind::Match { scrutinee, arms } => {
                let v = self.expr(scrutinee, scope)?;
                for (pat, arm) in arms {
                    let next = self.label();
                    let mut arm_scope = scope.clone();
                    self.pattern(pat, v, scrutinee.ty, &mut arm_scope, next)?;
                    self.emit_tail_body(
                        arm,
                        f,
                        param_regs,
                        seq_acc,
                        top,
                        done,
                        dst,
                        &mut arm_scope,
                    )?;
                    self.place(next);
                }
                self.fail("no arm of the match matched");
                Ok(())
            }
            _ => {
                if let Some((_, b)) = seq_acc {
                    self.emit(Inst::BuildFinish { b, dst, kind: Build::Seq });
                } else {
                    let v = self.expr(e, scope)?;
                    self.emit(Inst::Move { dst, src: v });
                }
                self.emit(Inst::Jump { to: done });
                Ok(())
            }
        }
    }

    /// The index of a subroutine function's code, which is compiled after the entries.
    fn function_index(&mut self, f: Subroutine) -> u32 {
        if let Some(i) = self.fns.get(&f) {
            return *i;
        }
        let at = self.label();
        self.code.functions.push(FnCode {
            at,
            params: Vec::new(),
            regs: (0, 0),
            iters: (0, 0),
            builders: (0, 0),
        });
        let i = self.code.functions.len() as u32 - 1;
        self.fns.insert(f, i);
        self.pending.push(f);
        i
    }

    /// Whether `action(args)` has a successor: the action's code, stopping at its first yield.
    fn enabled(&mut self, action: ActionId, args: &[Expr], scope: &mut Scope) -> R<Reg> {
        let p = self.p;
        let a = &p.actions[action.index()];
        if self.actions.iter().any(|f| f.action == action) {
            return Err(Error::new(format!("the action {} calls itself", a.name)).at(a.span));
        }
        let mut inner = Scope::new(a.locals.len());
        for (i, arg) in args.iter().enumerate() {
            let bind = self.bind_value(arg, scope)?;
            inner.set(LocalId(i as u32), bind);
        }
        let reg = self.fresh(Word::FALSE);
        let mark = self.reg();
        let done = self.label();
        self.emit(Inst::StackMark { dst: mark });
        let saved_splits = std::mem::replace(&mut self.splits, false);
        let floor = self.loops.len();
        self.actions.push(Frame { action, args: Vec::new(), names: false });
        let res = self.action_body(
            action,
            &mut inner,
            Yield::Flag { reg, mark, done, test: None },
            floor,
        );
        self.actions.pop();
        self.splits = saved_splits;
        res?;
        self.place(done);
        Ok(reg)
    }

    /// `base` with the value at `path` replaced by `value`.
    fn update_path(
        &mut self,
        base: Reg,
        ty: Ty,
        path: &[PathStep],
        value: &Expr,
        scope: &mut Scope,
    ) -> R<Reg> {
        let p = self.p;
        let Some((step, rest)) = path.split_first() else {
            return self.expr(value, scope);
        };
        let dst = self.reg();
        match step {
            PathStep::Field(i) | PathStep::Component(i) => {
                let new = if rest.is_empty() {
                    self.expr(value, scope)?
                } else {
                    let inner = self.reg();
                    self.emit(Inst::Field { dst: inner, src: base, index: *i });
                    let inner_ty = self.component_ty(ty, *i)?;
                    self.update_path(inner, inner_ty, rest, value, scope)?
                };
                self.emit(Inst::SetField { dst, src: base, index: *i, value: new });
            }
            PathStep::Index(key) => {
                let k = self.expr(key, scope)?;
                let (get, put, inner_ty) = match p.ty(ty) {
                    Type::Map(_, v) => (Op2::Get, Op3::Put, *v),
                    Type::Seq(t) => (Op2::Index, Op3::SetIndex, *t),
                    _ => {
                        return Err(self.error(
                            "an update that indexes a value that isn't a map or a sequence",
                        ));
                    }
                };
                let new = if rest.is_empty() {
                    self.expr(value, scope)?
                } else {
                    let inner = self.op2(get, base, k);
                    self.update_path(inner, inner_ty, rest, value, scope)?
                };
                self.emit(Inst::Op3 { op: put, dst, a: base, b: k, c: new });
            }
        }
        Ok(dst)
    }

    /// The type of field or component `i` of a struct or tuple type.
    fn component_ty(&self, ty: Ty, i: u32) -> R<Ty> {
        let p = self.p;
        match p.ty(ty) {
            Type::Def(id) => match &p.def(*id).kind {
                TypeDefKind::Struct(fields) => Ok(fields[i as usize].ty),
                _ => Err(self.error("a field of a type that isn't a struct")),
            },
            Type::Tuple(tys) => Ok(tys[i as usize]),
            _ => Err(self.error("a field of a value that isn't a struct or a tuple")),
        }
    }

    // Domains and patterns.

    /// A loop over a domain's elements, in order, with `body` compiled once inside it.
    fn each(
        &mut self,
        domain: &Domain,
        scope: &mut Scope,
        body: impl FnOnce(&mut Self, &mut Scope, Reg) -> R<()>,
    ) -> R<()> {
        self.each_bind(domain, scope, None, false, |c, scope, bind, _, _| match bind {
            Bind::Reg(elem) => body(c, scope, elem),
            _ => unreachable!("non-deferred each binds a register"),
        })
    }

    /// Emits the `IterNext -> Split -> body -> Unsplit -> Jump -> done` loop bracket for an
    /// initialized iterator `it`. Calling this right after emitting `IterStart` / `IterRange` /
    /// `IterSubsets` / `IterMaps` keeps `[source, IterNext, Split]` adjacent for
    /// [`large_initial_product`].
    fn iter_loop(
        &mut self,
        it: u32,
        split: Option<bool>,
        scope: &mut Scope,
        body: impl FnOnce(&mut Self, &mut Scope, Reg, Label) -> R<()>,
    ) -> R<()> {
        let (top, done) = (self.label(), self.label());
        let raw = self.reg();
        self.place(top);
        self.emit(Inst::IterNext { it, dst: raw, done });
        let skip = split.map(|nested| {
            let skip = self.label();
            self.emit(Inst::Split { it, nested, skip });
            skip
        });
        body(self, scope, raw, done)?;
        if let Some(skip) = skip {
            self.emit(Inst::Unsplit);
            self.place(skip);
        }
        self.emit(Inst::Jump { to: top });
        self.place(done);
        Ok(())
    }

    /// Like [`Compiler::each`], placing `Split` before lazy element materialization
    /// (`MapAt` / `SubsetAt`) when `init` is split across workers so skipped iterations never
    /// construct maps or subsets. When `defer_map` is true, a `maps(K, V)` loop binds
    /// `Bind::MapAt` so slotted state fields can be written directly via `StoreMapAt`.
    fn each_bind(
        &mut self,
        domain: &Domain,
        scope: &mut Scope,
        split: Option<bool>,
        defer_map: bool,
        body: impl FnOnce(&mut Self, &mut Scope, Bind, u32, Label) -> R<()>,
    ) -> R<()> {
        enum Lazy {
            Direct,
            Map { keys: Reg, vals: Reg },
            Subset { src: Reg },
        }
        // Fast path: order-preserving streaming for filtered identity `SetOf` (`D.filter`),
        // general `A - B` (including `(lo..=hi) - S - {x}`), and `A & B` without `split`,
        // skipping plain `AlwaysAtom`/`AlwaysCtor` bitsets where bitwise ops are 4 CPU insns.
        if split.is_none()
            && !defer_map
            && let Domain::Set(set_expr) = domain
        {
            // Special case: plain non-bitset `A & B` iterates the smaller set and probes the
            // larger, preserving exact canonical order and exact left-to-right eval order.
            if let ExprKind::Binary(BinOp::Intersect, lhs, rhs) = &set_expr.kind
                && !self.is_always_bitset(set_expr.ty)
                && !self.is_lazy_set_expr(lhs)
                && !self.is_lazy_set_expr(rhs)
            {
                let it = self.code.iters;
                self.code.iters += 1;
                let a_reg = self.expr(lhs, scope)?;
                let b_reg = self.expr(rhs, scope)?;
                let dom = self.set_dom_of(set_expr.ty);
                let len_a = self.op1_hint(Op1::Len, a_reg, dom);
                let len_b = self.op1_hint(Op1::Len, b_reg, dom);
                let swap = self.op2(Op2::Gt, len_a, len_b);
                let iter_src = self.reg();
                let probe_src = self.reg();
                self.emit(Inst::Move { dst: iter_src, src: a_reg });
                self.emit(Inst::Move { dst: probe_src, src: b_reg });
                let no_swap = self.label();
                self.emit(Inst::Test { cond: swap, when: false, to: no_swap });
                self.emit(Inst::Move { dst: iter_src, src: b_reg });
                self.emit(Inst::Move { dst: probe_src, src: a_reg });
                self.place(no_swap);
                self.emit(Inst::IterStart { it, src: iter_src });
                self.hint_last(dom);
                let (top, done) = (self.label(), self.label());
                let raw = self.reg();
                self.place(top);
                self.emit(Inst::IterNext { it, dst: raw, done });
                let hit = self.op2_hint(Op2::In, raw, probe_src, dom);
                self.emit(Inst::Test { cond: hit, when: false, to: top });
                body(self, scope, Bind::Reg(raw), it, done)?;
                self.emit(Inst::Jump { to: top });
                self.place(done);
                return Ok(());
            }
            enum PeelStep<'e> {
                ExcludeEq(&'e Expr),
                ExcludeSet(&'e Expr, Ty),
                IntersectSet(&'e Expr, Ty),
                Predicate(LocalId, &'e Expr),
            }
            enum CompiledStep<'e> {
                ExcludeEq(Reg),
                ExcludeSet(Reg, SetDom),
                IntersectSet(Reg, SetDom),
                Predicate(LocalId, &'e Expr),
            }
            enum BaseDom<'e> {
                Set(&'e Expr),
                Type(Ty),
            }
            enum BaseIter {
                Set { src: Reg, dom: SetDom },
                Range { lo: Reg, hi: Reg, inclusive: bool },
                Maps { keys: Reg, vals: Reg, span: Span },
                Subsets { src: Reg, span: Span },
            }
            let mut cur_dom = BaseDom::Set(set_expr);
            let mut peeled: Vec<PeelStep<'_>> = Vec::new();
            let mut unwrapped = false;
            while let BaseDom::Set(cur) = cur_dom {
                match &cur.kind {
                    ExprKind::Binary(BinOp::Diff, lhs, rhs)
                        if !(self.is_always_bitset(cur.ty) && !self.is_lazy_set_expr(lhs)) =>
                    {
                        if let ExprKind::Set(xs) = &rhs.kind
                            && xs.len() == 1
                        {
                            peeled.push(PeelStep::ExcludeEq(&xs[0]));
                        } else {
                            peeled.push(PeelStep::ExcludeSet(rhs, rhs.ty));
                        }
                        cur_dom = BaseDom::Set(lhs);
                    }
                    ExprKind::Binary(BinOp::Intersect, lhs, rhs)
                        if !(self.is_always_bitset(cur.ty)
                            && !self.is_lazy_set_expr(lhs)
                            && !self.is_lazy_set_expr(rhs)) =>
                    {
                        peeled.push(PeelStep::IntersectSet(rhs, rhs.ty));
                        cur_dom = BaseDom::Set(lhs);
                    }
                    ExprKind::SetOf { binders, filter, value }
                        if binders.len() == 1
                            && matches!(value.kind, ExprKind::Local(l) if l == binders[0].0)
                            && !self.is_closed_const_root(cur)
                            && self.setof_bounded(binders)
                            && filter.as_ref().is_none_or(|f| !self.hoist.can_fail(f)) =>
                    {
                        if let Some(f) = filter {
                            peeled.push(PeelStep::Predicate(binders[0].0, f));
                        }
                        unwrapped = true;
                        cur_dom = match &binders[0].1 {
                            Domain::Set(ds) => BaseDom::Set(ds),
                            Domain::Type(ty) => BaseDom::Type(*ty),
                        };
                    }
                    _ => break,
                }
            }
            if !peeled.is_empty() || unwrapped {
                // Reserve `it` first so `Step::OneOf` loop-epoch caching binds to this loop.
                let it = self.code.iters;
                self.code.iters += 1;
                let has_outer_ops = !peeled.is_empty();
                let base_iter = match cur_dom {
                    BaseDom::Set(base) => match &base.kind {
                        ExprKind::Builtin(
                            range @ (Builtin::RangeSet | Builtin::RangeSetExcl),
                            args,
                        ) => {
                            let inclusive = *range == Builtin::RangeSet;
                            let lo = self.expr(&args[0], scope)?;
                            let hi = self.expr(&args[1], scope)?;
                            if has_outer_ops && !self.known_range_fits(base) {
                                let outer = std::mem::replace(&mut self.span, base.span);
                                let _ = self.op2(
                                    if inclusive { Op2::RangeLen } else { Op2::RangeLenExcl },
                                    lo,
                                    hi,
                                );
                                self.span = outer;
                            }
                            BaseIter::Range { lo, hi, inclusive }
                        }
                        ExprKind::Builtin(Builtin::Maps, args) => {
                            let keys = self.expr(&args[0], scope)?;
                            let vals = self.expr(&args[1], scope)?;
                            if has_outer_ops {
                                let outer = std::mem::replace(&mut self.span, base.span);
                                let _ = self.op2(Op2::MapsLen, keys, vals);
                                self.span = outer;
                            }
                            BaseIter::Maps { keys, vals, span: base.span }
                        }
                        ExprKind::Builtin(Builtin::Subsets, args) => {
                            let src = self.expr(&args[0], scope)?;
                            if has_outer_ops {
                                let outer = std::mem::replace(&mut self.span, base.span);
                                let _ = self.op1(Op1::SubsetsLen, src);
                                self.span = outer;
                            }
                            BaseIter::Subsets { src, span: base.span }
                        }
                        _ => BaseIter::Set {
                            src: self.expr(base, scope)?,
                            dom: self.set_dom_of(base.ty),
                        },
                    },
                    BaseDom::Type(ty) => {
                        let w = self.type_values(ty)?;
                        BaseIter::Set { src: self.konst(w), dom: self.elem_set_dom(ty) }
                    }
                };
                // Evaluate peeled RHS operands in source left-to-right order (outermost last).
                let mut steps = Vec::with_capacity(peeled.len());
                for step in peeled.into_iter().rev() {
                    steps.push(match step {
                        PeelStep::ExcludeEq(x) => CompiledStep::ExcludeEq(self.expr(x, scope)?),
                        PeelStep::ExcludeSet(b, ty) => {
                            CompiledStep::ExcludeSet(self.expr(b, scope)?, self.set_dom_of(ty))
                        }
                        PeelStep::IntersectSet(b, ty) => {
                            CompiledStep::IntersectSet(self.expr(b, scope)?, self.set_dom_of(ty))
                        }
                        PeelStep::Predicate(local, pred) => CompiledStep::Predicate(local, pred),
                    });
                }
                let lazy_base = match base_iter {
                    BaseIter::Set { src, dom } => {
                        self.emit(Inst::IterStart { it, src });
                        self.hint_last(dom);
                        Lazy::Direct
                    }
                    BaseIter::Range { lo, hi, inclusive } => {
                        self.emit(Inst::IterRange { it, lo, hi, inclusive });
                        Lazy::Direct
                    }
                    BaseIter::Maps { keys, vals, span } => {
                        let outer = std::mem::replace(&mut self.span, span);
                        self.emit(Inst::IterMaps { it, keys, vals });
                        self.span = outer;
                        Lazy::Map { keys, vals }
                    }
                    BaseIter::Subsets { src, span } => {
                        let outer = std::mem::replace(&mut self.span, span);
                        self.emit(Inst::IterSubsets { it, src });
                        self.span = outer;
                        Lazy::Subset { src }
                    }
                };
                let (top, done) = (self.label(), self.label());
                let raw = self.reg();
                self.place(top);
                self.emit(Inst::IterNext { it, dst: raw, done });
                let elem = match lazy_base {
                    Lazy::Direct => raw,
                    Lazy::Map { keys, vals } => {
                        let dst = self.reg();
                        self.emit(Inst::Op3 { op: Op3::MapAt, dst, a: keys, b: vals, c: raw });
                        dst
                    }
                    Lazy::Subset { src } => {
                        let dst = self.reg();
                        self.emit(Inst::Op2 { op: Op2::SubsetAt, dst, a: src, b: raw });
                        dst
                    }
                };
                for step in steps {
                    match step {
                        CompiledStep::ExcludeEq(sv) => {
                            let eq = self.op2(Op2::Eq, elem, sv);
                            self.emit(Inst::Test { cond: eq, when: true, to: top });
                        }
                        CompiledStep::ExcludeSet(b_reg, b_dom) => {
                            let hit = self.op2_hint(Op2::In, elem, b_reg, b_dom);
                            self.emit(Inst::Test { cond: hit, when: true, to: top });
                        }
                        CompiledStep::IntersectSet(b_reg, b_dom) => {
                            let hit = self.op2_hint(Op2::In, elem, b_reg, b_dom);
                            self.emit(Inst::Test { cond: hit, when: false, to: top });
                        }
                        CompiledStep::Predicate(local, pred) => {
                            let mut pred_scope = scope.clone();
                            pred_scope.set(local, Bind::Reg(elem));
                            let ok = self.expr(pred, &mut pred_scope)?;
                            self.emit(Inst::Test { cond: ok, when: false, to: top });
                        }
                    }
                }
                body(self, scope, Bind::Reg(elem), it, done)?;
                self.emit(Inst::Jump { to: top });
                self.place(done);
                return Ok(());
            }
        }
        // Stream large product types (`Tuple` / `Struct`) in canonical lexicographic field order
        // without materializing the Cartesian product at compile time.
        if !defer_map
            && let Domain::Type(ty) = domain
            && let Some(field_tys) = self.streamable_product_fields(*ty)?
        {
            if field_tys.is_empty() {
                let it = self.code.iters;
                self.code.iters += 1;
                let one = self.konst(Word::int(1));
                let zero = self.konst(Word::int(0));
                self.emit(Inst::IterRange { it, lo: one, hi: zero, inclusive: true });
                return self.iter_loop(it, split, scope, |c, scope, raw, done| {
                    body(c, scope, Bind::Reg(raw), it, done)
                });
            }
            return self.each_product_type(&field_tys, scope, split, body);
        }
        let it = self.code.iters;
        self.code.iters += 1;
        let lazy = match domain {
            Domain::Set(set) => match &set.kind {
                ExprKind::Builtin(Builtin::RangeSet, args) => {
                    let (lo, hi) = (self.expr(&args[0], scope)?, self.expr(&args[1], scope)?);
                    self.emit(Inst::IterRange { it, lo, hi, inclusive: true });
                    Lazy::Direct
                }
                ExprKind::Builtin(Builtin::RangeSetExcl, args) => {
                    let (lo, hi) = (self.expr(&args[0], scope)?, self.expr(&args[1], scope)?);
                    self.emit(Inst::IterRange { it, lo, hi, inclusive: false });
                    Lazy::Direct
                }
                ExprKind::Builtin(Builtin::Maps, args) => {
                    let (keys, vals) = (self.expr(&args[0], scope)?, self.expr(&args[1], scope)?);
                    let outer = std::mem::replace(&mut self.span, set.span);
                    self.emit(Inst::IterMaps { it, keys, vals });
                    self.span = outer;
                    Lazy::Map { keys, vals }
                }
                ExprKind::Builtin(Builtin::Subsets, args) => {
                    let src = self.expr(&args[0], scope)?;
                    let outer = std::mem::replace(&mut self.span, set.span);
                    self.emit(Inst::IterSubsets { it, src });
                    self.span = outer;
                    Lazy::Subset { src }
                }
                _ => {
                    let src = self.expr(set, scope)?;
                    let s_dom = self.set_dom_of(set.ty);
                    self.emit(Inst::IterStart { it, src });
                    self.hint_last(s_dom);
                    Lazy::Direct
                }
            },
            Domain::Type(ty) => match *self.p.ty(*ty) {
                Type::Range { lo, hi } => {
                    let (lo_w, hi_w) = (self.consts[lo.index()], self.consts[hi.index()]);
                    let (lo_i, hi_i) =
                        (int_of(self.heap.store, lo_w), int_of(self.heap.store, hi_w));
                    let count = i128::from(hi_i) - i128::from(lo_i) + 1;
                    if count > MAX_ELEMENTS as i128 {
                        return Err(self.error(format!(
                            "the set {lo_i}..={hi_i} has more elements than spock builds"
                        )));
                    }
                    if count > 64 {
                        let (lo_r, hi_r) = (self.konst(lo_w), self.konst(hi_w));
                        self.emit(Inst::IterRange { it, lo: lo_r, hi: hi_r, inclusive: true });
                    } else {
                        let w = self.type_values(*ty)?;
                        let src = self.konst(w);
                        let s_dom = self.elem_set_dom(*ty);
                        self.emit(Inst::IterStart { it, src });
                        self.hint_last(s_dom);
                    }
                    Lazy::Direct
                }
                Type::Set(elem_ty) => {
                    let n = self.type_cardinality(elem_ty)?;
                    if n > MAX_SET_ELEMENTS as u64 {
                        return Err(self.error(format!(
                            "{} has 2^{} values, more than spock enumerates",
                            self.p.show(*ty),
                            n
                        )));
                    }
                    if n > 6 {
                        let base = self.type_values(elem_ty)?;
                        let src = self.konst(base);
                        self.emit(Inst::IterSubsets { it, src });
                        Lazy::Subset { src }
                    } else {
                        let w = self.type_values(*ty)?;
                        let src = self.konst(w);
                        let s_dom = self.elem_set_dom(*ty);
                        self.emit(Inst::IterStart { it, src });
                        self.hint_last(s_dom);
                        Lazy::Direct
                    }
                }
                _ => {
                    let w = self.type_values(*ty)?;
                    let src = self.konst(w);
                    let s_dom = self.elem_set_dom(*ty);
                    self.emit(Inst::IterStart { it, src });
                    self.hint_last(s_dom);
                    Lazy::Direct
                }
            },
        };
        self.iter_loop(it, split, scope, |c, scope, raw, done| {
            let bind = match lazy {
                Lazy::Direct => Bind::Reg(raw),
                Lazy::Map { keys, vals } if defer_map => Bind::MapAt { keys, vals, idx: raw },
                Lazy::Map { keys, vals } => {
                    let elem = c.reg();
                    c.emit(Inst::Op3 { op: Op3::MapAt, dst: elem, a: keys, b: vals, c: raw });
                    Bind::Reg(elem)
                }
                Lazy::Subset { src } => {
                    let elem = c.reg();
                    c.emit(Inst::Op2 { op: Op2::SubsetAt, dst: elem, a: src, b: raw });
                    Bind::Reg(elem)
                }
            };
            body(c, scope, bind, it, done)
        })
    }

    fn expr_is_infallible(&mut self, e: &Expr) -> bool {
        !self.hoist.can_fail(e) || self.known_int(e).is_some() || self.is_literal(e)
    }

    fn const_set_word(&mut self, e: &Expr) -> Option<Word> {
        match &e.kind {
            ExprKind::Const(id) => self.consts.get(id.index()).copied(),
            _ if self.is_literal(e) => Some(self.literal(e)),
            _ => None,
        }
    }

    fn domain_is_infallible(&mut self, domain: &Domain) -> bool {
        match domain {
            Domain::Type(ty) => self.type_cardinality(*ty).is_ok(),
            Domain::Set(set) => match &set.kind {
                ExprKind::Builtin(Builtin::RangeSet | Builtin::RangeSetExcl, args) => {
                    self.expr_is_infallible(&args[0]) && self.expr_is_infallible(&args[1])
                }
                ExprKind::Builtin(Builtin::Maps, args) => {
                    if let (Some(k), Some(v)) =
                        (self.const_set_word(&args[0]), self.const_set_word(&args[1]))
                    {
                        self.heap.maps_count(k, v).is_ok()
                    } else {
                        false
                    }
                }
                ExprKind::Builtin(Builtin::Subsets, args) => {
                    if let Some(s) = self.const_set_word(&args[0]) {
                        self.heap.subsets_count(s).is_ok()
                    } else {
                        false
                    }
                }
                _ => self.expr_is_infallible(set),
            },
        }
    }

    fn subset_domain_base<'e>(&self, domain: &'e Domain) -> Option<SubsetBase<'e>> {
        match domain {
            Domain::Set(set) => match &set.kind {
                ExprKind::Builtin(Builtin::Subsets, args) if args.len() == 1 => {
                    Some(SubsetBase::Expr(&args[0], set.span))
                }
                _ => None,
            },
            Domain::Type(ty) => match *self.p.ty(*ty) {
                Type::Set(elem_ty) => Some(SubsetBase::TypeSet(*ty, elem_ty)),
                _ => None,
            },
        }
    }

    fn subset_guard_infallible(&mut self, g: &SubsetGuard<'_>) -> bool {
        match g {
            SubsetGuard::Upper(e)
            | SubsetGuard::Lower(e)
            | SubsetGuard::Member(e)
            | SubsetGuard::NotMember(e)
            | SubsetGuard::Card(_, e) => self.expr_is_infallible(e),
            SubsetGuard::NonEmpty | SubsetGuard::Empty => true,
        }
    }

    fn parse_subset_guard_atom<'e>(&self, e: &'e Expr, target: LocalId) -> Option<SubsetGuard<'e>> {
        let is_target = |n: &Expr| matches!(n.kind, ExprKind::Local(l) if l == target);
        let is_target_len = |n: &Expr| matches!(&n.kind, ExprKind::Builtin(Builtin::Len, args) if args.len() == 1 && is_target(&args[0]));
        let is_empty_set = |n: &Expr| matches!(&n.kind, ExprKind::Set(xs) if xs.is_empty());
        let is_zero = |n: &Expr| self.known_int(n) == Some(0);
        let swap_card = |op: CardOp| match op {
            CardOp::Eq => CardOp::Eq,
            CardOp::Le => CardOp::Ge,
            CardOp::Ge => CardOp::Le,
            CardOp::Lt => CardOp::Gt,
            CardOp::Gt => CardOp::Lt,
        };
        let to_card = |op: BinOp| match op {
            BinOp::Eq => Some(CardOp::Eq),
            BinOp::Le => Some(CardOp::Le),
            BinOp::Ge => Some(CardOp::Ge),
            BinOp::Lt => Some(CardOp::Lt),
            BinOp::Gt => Some(CardOp::Gt),
            _ => None,
        };
        match &e.kind {
            ExprKind::Binary(BinOp::Subset, a, b) => {
                if is_target(a) && !expr_mentions_local(b, target) {
                    Some(SubsetGuard::Upper(b))
                } else if is_target(b) && !expr_mentions_local(a, target) {
                    Some(SubsetGuard::Lower(a))
                } else {
                    None
                }
            }
            ExprKind::Binary(BinOp::In, x, s) => {
                (is_target(s) && !expr_mentions_local(x, target)).then_some(SubsetGuard::Member(x))
            }
            ExprKind::Unary(UnOp::Not, inner) => match &inner.kind {
                ExprKind::Binary(BinOp::In, x, s)
                    if is_target(s) && !expr_mentions_local(x, target) =>
                {
                    Some(SubsetGuard::NotMember(x))
                }
                ExprKind::Binary(BinOp::Eq, a, b)
                    if (is_target_len(a) && is_zero(b))
                        || (is_zero(a) && is_target_len(b))
                        || (is_target(a) && is_empty_set(b))
                        || (is_empty_set(a) && is_target(b)) =>
                {
                    Some(SubsetGuard::NonEmpty)
                }
                ExprKind::Binary(BinOp::Ne, a, b)
                    if (is_target_len(a) && is_zero(b))
                        || (is_zero(a) && is_target_len(b))
                        || (is_target(a) && is_empty_set(b))
                        || (is_empty_set(a) && is_target(b)) =>
                {
                    Some(SubsetGuard::Empty)
                }
                ExprKind::Binary(op @ (BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge), a, b) => {
                    let negated = match op {
                        BinOp::Lt => CardOp::Ge,
                        BinOp::Le => CardOp::Gt,
                        BinOp::Gt => CardOp::Le,
                        BinOp::Ge => CardOp::Lt,
                        _ => unreachable!(),
                    };
                    if is_target_len(a) && !expr_mentions_local(b, target) {
                        Some(SubsetGuard::Card(negated, b))
                    } else if is_target_len(b) && !expr_mentions_local(a, target) {
                        Some(SubsetGuard::Card(swap_card(negated), a))
                    } else {
                        None
                    }
                }
                _ => None,
            },
            ExprKind::Binary(BinOp::Eq, a, b) => {
                if (is_target(a) && is_empty_set(b)) || (is_empty_set(a) && is_target(b)) {
                    Some(SubsetGuard::Empty)
                } else if is_target_len(a) && !expr_mentions_local(b, target) {
                    Some(SubsetGuard::Card(CardOp::Eq, b))
                } else if is_target_len(b) && !expr_mentions_local(a, target) {
                    Some(SubsetGuard::Card(CardOp::Eq, a))
                } else {
                    None
                }
            }
            ExprKind::Binary(BinOp::Ne, a, b) => {
                if (is_target(a) && is_empty_set(b))
                    || (is_empty_set(a) && is_target(b))
                    || (is_target_len(a) && is_zero(b))
                    || (is_zero(a) && is_target_len(b))
                {
                    Some(SubsetGuard::NonEmpty)
                } else {
                    None
                }
            }
            ExprKind::Binary(op, a, b) if let Some(cop) = to_card(*op) => {
                if is_target_len(a) && !expr_mentions_local(b, target) {
                    Some(SubsetGuard::Card(cop, b))
                } else if is_target_len(b) && !expr_mentions_local(a, target) {
                    Some(SubsetGuard::Card(swap_card(cop), a))
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    fn split_subset_conjuncts<'e>(
        &mut self,
        target: LocalId,
        conjuncts: &[&'e Expr],
        allow_fallible: bool,
        forbidden_local: Option<LocalId>,
    ) -> (Vec<SubsetGuard<'e>>, Vec<&'e Expr>, bool) {
        let mut guards = Vec::new();
        let mut remaining = Vec::new();
        let mut stopped = false;
        for &c in conjuncts {
            if stopped {
                remaining.push(c);
                continue;
            }
            let mentions_forbidden = forbidden_local.is_some_and(|fl| expr_mentions_local(c, fl));
            if !mentions_forbidden && let Some(g) = self.parse_subset_guard_atom(c, target) {
                let infallible = self.subset_guard_infallible(&g);
                if infallible || (allow_fallible && remaining.is_empty()) {
                    guards.push(g);
                    continue;
                }
                remaining.push(c);
                stopped = true;
                continue;
            }
            remaining.push(c);
            if !self.expr_is_infallible(c) {
                stopped = true;
            }
        }
        (guards, remaining, stopped)
    }

    fn extract_subset_guards_expr<'e>(
        &mut self,
        target: LocalId,
        cond: &'e Expr,
        allow_fallible: bool,
    ) -> Option<(Vec<SubsetGuard<'e>>, Option<Expr>)> {
        let mut conjuncts = Vec::new();
        flatten_and(cond, &mut conjuncts);
        let (guards, remaining, _) =
            self.split_subset_conjuncts(target, &conjuncts, allow_fallible, None);
        if guards.is_empty() {
            return None;
        }
        Some((guards, rebuild_and(&remaining)))
    }

    fn extract_subset_guards_quant<'e>(
        &mut self,
        exists: bool,
        target: LocalId,
        body: &'e Expr,
    ) -> Option<(Vec<SubsetGuard<'e>>, Option<Expr>)> {
        if exists {
            return self.extract_subset_guards_expr(target, body, true);
        }
        let mut ants = Vec::new();
        let mut cons = body;
        while let ExprKind::Binary(BinOp::Implies, a, b) = &cons.kind {
            ants.push(a.as_ref());
            cons = b.as_ref();
        }
        if ants.is_empty() {
            return None;
        }
        let mut conjuncts = Vec::new();
        for a in ants {
            flatten_and(a, &mut conjuncts);
        }
        let (guards, remaining, _) = self.split_subset_conjuncts(target, &conjuncts, true, None);
        if guards.is_empty() {
            return None;
        }
        let rem_body = match rebuild_and(&remaining) {
            None => cons.clone(),
            Some(rem_ant) => Expr {
                kind: ExprKind::Binary(BinOp::Implies, Box::new(rem_ant), Box::new(cons.clone())),
                ty: body.ty,
                span: body.span,
            },
        };
        Some((guards, Some(rem_body)))
    }

    fn extract_subset_guards_step<'e>(
        &mut self,
        target: LocalId,
        then: &'e Step,
        splits: bool,
    ) -> Option<(Vec<SubsetGuard<'e>>, Step)> {
        let mut conjuncts = Vec::new();
        let mut cur = then;
        while let Step::If { cond, then: next, otherwise } = cur
            && matches!(otherwise.as_ref(), Step::Stop)
        {
            flatten_and(cond, &mut conjuncts);
            cur = next;
        }
        let (mut guards, remaining, stopped) =
            self.split_subset_conjuncts(target, &conjuncts, !splits, None);
        // Also peek through an immediately nested infallible `Step::OneOf` (such as
        // `any corr in PROCS.subsets(), pc in maps(PROCS, {V0, V1}) { require corr.len() == k; }`)
        // to hoist infallible outer subset guards before the inner loop.
        let tail = if !stopped
            && let Step::OneOf { local: inner_local, domain: inner_dom, then: inner_then } = cur
            && *inner_local != target
            && self.domain_is_infallible(inner_dom)
        {
            let mut inner_conj = Vec::new();
            let mut inner_cur = inner_then.as_ref();
            while let Step::If { cond, then: next, otherwise } = inner_cur
                && matches!(otherwise.as_ref(), Step::Stop)
            {
                flatten_and(cond, &mut inner_conj);
                inner_cur = next;
            }
            let (inner_guards, inner_rem, _) =
                self.split_subset_conjuncts(target, &inner_conj, false, Some(*inner_local));
            if inner_guards.is_empty() {
                cur.clone()
            } else {
                guards.extend(inner_guards);
                let rebuilt_inner = match rebuild_and(&inner_rem) {
                    Some(cond) => Step::If {
                        cond,
                        then: Box::new(inner_cur.clone()),
                        otherwise: Box::new(Step::Stop),
                    },
                    None => inner_cur.clone(),
                };
                Step::OneOf {
                    local: *inner_local,
                    domain: inner_dom.clone(),
                    then: Box::new(rebuilt_inner),
                }
            }
        } else {
            cur.clone()
        };
        if guards.is_empty() {
            return None;
        }
        let rest = match rebuild_and(&remaining) {
            Some(cond) => Step::If { cond, then: Box::new(tail), otherwise: Box::new(Step::Stop) },
            None => tail,
        };
        Some((guards, rest))
    }

    fn emit_min_reg(&mut self, a: Reg, b: Reg) -> Reg {
        let dst = self.reg();
        self.emit(Inst::Move { dst, src: a });
        let lt = self.op2(Op2::Lt, b, a);
        let keep = self.label();
        self.emit(Inst::Test { cond: lt, when: false, to: keep });
        self.emit(Inst::Move { dst, src: b });
        self.place(keep);
        dst
    }

    fn emit_max_reg(&mut self, a: Reg, b: Reg) -> Reg {
        let dst = self.reg();
        self.emit(Inst::Move { dst, src: a });
        let gt = self.op2(Op2::Gt, b, a);
        let keep = self.label();
        self.emit(Inst::Test { cond: gt, when: false, to: keep });
        self.emit(Inst::Move { dst, src: b });
        self.place(keep);
        dst
    }

    fn emit_subset_nonempty_check(
        &mut self,
        lo_reg: Option<Reg>,
        hi_reg: Reg,
        card_lo_reg: Option<Reg>,
        card_hi_reg: Option<Reg>,
        d_dom: SetDom,
        skip_all: Label,
    ) {
        if let Some(lo) = lo_reg {
            let ok = self.op2_hint(Op2::Subset, lo, hi_reg, d_dom);
            self.emit(Inst::Test { cond: ok, when: false, to: skip_all });
        }
        if card_lo_reg.is_some() || card_hi_reg.is_some() {
            let lo_len = match lo_reg {
                Some(lo) => self.op1_hint(Op1::Len, lo, d_dom),
                None => self.konst(Word::int(0)),
            };
            let hi_len = self.op1_hint(Op1::Len, hi_reg, d_dom);
            let eff_lo = match card_lo_reg {
                Some(cl) => self.emit_max_reg(lo_len, cl),
                None => lo_len,
            };
            let eff_hi = match card_hi_reg {
                Some(ch) => self.emit_min_reg(hi_len, ch),
                None => hi_len,
            };
            let ok = self.op2(Op2::Le, eff_lo, eff_hi);
            self.emit(Inst::Test { cond: ok, when: false, to: skip_all });
        }
    }

    /// Unified subset bound narrowing for `D.subsets()` and `Domain::Type(Set<T>)`:
    /// handles `r <= hi`, `lo <= r`, `x in r`, `!(x in r)`, and Pascal cardinality rank
    /// intervals (`r.len() <op> k`, `r != {}`, `r == {}`) in exact canonical order,
    /// preserving `Split`/`Unsplit` parity and exact fallible-guard evaluation order.
    fn each_bind_subsets_narrowed(
        &mut self,
        base: SubsetBase<'_>,
        guards: &[SubsetGuard<'_>],
        scope: &mut Scope,
        split: Option<bool>,
        body: impl FnOnce(&mut Self, &mut Scope, Reg, u32, Label) -> R<()>,
    ) -> R<()> {
        const MAX_BITS: i32 = 54;
        let it = self.code.iters;
        self.code.iters += 1;

        let (d_reg, d_dom, subsets_span, const_m) = match base {
            SubsetBase::TypeSet(ty, elem_ty) => {
                let n = self.type_cardinality(elem_ty)?;
                if n > MAX_SET_ELEMENTS as u64 {
                    return Err(self.error(format!(
                        "{} has 2^{} values, more than spock enumerates",
                        self.p.show(ty),
                        n
                    )));
                }
                let w = self.type_values(elem_ty)?;
                let r = self.konst(w);
                (r, self.elem_set_dom(elem_ty), self.span, Some(n))
            }
            SubsetBase::Expr(dom_expr, span) => {
                let const_m = self
                    .const_set_word(dom_expr)
                    .map(|w| crate::rt::set_len(self.heap.store, w) as u64);
                let r = self.expr(dom_expr, scope)?;
                (r, self.set_dom_of(dom_expr.ty), span, const_m)
            }
        };

        // Compile-time constant Pascal fast path when the base set size and all cardinality
        // bounds are known constants and there are no set-bound/membership guards.
        if let Some(m) = const_m
            && m <= MAX_BITS as u64
            && guards.iter().all(|g| {
                matches!(g, SubsetGuard::NonEmpty | SubsetGuard::Empty)
                    || matches!(g, SubsetGuard::Card(_, e) if self.known_int(e).is_some())
            })
        {
            let mut a: i128 = 0;
            let mut b: i128 = i128::from(m);
            for g in guards {
                match g {
                    SubsetGuard::NonEmpty => a = a.max(1),
                    SubsetGuard::Empty => b = b.min(0),
                    SubsetGuard::Card(op, e) => {
                        let k = i128::from(self.known_int(e).unwrap_or(0));
                        match op {
                            CardOp::Eq => {
                                a = a.max(k);
                                b = b.min(k);
                            }
                            CardOp::Le => b = b.min(k),
                            CardOp::Ge => a = a.max(k),
                            CardOp::Lt => b = b.min(k - 1),
                            CardOp::Gt => a = a.max(k + 1),
                        }
                    }
                    _ => unreachable!("verified above"),
                }
            }
            let (rank_lo, rank_hi) = if b < 0 || a > b || a > i128::from(m) {
                (0u64, 0u64)
            } else {
                pascal_rank_interval(m, a as u64, b as u64).unwrap_or_default()
            };
            let lo_w = self.heap.int(rank_lo as i64);
            let hi_w = self.heap.int(rank_hi as i64);
            let (lo_r, hi_r) = (self.konst(lo_w), self.konst(hi_w));
            self.emit(Inst::IterRange { it, lo: lo_r, hi: hi_r, inclusive: false });
            return self.iter_loop(it, split, scope, |c, scope, raw, done| {
                let elem = c.op2(Op2::SubsetAt, d_reg, raw);
                body(c, scope, elem, it, done)
            });
        }

        // Enforce `|D| <= 54` (`MAX_STREAMED_SUBSET_BITS`) before evaluating any guards so
        // `SubsetAt` never sees a base > 54 elements and error order matches `IterSubsets`.
        if !matches!(const_m, Some(m) if m <= MAX_BITS as u64) {
            let d_len = self.op1_hint(Op1::Len, d_reg, d_dom);
            let max_k = self.konst(Word::int(MAX_BITS));
            let ok = self.op2(Op2::Le, d_len, max_k);
            let bits_ok = self.label();
            self.emit(Inst::Test { cond: ok, when: true, to: bits_ok });
            let outer_span = std::mem::replace(&mut self.span, subsets_span);
            self.emit(Inst::IterSubsets { it, src: d_reg });
            self.span = outer_span;
            self.place(bits_ok);
        }

        let skip_all = self.label();
        let mut hi_reg = d_reg;
        let mut lo_reg: Option<Reg> = None;
        let mut card_lo_reg: Option<Reg> = None;
        let mut card_hi_reg: Option<Reg> = None;
        let zero_k = self.konst(Word::int(0));
        let one_k = self.konst(Word::int(1));
        let max_k = self.konst(Word::int(MAX_BITS));

        for (idx, g) in guards.iter().enumerate() {
            if idx > 0 && !self.subset_guard_infallible(g) {
                self.emit_subset_nonempty_check(
                    lo_reg,
                    hi_reg,
                    card_lo_reg,
                    card_hi_reg,
                    d_dom,
                    skip_all,
                );
            }
            match g {
                SubsetGuard::Upper(hi_expr) => {
                    let r = self.expr(hi_expr, scope)?;
                    hi_reg = self.op2_hint(Op2::Intersect, hi_reg, r, d_dom);
                }
                SubsetGuard::Lower(lo_expr) => {
                    let r = self.expr(lo_expr, scope)?;
                    lo_reg = Some(match lo_reg {
                        Some(prev) => self.op2_hint(Op2::Union, prev, r, d_dom),
                        None => r,
                    });
                }
                SubsetGuard::Member(x_expr) => {
                    let x = self.expr(x_expr, scope)?;
                    let prev = lo_reg.unwrap_or_else(|| self.konst(Word::EMPTY_SET));
                    lo_reg = Some(self.op2_hint(Op2::With, prev, x, d_dom));
                }
                SubsetGuard::NotMember(x_expr) => {
                    let x = self.expr(x_expr, scope)?;
                    hi_reg = self.op2_hint(Op2::Without, hi_reg, x, d_dom);
                }
                SubsetGuard::NonEmpty => {
                    let cl = *card_lo_reg.get_or_insert_with(|| self.fresh(Word::int(0)));
                    let lt = self.op2(Op2::Lt, cl, one_k);
                    let keep = self.label();
                    self.emit(Inst::Test { cond: lt, when: false, to: keep });
                    self.emit(Inst::Move { dst: cl, src: one_k });
                    self.place(keep);
                }
                SubsetGuard::Empty => {
                    let ch = *card_hi_reg.get_or_insert_with(|| self.fresh(Word::int(MAX_BITS)));
                    self.emit(Inst::Move { dst: ch, src: zero_k });
                }
                SubsetGuard::Card(op, k_expr) => {
                    let k = self.expr(k_expr, scope)?;
                    // Overflow-proof clamping into `[0, 54]` before any `k ± 1` arithmetic.
                    match op {
                        CardOp::Ge => {
                            let over = self.op2(Op2::Gt, k, max_k);
                            self.emit(Inst::Test { cond: over, when: true, to: skip_all });
                            let cl = *card_lo_reg.get_or_insert_with(|| self.fresh(Word::int(0)));
                            let better = self.op2(Op2::Gt, k, cl);
                            let keep = self.label();
                            self.emit(Inst::Test { cond: better, when: false, to: keep });
                            self.emit(Inst::Move { dst: cl, src: k });
                            self.place(keep);
                        }
                        CardOp::Gt => {
                            let cl = *card_lo_reg.get_or_insert_with(|| self.fresh(Word::int(0)));
                            let over = self.op2(Op2::Ge, k, max_k);
                            self.emit(Inst::Test { cond: over, when: true, to: skip_all });
                            let nonneg = self.op2(Op2::Ge, k, zero_k);
                            let skip_upd = self.label();
                            self.emit(Inst::Test { cond: nonneg, when: false, to: skip_upd });
                            let kp1 = self.op2(Op2::Add, k, one_k);
                            let better = self.op2(Op2::Gt, kp1, cl);
                            self.emit(Inst::Test { cond: better, when: false, to: skip_upd });
                            self.emit(Inst::Move { dst: cl, src: kp1 });
                            self.place(skip_upd);
                        }
                        CardOp::Le => {
                            let ch =
                                *card_hi_reg.get_or_insert_with(|| self.fresh(Word::int(MAX_BITS)));
                            let under = self.op2(Op2::Lt, k, zero_k);
                            self.emit(Inst::Test { cond: under, when: true, to: skip_all });
                            let better = self.op2(Op2::Lt, k, ch);
                            let keep = self.label();
                            self.emit(Inst::Test { cond: better, when: false, to: keep });
                            self.emit(Inst::Move { dst: ch, src: k });
                            self.place(keep);
                        }
                        CardOp::Lt => {
                            let ch =
                                *card_hi_reg.get_or_insert_with(|| self.fresh(Word::int(MAX_BITS)));
                            let under = self.op2(Op2::Le, k, zero_k);
                            self.emit(Inst::Test { cond: under, when: true, to: skip_all });
                            let in_range = self.op2(Op2::Le, k, max_k);
                            let skip_upd = self.label();
                            self.emit(Inst::Test { cond: in_range, when: false, to: skip_upd });
                            let km1 = self.op2(Op2::Sub, k, one_k);
                            let better = self.op2(Op2::Lt, km1, ch);
                            self.emit(Inst::Test { cond: better, when: false, to: skip_upd });
                            self.emit(Inst::Move { dst: ch, src: km1 });
                            self.place(skip_upd);
                        }
                        CardOp::Eq => {
                            let cl = *card_lo_reg.get_or_insert_with(|| self.fresh(Word::int(0)));
                            let ch =
                                *card_hi_reg.get_or_insert_with(|| self.fresh(Word::int(MAX_BITS)));
                            let under = self.op2(Op2::Lt, k, zero_k);
                            self.emit(Inst::Test { cond: under, when: true, to: skip_all });
                            let over = self.op2(Op2::Gt, k, max_k);
                            self.emit(Inst::Test { cond: over, when: true, to: skip_all });
                            let better_lo = self.op2(Op2::Gt, k, cl);
                            let keep_lo = self.label();
                            self.emit(Inst::Test { cond: better_lo, when: false, to: keep_lo });
                            self.emit(Inst::Move { dst: cl, src: k });
                            self.place(keep_lo);
                            let better_hi = self.op2(Op2::Lt, k, ch);
                            let keep_hi = self.label();
                            self.emit(Inst::Test { cond: better_hi, when: false, to: keep_hi });
                            self.emit(Inst::Move { dst: ch, src: k });
                            self.place(keep_hi);
                        }
                    }
                }
            }
        }

        let (stream_src, lo_len) = if let Some(lo) = lo_reg {
            let ok = self.op2_hint(Op2::Subset, lo, hi_reg, d_dom);
            self.emit(Inst::Test { cond: ok, when: false, to: skip_all });
            let diff = self.op2_hint(Op2::Diff, hi_reg, lo, d_dom);
            let len = self.op1_hint(Op1::Len, lo, d_dom);
            (diff, len)
        } else {
            (hi_reg, zero_k)
        };

        if card_lo_reg.is_some() || card_hi_reg.is_some() {
            let m = self.op1_hint(Op1::Len, stream_src, d_dom);
            let hi_len = self.op2(Op2::Add, lo_len, m);
            let eff_lo = match card_lo_reg {
                Some(cl) => self.emit_max_reg(lo_len, cl),
                None => lo_len,
            };
            let eff_hi = match card_hi_reg {
                Some(ch) => self.emit_min_reg(hi_len, ch),
                None => hi_len,
            };
            let ok = self.op2(Op2::Le, eff_lo, eff_hi);
            self.emit(Inst::Test { cond: ok, when: false, to: skip_all });
            let a_adj = self.op2(Op2::Sub, eff_lo, lo_len);
            let b_adj = self.op2(Op2::Sub, eff_hi, lo_len);
            // Compute Pascal prefix sums `[sum_{i<a_adj} C(m,i), sum_{i<=b_adj} C(m,i))`
            // in one pass (`0 <= a_adj <= b_adj <= m <= 54`; `C(54,26)*28 < i64::MAX`).
            let pascal_it = self.code.iters;
            self.code.iters += 1;
            let sum = self.fresh(Word::int(0));
            let term = self.fresh(Word::int(1));
            let rank_lo = self.fresh(Word::int(0));
            self.emit(Inst::IterRange { it: pascal_it, lo: zero_k, hi: b_adj, inclusive: true });
            let (ptop, pdone) = (self.label(), self.label());
            let idx_r = self.reg();
            self.place(ptop);
            self.emit(Inst::IterNext { it: pascal_it, dst: idx_r, done: pdone });
            let at_a = self.op2(Op2::Eq, idx_r, a_adj);
            let not_a = self.label();
            self.emit(Inst::Test { cond: at_a, when: false, to: not_a });
            self.emit(Inst::Move { dst: rank_lo, src: sum });
            self.place(not_a);
            let next_sum = self.op2(Op2::Add, sum, term);
            self.emit(Inst::Move { dst: sum, src: next_sum });
            let more = self.op2(Op2::Lt, idx_r, b_adj);
            let skip_term = self.label();
            self.emit(Inst::Test { cond: more, when: false, to: skip_term });
            let numer_f = self.op2(Op2::Sub, m, idx_r);
            let prod = self.op2(Op2::Mul, term, numer_f);
            let denom = self.op2(Op2::Add, idx_r, one_k);
            let next_term = self.op2(Op2::Div, prod, denom);
            self.emit(Inst::Move { dst: term, src: next_term });
            self.place(skip_term);
            self.emit(Inst::Jump { to: ptop });
            self.place(pdone);
            self.emit(Inst::IterRange { it, lo: rank_lo, hi: sum, inclusive: false });
        } else {
            let outer_span = std::mem::replace(&mut self.span, subsets_span);
            self.emit(Inst::IterSubsets { it, src: stream_src });
            self.span = outer_span;
        }

        self.iter_loop(it, split, scope, |c, scope, raw, done| {
            let sub = c.op2(Op2::SubsetAt, stream_src, raw);
            let elem = match lo_reg {
                Some(lo) => c.op2_hint(Op2::Union, lo, sub, d_dom),
                None => sub,
            };
            body(c, scope, elem, it, done)
        })?;
        self.place(skip_all);
        Ok(())
    }

    /// Whether `q_dom` statically denotes the exact same finite key set as `keys_expr`.
    fn same_key_domain(&mut self, keys_expr: &Expr, q_dom: &Domain) -> bool {
        match q_dom {
            Domain::Set(q_set) => {
                if same_simple_expr(keys_expr, q_set) {
                    return true;
                }
                if let (Some(k_w), Some(q_w)) =
                    (self.const_set_word(keys_expr), self.const_set_word(q_set))
                {
                    return k_w == q_w;
                }
                false
            }
            Domain::Type(ty) => {
                let Some(k_w) = self.const_set_word(keys_expr) else {
                    return false;
                };
                if !matches!(self.type_cardinality(*ty), Ok(n) if n <= FOLD_MAX as u64) {
                    return false;
                }
                self.type_values(*ty).ok() == Some(k_w)
            }
        }
    }

    /// Attempts to parse a guard conjunct on map local `f_local` over `maps(keys_expr, V)`.
    fn parse_map_guard_atom<'e>(
        &mut self,
        e: &'e Expr,
        f_local: LocalId,
        keys_expr: &Expr,
    ) -> Option<MapGuard<'e>> {
        let is_f_idx = |n: &'e Expr| -> Option<(&'e Expr, Span)> {
            match &n.kind {
                ExprKind::Index(base, key)
                    if matches!(base.kind, ExprKind::Local(l) if l == f_local)
                        && !expr_mentions_local(key, f_local) =>
                {
                    Some((key, n.span))
                }
                _ => None,
            }
        };
        match &e.kind {
            // `all k in K' { body }` where `K' == K` statically.
            ExprKind::Quant { exists: false, binders, body } if binders.len() == 1 => {
                let (k_local, q_dom) = &binders[0];
                if *k_local == f_local || !self.same_key_domain(keys_expr, q_dom) {
                    return None;
                }
                let is_fk = |n: &Expr| {
                    matches!(
                        &n.kind,
                        ExprKind::Index(base, key)
                            if matches!(base.kind, ExprKind::Local(fl) if fl == f_local)
                                && matches!(key.kind, ExprKind::Local(kl) if kl == *k_local)
                    )
                };
                let free_of_fk = |n: &Expr| {
                    !expr_mentions_local(n, f_local) && !expr_mentions_local(n, *k_local)
                };
                // Fast O(1) uniform patterns: `f[k] == v`, `f[k] != v`, `f[k] in S`, `!(f[k] in S)`.
                match &body.kind {
                    ExprKind::Binary(BinOp::Eq, a, b) => {
                        if is_fk(a) && free_of_fk(b) && self.expr_is_infallible(b) {
                            return Some(MapGuard::UniformEq(b));
                        }
                        if is_fk(b) && free_of_fk(a) && self.expr_is_infallible(a) {
                            return Some(MapGuard::UniformEq(a));
                        }
                    }
                    ExprKind::Binary(BinOp::Ne, a, b) => {
                        if is_fk(a) && free_of_fk(b) && self.expr_is_infallible(b) {
                            return Some(MapGuard::UniformNe(b));
                        }
                        if is_fk(b) && free_of_fk(a) && self.expr_is_infallible(a) {
                            return Some(MapGuard::UniformNe(a));
                        }
                    }
                    ExprKind::Binary(BinOp::In, a, s)
                        if is_fk(a) && free_of_fk(s) && self.expr_is_infallible(s) =>
                    {
                        return Some(MapGuard::UniformIn(s));
                    }
                    ExprKind::Unary(UnOp::Not, inner) => {
                        if let ExprKind::Binary(BinOp::In, a, s) = &inner.kind
                            && is_fk(a)
                            && free_of_fk(s)
                            && self.expr_is_infallible(s)
                        {
                            return Some(MapGuard::UniformNotIn(s));
                        }
                    }
                    _ => {}
                }
                // General uniform or per-key infallible predicate `P(k, f[k])`:
                // replace every `f[k]` with `Local(f_local)` and verify no bare `f` remains.
                let (pred_expr, mentions_k) = subst_map_lookup(body, f_local, *k_local)?;
                if !self.expr_is_infallible(&pred_expr) {
                    return None;
                }
                if mentions_k {
                    Some(MapGuard::PerKeyPred(*k_local, f_local, pred_expr))
                } else {
                    Some(MapGuard::UniformPred(f_local, pred_expr))
                }
            }
            ExprKind::Binary(BinOp::Eq, a, b) => {
                if let Some((k, span)) = is_f_idx(a)
                    && !expr_mentions_local(b, f_local)
                    && self.expr_is_infallible(k)
                    && self.expr_is_infallible(b)
                {
                    return Some(MapGuard::PointEq(k, b, span));
                }
                if let Some((k, span)) = is_f_idx(b)
                    && !expr_mentions_local(a, f_local)
                    && self.expr_is_infallible(k)
                    && self.expr_is_infallible(a)
                {
                    return Some(MapGuard::PointEq(k, a, span));
                }
                None
            }
            ExprKind::Binary(BinOp::Ne, a, b) => {
                if let Some((k, span)) = is_f_idx(a)
                    && !expr_mentions_local(b, f_local)
                    && self.expr_is_infallible(k)
                    && self.expr_is_infallible(b)
                {
                    return Some(MapGuard::PointNe(k, b, span));
                }
                if let Some((k, span)) = is_f_idx(b)
                    && !expr_mentions_local(a, f_local)
                    && self.expr_is_infallible(k)
                    && self.expr_is_infallible(a)
                {
                    return Some(MapGuard::PointNe(k, a, span));
                }
                None
            }
            ExprKind::Binary(BinOp::In, a, s) => {
                if let Some((k, span)) = is_f_idx(a)
                    && !expr_mentions_local(s, f_local)
                    && self.expr_is_infallible(k)
                    && self.expr_is_infallible(s)
                {
                    return Some(MapGuard::PointIn(k, s, span));
                }
                None
            }
            ExprKind::Unary(UnOp::Not, inner) => {
                if let ExprKind::Binary(BinOp::In, a, s) = &inner.kind
                    && let Some((k, span)) = is_f_idx(a)
                    && !expr_mentions_local(s, f_local)
                    && self.expr_is_infallible(k)
                    && self.expr_is_infallible(s)
                {
                    return Some(MapGuard::PointNotIn(k, s, span));
                }
                None
            }
            _ => None,
        }
    }

    fn split_map_conjuncts<'e>(
        &mut self,
        f_local: LocalId,
        keys_expr: &Expr,
        conjuncts: &[&'e Expr],
    ) -> (Vec<MapGuard<'e>>, Vec<&'e Expr>) {
        let mut guards = Vec::new();
        let mut remaining = Vec::new();
        let mut stopped = false;
        for &c in conjuncts {
            if stopped {
                remaining.push(c);
                continue;
            }
            if let Some(g) = self.parse_map_guard_atom(c, f_local, keys_expr) {
                // Point guards index `f[k]` and can fail with `"the key isn't in the map"` if
                // `k ∉ K`, so never pull them past an earlier unextracted guard.
                if !g.is_point() || remaining.is_empty() {
                    guards.push(g);
                    continue;
                }
                remaining.push(c);
                stopped = true;
                continue;
            }
            remaining.push(c);
            if !self.expr_is_infallible(c) {
                stopped = true;
            }
        }
        (guards, remaining)
    }

    fn extract_map_guards_expr<'e>(
        &mut self,
        f_local: LocalId,
        keys_expr: &Expr,
        cond: &'e Expr,
    ) -> Option<(Vec<MapGuard<'e>>, Option<Expr>)> {
        let mut conjuncts = Vec::new();
        flatten_and(cond, &mut conjuncts);
        let (guards, remaining) = self.split_map_conjuncts(f_local, keys_expr, &conjuncts);
        if guards.is_empty() {
            return None;
        }
        Some((guards, rebuild_and(&remaining)))
    }

    fn extract_map_guards_quant<'e>(
        &mut self,
        exists: bool,
        f_local: LocalId,
        keys_expr: &Expr,
        body: &'e Expr,
    ) -> Option<(Vec<MapGuard<'e>>, Option<Expr>)> {
        if exists {
            return self.extract_map_guards_expr(f_local, keys_expr, body);
        }
        let mut ants = Vec::new();
        let mut cons = body;
        while let ExprKind::Binary(BinOp::Implies, a, b) = &cons.kind {
            ants.push(a.as_ref());
            cons = b.as_ref();
        }
        if ants.is_empty() {
            return None;
        }
        let mut conjuncts = Vec::new();
        for a in ants {
            flatten_and(a, &mut conjuncts);
        }
        let (guards, remaining) = self.split_map_conjuncts(f_local, keys_expr, &conjuncts);
        if guards.is_empty() {
            return None;
        }
        let rem_body = match rebuild_and(&remaining) {
            None => cons.clone(),
            Some(rem_ant) => Expr {
                kind: ExprKind::Binary(BinOp::Implies, Box::new(rem_ant), Box::new(cons.clone())),
                ty: body.ty,
                span: body.span,
            },
        };
        Some((guards, Some(rem_body)))
    }

    fn extract_map_guards_step<'e>(
        &mut self,
        f_local: LocalId,
        keys_expr: &Expr,
        then: &'e Step,
    ) -> Option<(Vec<MapGuard<'e>>, Step)> {
        let mut conjuncts = Vec::new();
        let mut cur = then;
        while let Step::If { cond, then: next, otherwise } = cur
            && matches!(otherwise.as_ref(), Step::Stop)
        {
            flatten_and(cond, &mut conjuncts);
            cur = next;
        }
        let (guards, remaining) = self.split_map_conjuncts(f_local, keys_expr, &conjuncts);
        if guards.is_empty() {
            return None;
        }
        let rest = match rebuild_and(&remaining) {
            Some(cond) => {
                Step::If { cond, then: Box::new(cur.clone()), otherwise: Box::new(Step::Stop) }
            }
            None => cur.clone(),
        };
        Some((guards, rest))
    }

    fn emit_filter_set(
        &mut self,
        src_set: Reg,
        s_dom: SetDom,
        val_local: LocalId,
        key_bind: Option<(LocalId, Reg)>,
        pred: &Expr,
        scope: &mut Scope,
    ) -> R<Reg> {
        let b = self.builder();
        self.emit(Inst::BuildStart { b });
        let fit = self.code.iters;
        self.code.iters += 1;
        self.emit(Inst::IterStart { it: fit, src: src_set });
        self.hint_last(s_dom);
        let (ftop, fdone) = (self.label(), self.label());
        let elem = self.reg();
        self.place(ftop);
        self.emit(Inst::IterNext { it: fit, dst: elem, done: fdone });
        let mut pred_scope = scope.clone();
        if let Some((k_local, k_reg)) = key_bind {
            pred_scope.set(k_local, Bind::Reg(k_reg));
        }
        pred_scope.set(val_local, Bind::Reg(elem));
        let ok = self.expr(pred, &mut pred_scope)?;
        let fskip = self.label();
        self.emit(Inst::Test { cond: ok, when: false, to: fskip });
        self.emit(Inst::BuildPush { b, src: elem });
        self.place(fskip);
        self.emit(Inst::Jump { to: ftop });
        self.place(fdone);
        let dst = self.reg();
        self.emit(Inst::BuildFinish { b, dst, kind: Build::Set });
        Ok(dst)
    }

    fn apply_uniform_map_guard(
        &mut self,
        v_cur: Reg,
        v_dom: SetDom,
        g: &MapGuard<'_>,
        scope: &mut Scope,
    ) -> R<Reg> {
        match g {
            MapGuard::UniformEq(v_expr) => {
                let v = self.expr(v_expr, scope)?;
                let has = self.op2_hint(Op2::In, v, v_cur, v_dom);
                let dst = self.fresh(Word::EMPTY_SET);
                let no = self.label();
                self.emit(Inst::Test { cond: has, when: false, to: no });
                let single = self.op2_hint(Op2::With, dst, v, v_dom);
                self.emit(Inst::Move { dst, src: single });
                self.place(no);
                Ok(dst)
            }
            MapGuard::UniformNe(v_expr) => {
                let v = self.expr(v_expr, scope)?;
                Ok(self.op2_hint(Op2::Without, v_cur, v, v_dom))
            }
            MapGuard::UniformIn(s_expr) => {
                let s = self.expr(s_expr, scope)?;
                Ok(self.op2_hint(Op2::Intersect, v_cur, s, v_dom))
            }
            MapGuard::UniformNotIn(s_expr) => {
                let s = self.expr(s_expr, scope)?;
                Ok(self.op2_hint(Op2::Diff, v_cur, s, v_dom))
            }
            MapGuard::UniformPred(val_local, pred) => {
                self.emit_filter_set(v_cur, v_dom, *val_local, None, pred, scope)
            }
            _ => unreachable!("non-uniform map guard"),
        }
    }

    /// Narrowed streaming iteration for guarded `maps(K, V)` bindings in exact canonical map
    /// order, preserving `maps_count` bounds, `"the key isn't in the map"` error order,
    /// `StoreMapAt` deferral on uniform guards, and `Split`/`Unsplit` parity in `init`.
    #[allow(clippy::too_many_arguments)]
    fn each_bind_maps_narrowed(
        &mut self,
        keys_expr: &Expr,
        vals_expr: &Expr,
        maps_span: Span,
        guards: &[MapGuard<'_>],
        scope: &mut Scope,
        split: Option<bool>,
        defer_map: bool,
        body: impl FnOnce(&mut Self, &mut Scope, Bind, u32, Label) -> R<()>,
    ) -> R<()> {
        let it = self.code.iters;
        self.code.iters += 1;

        let const_k = self.const_set_word(keys_expr);
        let const_v = self.const_set_word(vals_expr);
        let const_ok =
            matches!((const_k, const_v), (Some(k), Some(v)) if self.heap.maps_count(k, v).is_ok());

        let keys_reg = self.expr(keys_expr, scope)?;
        let vals_reg = self.expr(vals_expr, scope)?;
        let k_dom = self.set_dom_of(keys_expr.ty);
        let v_dom = self.set_dom_of(vals_expr.ty);

        // Enforce the exact `IterMaps` count / `SMALL_MAX` limit before narrowing.
        if !const_ok {
            let outer_span = std::mem::replace(&mut self.span, maps_span);
            self.emit(Inst::IterMaps { it, keys: keys_reg, vals: vals_reg });
            self.span = outer_span;
        }

        // Path 1: Uniform-only guards (`maps(K, V')` directly via `IterMaps`, keeping `StoreMapAt`).
        if guards.iter().all(MapGuard::is_uniform) {
            let mut v_cur = vals_reg;
            let mut const_v_cur = const_v;
            for g in guards {
                if let Some(vw) = const_v_cur {
                    match g {
                        MapGuard::UniformEq(ve) if let Some(ew) = self.const_set_word(ve) => {
                            let next = if self.heap.contains(vw, ew) {
                                self.heap.set_sorted(&[ew])
                            } else {
                                Word::EMPTY_SET
                            };
                            const_v_cur = Some(next);
                            v_cur = self.konst(next);
                            continue;
                        }
                        MapGuard::UniformNe(ve) if let Some(ew) = self.const_set_word(ve) => {
                            let next = self.heap.without_element(vw, ew);
                            const_v_cur = Some(next);
                            v_cur = self.konst(next);
                            continue;
                        }
                        MapGuard::UniformIn(se) if let Some(sw) = self.const_set_word(se) => {
                            let next = self.heap.set_op(crate::rt::SetOp::Intersect, vw, sw);
                            const_v_cur = Some(next);
                            v_cur = self.konst(next);
                            continue;
                        }
                        MapGuard::UniformNotIn(se) if let Some(sw) = self.const_set_word(se) => {
                            let next = self.heap.set_op(crate::rt::SetOp::Diff, vw, sw);
                            const_v_cur = Some(next);
                            v_cur = self.konst(next);
                            continue;
                        }
                        _ => {}
                    }
                }
                const_v_cur = None;
                v_cur = self.apply_uniform_map_guard(v_cur, v_dom, g, scope)?;
            }
            let outer_span = std::mem::replace(&mut self.span, maps_span);
            self.emit(Inst::IterMaps { it, keys: keys_reg, vals: v_cur });
            self.span = outer_span;
            return self.iter_loop(it, split, scope, |c, scope, raw, done| {
                let bind = if defer_map {
                    Bind::MapAt { keys: keys_reg, vals: v_cur, idx: raw }
                } else {
                    let elem = c.reg();
                    c.emit(Inst::Op3 { op: Op3::MapAt, dst: elem, a: keys_reg, b: v_cur, c: raw });
                    Bind::Reg(elem)
                };
                body(c, scope, bind, it, done)
            });
        }

        let skip_all = self.label();
        let zero_k = self.konst(Word::int(0));
        // If `maps(K, V)` is empty (`|K| > 0 && |V| == 0`), skip all point guards so
        // `k ∉ K` never raises a spurious `"the key isn't in the map"` error.
        if guards.iter().any(MapGuard::is_point) {
            let k_len = self.op1_hint(Op1::Len, keys_reg, k_dom);
            let k_empty = self.op2(Op2::Eq, k_len, zero_k);
            let non_empty_space = self.label();
            self.emit(Inst::Test { cond: k_empty, when: true, to: non_empty_space });
            let v_len = self.op1_hint(Op1::Len, vals_reg, v_dom);
            let v_empty = self.op2(Op2::Eq, v_len, zero_k);
            self.emit(Inst::Test { cond: v_empty, when: true, to: skip_all });
            self.place(non_empty_space);
        }

        // Path 2: Uniform + Pinned-only (`f[k_i] == v_i`): stream `maps(K \ P, V')` and `Put`.
        if guards.iter().all(|g| g.is_uniform() || matches!(g, MapGuard::PointEq(..))) {
            let empty_map_w = self.heap.map_sorted(&[]);
            let v_cur = self.reg();
            self.emit(Inst::Move { dst: v_cur, src: vals_reg });
            let k_free = self.reg();
            self.emit(Inst::Move { dst: k_free, src: keys_reg });
            let pinned_map = self.fresh(empty_map_w);
            let mut pinned_pairs: Vec<(Reg, Reg)> = Vec::new();
            for g in guards {
                match g {
                    MapGuard::PointEq(k_expr, v_expr, idx_span) => {
                        let k_r = self.expr(k_expr, scope)?;
                        let v_r = self.expr(v_expr, scope)?;
                        let in_k = self.op2_hint(Op2::In, k_r, keys_reg, k_dom);
                        let ok_k = self.label();
                        self.emit(Inst::Test { cond: in_k, when: true, to: ok_k });
                        let saved = std::mem::replace(&mut self.span, *idx_span);
                        self.fail("the key isn't in the map");
                        self.span = saved;
                        self.place(ok_k);

                        let already = self.op2(Op2::HasKey, pinned_map, k_r);
                        let not_yet = self.label();
                        let done_pin = self.label();
                        self.emit(Inst::Test { cond: already, when: false, to: not_yet });
                        let prev_v = self.op2(Op2::Get, pinned_map, k_r);
                        let same = self.op2(Op2::Eq, prev_v, v_r);
                        self.emit(Inst::Test { cond: same, when: false, to: skip_all });
                        self.emit(Inst::Jump { to: done_pin });
                        self.place(not_yet);
                        let ok_v = self.op2_hint(Op2::In, v_r, v_cur, v_dom);
                        self.emit(Inst::Test { cond: ok_v, when: false, to: skip_all });
                        let next_pm = self.reg();
                        self.emit(Inst::Op3 {
                            op: Op3::Put,
                            dst: next_pm,
                            a: pinned_map,
                            b: k_r,
                            c: v_r,
                        });
                        self.emit(Inst::Move { dst: pinned_map, src: next_pm });
                        let next_kf = self.op2_hint(Op2::Without, k_free, k_r, k_dom);
                        self.emit(Inst::Move { dst: k_free, src: next_kf });
                        self.place(done_pin);
                        pinned_pairs.push((k_r, v_r));
                    }
                    _ => {
                        let next_v = self.apply_uniform_map_guard(v_cur, v_dom, g, scope)?;
                        self.emit(Inst::Move { dst: v_cur, src: next_v });
                        for &(_, pv) in &pinned_pairs {
                            let ok_pv = self.op2_hint(Op2::In, pv, v_cur, v_dom);
                            self.emit(Inst::Test { cond: ok_pv, when: false, to: skip_all });
                        }
                        let kf_len = self.op1_hint(Op1::Len, k_free, k_dom);
                        let kf_empty = self.op2(Op2::Eq, kf_len, zero_k);
                        let ok_space = self.label();
                        self.emit(Inst::Test { cond: kf_empty, when: true, to: ok_space });
                        let vc_len = self.op1_hint(Op1::Len, v_cur, v_dom);
                        let vc_empty = self.op2(Op2::Eq, vc_len, zero_k);
                        self.emit(Inst::Test { cond: vc_empty, when: true, to: skip_all });
                        self.place(ok_space);
                    }
                }
            }
            let outer_span = std::mem::replace(&mut self.span, maps_span);
            self.emit(Inst::IterMaps { it, keys: k_free, vals: v_cur });
            self.span = outer_span;
            self.iter_loop(it, split, scope, |c, scope, raw, done| {
                let mut elem = c.reg();
                c.emit(Inst::Op3 { op: Op3::MapAt, dst: elem, a: k_free, b: v_cur, c: raw });
                for (k_r, v_r) in pinned_pairs {
                    let next = c.reg();
                    c.emit(Inst::Op3 { op: Op3::Put, dst: next, a: elem, b: k_r, c: v_r });
                    elem = next;
                }
                body(c, scope, Bind::Reg(elem), it, done)
            })?;
            self.place(skip_all);
            return Ok(());
        }

        // Path 3: General per-key narrowing (`f[k] in S`, `f[k] != v`, `!(f[k] in S)`, or
        // key-dependent `all k in K { P(k, f[k]) }`): compute per-key canonical codomain
        // sequences in sorted key order and stream via mixed-radix `IterRange(0..total)` +
        // `Build::SortedMap` in exact canonical map order.
        let empty_map_w = self.heap.map_sorted(&[]);
        let v_cur = self.reg();
        self.emit(Inst::Move { dst: v_cur, src: vals_reg });
        let per_key_map = self.fresh(empty_map_w);
        let mut has_per_key = false;

        for g in guards {
            match g {
                MapGuard::UniformEq(_)
                | MapGuard::UniformNe(_)
                | MapGuard::UniformIn(_)
                | MapGuard::UniformNotIn(_)
                | MapGuard::UniformPred(..) => {
                    let next_v = self.apply_uniform_map_guard(v_cur, v_dom, g, scope)?;
                    self.emit(Inst::Move { dst: v_cur, src: next_v });
                    if has_per_key {
                        let pk_keys = self.op1(Op1::Keys, per_key_map);
                        let uit = self.code.iters;
                        self.code.iters += 1;
                        self.emit(Inst::IterStart { it: uit, src: pk_keys });
                        self.hint_last(k_dom);
                        let (utop, udone) = (self.label(), self.label());
                        let k_r = self.reg();
                        self.place(utop);
                        self.emit(Inst::IterNext { it: uit, dst: k_r, done: udone });
                        let old_vk = self.op2(Op2::Get, per_key_map, k_r);
                        let new_vk = self.op2_hint(Op2::Intersect, old_vk, v_cur, v_dom);
                        let new_len = self.op1_hint(Op1::Len, new_vk, v_dom);
                        let is_z = self.op2(Op2::Eq, new_len, zero_k);
                        self.emit(Inst::Test { cond: is_z, when: true, to: skip_all });
                        let next_pm = self.reg();
                        self.emit(Inst::Op3 {
                            op: Op3::Put,
                            dst: next_pm,
                            a: per_key_map,
                            b: k_r,
                            c: new_vk,
                        });
                        self.emit(Inst::Move { dst: per_key_map, src: next_pm });
                        self.emit(Inst::Jump { to: utop });
                        self.place(udone);
                    }
                    let pm_len = self.op1_hint(Op1::Len, per_key_map, SetDom::NeverBitset);
                    let k_len = self.op1_hint(Op1::Len, keys_reg, k_dom);
                    let some_free = self.op2(Op2::Lt, pm_len, k_len);
                    let ok_space = self.label();
                    self.emit(Inst::Test { cond: some_free, when: false, to: ok_space });
                    let vc_len = self.op1_hint(Op1::Len, v_cur, v_dom);
                    let vc_empty = self.op2(Op2::Eq, vc_len, zero_k);
                    self.emit(Inst::Test { cond: vc_empty, when: true, to: skip_all });
                    self.place(ok_space);
                }
                MapGuard::PerKeyPred(k_local, val_local, pred) => {
                    let pkit = self.code.iters;
                    self.code.iters += 1;
                    self.emit(Inst::IterStart { it: pkit, src: keys_reg });
                    self.hint_last(k_dom);
                    let (ptop, pdone) = (self.label(), self.label());
                    let k_r = self.reg();
                    self.place(ptop);
                    self.emit(Inst::IterNext { it: pkit, dst: k_r, done: pdone });
                    let cur_vk = self.reg();
                    self.emit(Inst::Move { dst: cur_vk, src: v_cur });
                    if has_per_key {
                        let has_k = self.op2(Op2::HasKey, per_key_map, k_r);
                        let use_default = self.label();
                        self.emit(Inst::Test { cond: has_k, when: false, to: use_default });
                        let got = self.op2(Op2::Get, per_key_map, k_r);
                        self.emit(Inst::Move { dst: cur_vk, src: got });
                        self.place(use_default);
                    }
                    let new_vk = self.emit_filter_set(
                        cur_vk,
                        v_dom,
                        *val_local,
                        Some((*k_local, k_r)),
                        pred,
                        scope,
                    )?;
                    let new_len = self.op1_hint(Op1::Len, new_vk, v_dom);
                    let is_z = self.op2(Op2::Eq, new_len, zero_k);
                    self.emit(Inst::Test { cond: is_z, when: true, to: skip_all });
                    let next_pm = self.reg();
                    self.emit(Inst::Op3 {
                        op: Op3::Put,
                        dst: next_pm,
                        a: per_key_map,
                        b: k_r,
                        c: new_vk,
                    });
                    self.emit(Inst::Move { dst: per_key_map, src: next_pm });
                    self.emit(Inst::Jump { to: ptop });
                    self.place(pdone);
                    has_per_key = true;
                }
                MapGuard::PointEq(k_expr, rhs, idx_span)
                | MapGuard::PointNe(k_expr, rhs, idx_span)
                | MapGuard::PointIn(k_expr, rhs, idx_span)
                | MapGuard::PointNotIn(k_expr, rhs, idx_span) => {
                    let k_r = self.expr(k_expr, scope)?;
                    let rhs_r = self.expr(rhs, scope)?;
                    let in_k = self.op2_hint(Op2::In, k_r, keys_reg, k_dom);
                    let ok_k = self.label();
                    self.emit(Inst::Test { cond: in_k, when: true, to: ok_k });
                    let saved = std::mem::replace(&mut self.span, *idx_span);
                    self.fail("the key isn't in the map");
                    self.span = saved;
                    self.place(ok_k);

                    let cur_vk = self.reg();
                    self.emit(Inst::Move { dst: cur_vk, src: v_cur });
                    if has_per_key {
                        let has_k = self.op2(Op2::HasKey, per_key_map, k_r);
                        let use_default = self.label();
                        self.emit(Inst::Test { cond: has_k, when: false, to: use_default });
                        let got = self.op2(Op2::Get, per_key_map, k_r);
                        self.emit(Inst::Move { dst: cur_vk, src: got });
                        self.place(use_default);
                    }
                    let new_vk = match g {
                        MapGuard::PointEq(..) => {
                            let has_v = self.op2_hint(Op2::In, rhs_r, cur_vk, v_dom);
                            self.emit(Inst::Test { cond: has_v, when: false, to: skip_all });
                            let empty_s = self.konst(Word::EMPTY_SET);
                            self.op2_hint(Op2::With, empty_s, rhs_r, v_dom)
                        }
                        MapGuard::PointNe(..) => self.op2_hint(Op2::Without, cur_vk, rhs_r, v_dom),
                        MapGuard::PointIn(..) => {
                            self.op2_hint(Op2::Intersect, cur_vk, rhs_r, v_dom)
                        }
                        MapGuard::PointNotIn(..) => self.op2_hint(Op2::Diff, cur_vk, rhs_r, v_dom),
                        _ => unreachable!(),
                    };
                    if !matches!(g, MapGuard::PointEq(..)) {
                        let new_len = self.op1_hint(Op1::Len, new_vk, v_dom);
                        let is_z = self.op2(Op2::Eq, new_len, zero_k);
                        self.emit(Inst::Test { cond: is_z, when: true, to: skip_all });
                    }
                    let next_pm = self.reg();
                    self.emit(Inst::Op3 {
                        op: Op3::Put,
                        dst: next_pm,
                        a: per_key_map,
                        b: k_r,
                        c: new_vk,
                    });
                    self.emit(Inst::Move { dst: per_key_map, src: next_pm });
                    has_per_key = true;
                }
            }
        }

        // Materialize sorted `ks_seq: Seq<K>` and `codoms_seq: Seq<Seq<V>>` plus `total`.
        let ks_b = self.builder();
        let codoms_b = self.builder();
        self.emit(Inst::BuildStart { b: ks_b });
        self.emit(Inst::BuildStart { b: codoms_b });
        let total = self.fresh(Word::int(1));
        let setup_it = self.code.iters;
        self.code.iters += 1;
        self.emit(Inst::IterStart { it: setup_it, src: keys_reg });
        self.hint_last(k_dom);
        let (stop, sdone) = (self.label(), self.label());
        let k_r = self.reg();
        self.place(stop);
        self.emit(Inst::IterNext { it: setup_it, dst: k_r, done: sdone });
        let vk = self.reg();
        self.emit(Inst::Move { dst: vk, src: v_cur });
        if has_per_key {
            let has_k = self.op2(Op2::HasKey, per_key_map, k_r);
            let use_default = self.label();
            self.emit(Inst::Test { cond: has_k, when: false, to: use_default });
            let got = self.op2(Op2::Get, per_key_map, k_r);
            self.emit(Inst::Move { dst: vk, src: got });
            self.place(use_default);
        }
        let seq_b = self.builder();
        self.emit(Inst::BuildStart { b: seq_b });
        let vit = self.code.iters;
        self.code.iters += 1;
        self.emit(Inst::IterStart { it: vit, src: vk });
        self.hint_last(v_dom);
        let (vtop, vdone) = (self.label(), self.label());
        let v_el = self.reg();
        self.place(vtop);
        self.emit(Inst::IterNext { it: vit, dst: v_el, done: vdone });
        self.emit(Inst::BuildPush { b: seq_b, src: v_el });
        self.emit(Inst::Jump { to: vtop });
        self.place(vdone);
        let vs_seq = self.reg();
        self.emit(Inst::BuildFinish { b: seq_b, dst: vs_seq, kind: Build::Seq });
        let l_i = self.op1_hint(Op1::Len, vs_seq, SetDom::NeverBitset);
        let is_z = self.op2(Op2::Eq, l_i, zero_k);
        self.emit(Inst::Test { cond: is_z, when: true, to: skip_all });
        let next_total = self.op2(Op2::Mul, total, l_i);
        self.emit(Inst::Move { dst: total, src: next_total });
        self.emit(Inst::BuildPush { b: ks_b, src: k_r });
        self.emit(Inst::BuildPush { b: codoms_b, src: vs_seq });
        self.emit(Inst::Jump { to: stop });
        self.place(sdone);
        let ks_seq = self.reg();
        self.emit(Inst::BuildFinish { b: ks_b, dst: ks_seq, kind: Build::Seq });
        let codoms_seq = self.reg();
        self.emit(Inst::BuildFinish { b: codoms_b, dst: codoms_seq, kind: Build::Seq });
        let num_keys = self.op1_hint(Op1::Len, ks_seq, SetDom::NeverBitset);

        // Stream ranks `0..total` and unrank into canonical `Build::SortedMap`.
        self.emit(Inst::IterRange { it, lo: zero_k, hi: total, inclusive: false });
        self.iter_loop(it, split, scope, |c, scope, raw, done| {
            let rem = c.reg();
            c.emit(Inst::Move { dst: rem, src: raw });
            let stride = c.reg();
            c.emit(Inst::Move { dst: stride, src: total });
            let map_b = c.builder();
            c.emit(Inst::BuildStart { b: map_b });
            let unrank_it = c.code.iters;
            c.code.iters += 1;
            c.emit(Inst::IterRange { it: unrank_it, lo: zero_k, hi: num_keys, inclusive: false });
            let (utop, udone) = (c.label(), c.label());
            let i_r = c.reg();
            c.place(utop);
            c.emit(Inst::IterNext { it: unrank_it, dst: i_r, done: udone });
            let k_i = c.op2(Op2::Index, ks_seq, i_r);
            let vs_i = c.op2(Op2::Index, codoms_seq, i_r);
            let len_i = c.op1_hint(Op1::Len, vs_i, SetDom::NeverBitset);
            let next_stride = c.op2(Op2::Div, stride, len_i);
            c.emit(Inst::Move { dst: stride, src: next_stride });
            let digit = c.op2(Op2::Div, rem, stride);
            let next_rem = c.op2(Op2::Rem, rem, stride);
            c.emit(Inst::Move { dst: rem, src: next_rem });
            let v_i = c.op2(Op2::Index, vs_i, digit);
            c.emit(Inst::BuildPush { b: map_b, src: k_i });
            c.emit(Inst::BuildPush { b: map_b, src: v_i });
            c.emit(Inst::Jump { to: utop });
            c.place(udone);
            let elem = c.reg();
            c.emit(Inst::BuildFinish { b: map_b, dst: elem, kind: Build::SortedMap });
            body(c, scope, Bind::Reg(elem), it, done)
        })?;
        self.place(skip_all);
        Ok(())
    }

    /// Whether a field expression in a yielded state struct cannot fail (allowing post-guards
    /// on the yielded state to move before struct construction).
    fn struct_field_is_infallible(&mut self, e: &Expr) -> bool {
        if self.expr_is_infallible(e) {
            return true;
        }
        if let ExprKind::MapOf { domain, value, .. } = &e.kind
            && let Domain::Type(ty) = domain.as_ref()
            && self.type_cardinality(*ty).is_ok()
            && self.expr_is_infallible(value)
        {
            return true;
        }
        false
    }

    /// Fuses `let s = callee(); require P_1(s.f); ...; s` directly into a single-yield
    /// `callee` returning `State { ... }` when every struct field is infallible and every
    /// field read by `P_i` is a simple local in `callee`.
    fn try_fuse_bind_post_guards(
        &mut self,
        s_local: LocalId,
        then: &Step,
        callee_body: &Step,
        callee_locals: usize,
    ) -> Option<(Step, usize)> {
        let mut post_conds = Vec::new();
        let mut cur = then;
        while let Step::If { cond, then: next, otherwise } = cur
            && matches!(otherwise.as_ref(), Step::Stop)
        {
            post_conds.push(cond);
            cur = next;
        }
        if post_conds.is_empty() {
            return None;
        }
        if !matches!(cur, Step::Yield(Expr { kind: ExprKind::Local(l), .. }) if *l == s_local) {
            return None;
        }
        // Verify callee has exactly one `Step::Yield(Struct(state, fields))`.
        let mut yield_count = 0usize;
        let mut yield_fields: Option<&[Expr]> = None;
        fn find_yield<'a>(
            s: &'a Step,
            state_ty: spock_ir::TypeId,
            count: &mut usize,
            fields_out: &mut Option<&'a [Expr]>,
        ) -> bool {
            match s {
                Step::Stop => true,
                Step::Yield(e) => {
                    *count += 1;
                    if *count > 1 {
                        return false;
                    }
                    if let ExprKind::Struct(id, fs) = &e.kind
                        && *id == state_ty
                    {
                        *fields_out = Some(fs.as_slice());
                        true
                    } else {
                        false
                    }
                }
                Step::Let { then, .. } | Step::OneOf { then, .. } => {
                    find_yield(then, state_ty, count, fields_out)
                }
                Step::If { then, otherwise, .. } => {
                    find_yield(then, state_ty, count, fields_out)
                        && find_yield(otherwise, state_ty, count, fields_out)
                }
                Step::Any(bs) => bs.iter().all(|b| find_yield(b, state_ty, count, fields_out)),
                Step::Match { arms, .. } => {
                    arms.iter().all(|(_, arm)| find_yield(arm, state_ty, count, fields_out))
                }
                Step::Random { .. } | Step::Bind { .. } => false,
            }
        }
        if !find_yield(callee_body, self.p.state, &mut yield_count, &mut yield_fields)
            || yield_count != 1
        {
            return None;
        }
        let fields = yield_fields?;
        if !fields.iter().all(|f| self.struct_field_is_infallible(f)) {
            return None;
        }
        let offset = callee_locals as u32;
        let mut max_remapped = 0u32;
        let mut rewritten_conds = Vec::with_capacity(post_conds.len());
        for cond in post_conds {
            let mut bound = std::collections::HashSet::new();
            let rw =
                remap_post_guard(cond, s_local, fields, offset, &mut bound, &mut max_remapped)?;
            rewritten_conds.push(rw);
        }
        fn insert_guards_before_yield(s: &Step, guards: &[Expr]) -> Step {
            match s {
                Step::Yield(e) => {
                    let mut out = Step::Yield(e.clone());
                    for g in guards.iter().rev() {
                        out = Step::If {
                            cond: g.clone(),
                            then: Box::new(out),
                            otherwise: Box::new(Step::Stop),
                        };
                    }
                    out
                }
                Step::Stop => Step::Stop,
                Step::Let { local, value, then } => Step::Let {
                    local: *local,
                    value: value.clone(),
                    then: Box::new(insert_guards_before_yield(then, guards)),
                },
                Step::OneOf { local, domain, then } => Step::OneOf {
                    local: *local,
                    domain: domain.clone(),
                    then: Box::new(insert_guards_before_yield(then, guards)),
                },
                Step::If { cond, then, otherwise } => Step::If {
                    cond: cond.clone(),
                    then: Box::new(insert_guards_before_yield(then, guards)),
                    otherwise: Box::new(insert_guards_before_yield(otherwise, guards)),
                },
                Step::Any(bs) => {
                    Step::Any(bs.iter().map(|b| insert_guards_before_yield(b, guards)).collect())
                }
                Step::Match { scrutinee, arms } => Step::Match {
                    scrutinee: scrutinee.clone(),
                    arms: arms
                        .iter()
                        .map(|(p, arm)| (p.clone(), insert_guards_before_yield(arm, guards)))
                        .collect(),
                },
                Step::Random { .. } | Step::Bind { .. } => s.clone(),
            }
        }
        let fused = insert_guards_before_yield(callee_body, &rewritten_conds);
        let extra_locals = (max_remapped as usize).saturating_sub(callee_locals) + 1;
        Some((fused, extra_locals))
    }

    /// Like [`Compiler::nest`], but for order- and duplicate-invariant consumers (`all`/`exists`
    /// and `x in { ... }`): fuses single-binder non-constant `SetOf` domains (and 1-hop
    /// non-memoized helpers returning a `SetOf` that depend on an enclosing binder, like
    /// `children(dag, v)`) directly into the loop without defeating loop-invariant hoisting or
    /// `cur_memo`.
    fn nest_unordered(
        &mut self,
        binders: &[(LocalId, Domain)],
        outer_locals: &[LocalId],
        scope: &mut Scope,
        inner: &mut dyn FnMut(&mut Self, &mut Scope) -> R<()>,
    ) -> R<()> {
        let Some(((local, domain), rest)) = binders.split_first() else {
            return inner(self, scope);
        };
        let mentions_active = |e: &Expr, active: &[LocalId]| -> bool {
            if active.is_empty() {
                return true;
            }
            let mut hit = false;
            e.visit(&mut |n| {
                if let ExprKind::Local(l) = n.kind
                    && active.contains(&l)
                {
                    hit = true;
                }
            });
            hit
        };
        let _ = outer_locals;
        // Only stream non-final binders out of canonical order when every remaining domain
        // in `rest` is infallible; otherwise canonical order observes the first failing domain.
        let rest_infallible =
            rest.iter().all(|(_, d)| !matches!(d, Domain::Set(s) if self.hoist.can_fail(s)));
        // Stream `seq.elements()` and `S.union_all()` directly in unordered, duplicate-invariant
        // consumers (`all`/`exists`, pure `SetOf`, `x in { ... }`), eliminating set materialization.
        if rest_infallible && let Domain::Set(set) = domain {
            if let ExprKind::Builtin(Builtin::Elements, args) = &set.kind {
                let seq_reg = self.expr(&args[0], scope)?;
                let it = self.code.iters;
                self.code.iters += 1;
                self.emit(Inst::IterStart { it, src: seq_reg });
                self.hint_last(SetDom::NeverBitset);
                let (top, done) = (self.label(), self.label());
                let elem = self.reg();
                self.place(top);
                self.emit(Inst::IterNext { it, dst: elem, done });
                scope.set(*local, Bind::Reg(elem));
                self.active_quant_locals.push(*local);
                let r = self.nest_unordered(rest, &[], scope, inner);
                self.active_quant_locals.pop();
                r?;
                self.emit(Inst::Jump { to: top });
                self.place(done);
                return Ok(());
            }
            if let ExprKind::Builtin(Builtin::UnionAll, args) = &set.kind {
                let outer_expr = &args[0];
                let inner_dom = self.set_dom_of(set.ty);
                let mut stream_inner =
                    |c: &mut Self, outer_scope: &mut Scope, inner_set: Reg| -> R<()> {
                        let it = c.code.iters;
                        c.code.iters += 1;
                        c.emit(Inst::IterStart { it, src: inner_set });
                        c.hint_last(inner_dom);
                        let (top, done) = (c.label(), c.label());
                        let elem = c.reg();
                        c.place(top);
                        c.emit(Inst::IterNext { it, dst: elem, done });
                        outer_scope.set(*local, Bind::Reg(elem));
                        c.active_quant_locals.push(*local);
                        let r = c.nest_unordered(rest, &[], outer_scope, inner);
                        c.active_quant_locals.pop();
                        r?;
                        c.emit(Inst::Jump { to: top });
                        c.place(done);
                        Ok(())
                    };
                if !self.is_closed_const_root(outer_expr)
                    && let ExprKind::SetOf { binders: ob, filter: of, value: ov } = &outer_expr.kind
                    && self.setof_infallible(ob, of.as_deref(), ov)
                    && mentions_active(outer_expr, &self.active_quant_locals)
                {
                    let mut inner_scope = scope.clone();
                    return self.nest_unordered(ob, &[], &mut inner_scope, &mut |c, s| {
                        let skip = c.label();
                        if let Some(f) = of {
                            let t = c.expr(f, s)?;
                            c.emit(Inst::Test { cond: t, when: false, to: skip });
                        }
                        let inner_set = c.expr(ov, s)?;
                        let mut outer_scope = scope.clone();
                        stream_inner(c, &mut outer_scope, inner_set)?;
                        c.place(skip);
                        Ok(())
                    });
                }
                if let ExprKind::Builtin(Builtin::Elements, seq_args) = &outer_expr.kind {
                    let seq_reg = self.expr(&seq_args[0], scope)?;
                    let it = self.code.iters;
                    self.code.iters += 1;
                    self.emit(Inst::IterStart { it, src: seq_reg });
                    self.hint_last(SetDom::NeverBitset);
                    let (top, done) = (self.label(), self.label());
                    let inner_set = self.reg();
                    self.place(top);
                    self.emit(Inst::IterNext { it, dst: inner_set, done });
                    stream_inner(self, scope, inner_set)?;
                    self.emit(Inst::Jump { to: top });
                    self.place(done);
                    return Ok(());
                }
                let outer_reg = self.expr(outer_expr, scope)?;
                let outer_dom = self.set_dom_of(outer_expr.ty);
                let it = self.code.iters;
                self.code.iters += 1;
                self.emit(Inst::IterStart { it, src: outer_reg });
                self.hint_last(outer_dom);
                let (top, done) = (self.label(), self.label());
                let inner_set = self.reg();
                self.place(top);
                self.emit(Inst::IterNext { it, dst: inner_set, done });
                stream_inner(self, scope, inner_set)?;
                self.emit(Inst::Jump { to: top });
                self.place(done);
                return Ok(());
            }
        }
        if rest_infallible
            && let Domain::Set(set) = domain
            && !self.is_closed_const_root(set)
        {
            if let ExprKind::SetOf { binders: inner_binders, filter, value } = &set.kind
                && mentions_active(set, &self.active_quant_locals)
                && self.setof_infallible(inner_binders, filter.as_deref(), value)
            {
                let mut inner_scope = scope.clone();
                return self.nest_unordered(inner_binders, &[], &mut inner_scope, &mut |c, s| {
                    let skip = c.label();
                    if let Some(f) = filter {
                        let t = c.expr(f, s)?;
                        c.emit(Inst::Test { cond: t, when: false, to: skip });
                    }
                    let elem = c.expr(value, s)?;
                    let mut outer_scope = scope.clone();
                    outer_scope.set(*local, Bind::Reg(elem));
                    c.active_quant_locals.push(*local);
                    let r = c.nest_unordered(rest, &[], &mut outer_scope, inner);
                    c.active_quant_locals.pop();
                    r?;
                    c.place(skip);
                    Ok(())
                });
            }
            if let ExprKind::Call(f, args) = &set.kind
                && !self.in_const
                && self.arms.is_none()
                && self.inlined < MAX_INLINED
                && !self.p.fns[f.index()].recursive
                && !self.p.fns[f.index()].name.starts_with("$rel_")
                && !(self.cur_memo.is_some()
                    && self.costly(&self.p.fns[f.index()].body)
                    && (args.is_empty()
                        || (args.len() == 1 && self.state_of(&args[0], scope) == Some(Src::Cur))))
            {
                let func = &self.p.fns[f.index()];
                if let ExprKind::SetOf { binders: inner_binders, filter, value } = &func.body.kind
                    && args.iter().any(|a| mentions_active(a, &self.active_quant_locals))
                    && self.setof_infallible(inner_binders, filter.as_deref(), value)
                {
                    let mut fn_scope = Scope::new(func.locals.len());
                    for (i, arg) in args.iter().enumerate() {
                        let bind = self.bind_value(arg, scope)?;
                        fn_scope.set(LocalId(i as u32), bind);
                    }
                    self.inlined += 1;
                    let saved_active = std::mem::take(&mut self.active_quant_locals);
                    let res =
                        self.nest_unordered(inner_binders, &[], &mut fn_scope, &mut |c, s| {
                            let skip = c.label();
                            if let Some(fl) = filter {
                                let t = c.expr(fl, s)?;
                                c.emit(Inst::Test { cond: t, when: false, to: skip });
                            }
                            let elem = c.expr(value, s)?;
                            let mut outer_scope = scope.clone();
                            outer_scope.set(*local, Bind::Reg(elem));
                            c.active_quant_locals = saved_active.clone();
                            c.active_quant_locals.push(*local);
                            let r = c.nest_unordered(rest, &[], &mut outer_scope, inner);
                            c.active_quant_locals.clear();
                            r?;
                            c.place(skip);
                            Ok(())
                        });
                    self.active_quant_locals = saved_active;
                    self.inlined -= 1;
                    return res;
                }
                if matches!(
                    func.body.kind,
                    ExprKind::Builtin(Builtin::Elements | Builtin::UnionAll, _)
                ) {
                    let mut fn_scope = Scope::new(func.locals.len());
                    for (i, arg) in args.iter().enumerate() {
                        let bind = self.bind_value(arg, scope)?;
                        fn_scope.set(LocalId(i as u32), bind);
                    }
                    self.inlined += 1;
                    let saved_active = std::mem::take(&mut self.active_quant_locals);
                    let body_dom =
                        [(LocalId(func.locals.len() as u32), Domain::Set(func.body.clone()))];
                    fn_scope.locals.push(None);
                    fn_scope.depths.push(UNKNOWN);
                    let res = self.nest_unordered(&body_dom, &[], &mut fn_scope, &mut |c, s| {
                        let elem = match s.locals[func.locals.len()] {
                            Some(Bind::Reg(r)) => r,
                            _ => unreachable!("bound by nest_unordered"),
                        };
                        let mut outer_scope = scope.clone();
                        outer_scope.set(*local, Bind::Reg(elem));
                        c.active_quant_locals = saved_active.clone();
                        c.active_quant_locals.push(*local);
                        let r = c.nest_unordered(rest, &[], &mut outer_scope, inner);
                        c.active_quant_locals.clear();
                        r
                    });
                    self.active_quant_locals = saved_active;
                    self.inlined -= 1;
                    return res;
                }
            }
        }
        self.each(domain, scope, |c, scope, elem| {
            scope.set(*local, Bind::Reg(elem));
            c.active_quant_locals.push(*local);
            let r = c.nest_unordered(rest, &[], scope, inner);
            c.active_quant_locals.pop();
            r
        })
    }

    /// Loops over every combination of the binders' domains, a later domain seeing the
    /// earlier binders, with `inner` compiled once inside them.
    fn nest(
        &mut self,
        binders: &[(LocalId, Domain)],
        scope: &mut Scope,
        inner: &mut dyn FnMut(&mut Self, &mut Scope) -> R<()>,
    ) -> R<()> {
        match binders.split_first() {
            None => inner(self, scope),
            Some(((local, domain), rest)) => self.each(domain, scope, |c, scope, elem| {
                scope.set(*local, Bind::Reg(elem));
                c.nest(rest, scope, inner)
            }),
        }
    }

    /// Code that jumps to `fail` unless `v`, of type `ty`, matches `pattern`, and binds the
    /// pattern's locals if it does.
    fn pattern(
        &mut self,
        pattern: &Pattern,
        v: Reg,
        ty: Ty,
        scope: &mut Scope,
        fail: Label,
    ) -> R<()> {
        let p = self.p;
        match pattern {
            Pattern::Wild => {}
            Pattern::Bind(local) => {
                // Alternatives of an `or` bind a local in the same register.
                let r = match scope.locals[local.index()] {
                    Some(Bind::Reg(r)) => r,
                    _ => {
                        let r = self.reg();
                        scope.set(*local, Bind::Reg(r));
                        r
                    }
                };
                self.emit(Inst::Move { dst: r, src: v });
            }
            Pattern::Bool(b) => self.test_eq(v, Word::bool(*b), fail),
            Pattern::Int(n) => {
                let w = self.heap.int(*n);
                self.test_eq(v, w, fail);
            }
            Pattern::BitVec(n) => {
                let w = self.heap.bitvec(*n);
                self.test_eq(v, w, fail);
            }
            Pattern::Float(f) => {
                let w = self.heap.float(*f);
                self.test_eq(v, w, fail);
            }
            Pattern::Rational(r) => {
                let w = self.heap.rational(*r);
                self.test_eq(v, w, fail);
            }
            Pattern::Char(c) => {
                self.test_eq(v, Word::char(*c), fail);
            }
            Pattern::Str(s) => {
                let w = self.heap.string(s);
                self.test_eq(v, w, fail);
            }
            Pattern::Atom(t, i) => self.test_eq(v, Word::atom(t.0, *i), fail),
            Pattern::Ctor(t, i, fields) => {
                let ctor = self.op1(Op1::CtorOf, v);
                self.test_eq(ctor, Word::ctor(t.0, *i), fail);
                let TypeDefKind::Variant(ctors) = &p.def(*t).kind else {
                    return Err(self.error("a constructor pattern on a type that isn't a variant"));
                };
                let decl = &ctors[*i as usize];
                for (j, sub) in fields.iter().enumerate() {
                    if matches!(sub, Pattern::Wild) {
                        continue;
                    }
                    let r = self.reg();
                    self.emit(Inst::Payload { dst: r, src: v, index: j as u32 });
                    self.pattern(sub, r, decl.fields[j].ty, scope, fail)?;
                }
            }
            Pattern::Struct(id, items) => {
                let TypeDefKind::Struct(fields) = &p.def(*id).kind else {
                    return Err(self.error("a struct pattern on a non-struct type"));
                };
                for (j, sub) in items.iter().enumerate() {
                    if matches!(sub, Pattern::Wild) {
                        continue;
                    }
                    let r = self.reg();
                    self.emit(Inst::Field { dst: r, src: v, index: j as u32 });
                    self.pattern(sub, r, fields[j].ty, scope, fail)?;
                }
            }
            Pattern::Tuple(items) => {
                let Type::Tuple(tys) = p.ty(ty) else {
                    return Err(self.error("a tuple pattern on a value that isn't a tuple"));
                };
                for (j, sub) in items.iter().enumerate() {
                    if matches!(sub, Pattern::Wild) {
                        continue;
                    }
                    let r = self.reg();
                    self.emit(Inst::Field { dst: r, src: v, index: j as u32 });
                    self.pattern(sub, r, tys[j], scope, fail)?;
                }
            }
            Pattern::Or(alternatives) => {
                let matched = self.label();
                for (k, alt) in alternatives.iter().enumerate() {
                    if k + 1 == alternatives.len() {
                        self.pattern(alt, v, ty, scope, fail)?;
                    } else {
                        let next = self.label();
                        self.pattern(alt, v, ty, scope, next)?;
                        self.emit(Inst::Jump { to: matched });
                        self.place(next);
                    }
                }
                self.place(matched);
            }
        }
        Ok(())
    }

    fn test_eq(&mut self, v: Reg, w: Word, fail: Label) {
        let k = self.konst(w);
        let t = self.op2(Op2::Eq, v, k);
        self.emit(Inst::Test { cond: t, when: false, to: fail });
    }

    // Finite types.

    /// Exact number of values of a finite type, enforcing the same enumerability and size
    /// limits as [`Compiler::values_of`] without materializing ranges or powersets.
    fn type_cardinality(&self, ty: Ty) -> R<u64> {
        let p = self.p;
        match p.ty(ty) {
            Type::Bool => Ok(2),
            Type::BitVec(_) | Type::Float(_) | Type::Rational | Type::Char | Type::String => {
                Err(self.error(format!("{} can't be enumerated; use an explicit set", p.show(ty))))
            }
            Type::Int | Type::Nat | Type::Seq(_) => Err(self.error(format!(
                "{} has infinitely many values, so it can't be enumerated",
                p.show(ty)
            ))),
            Type::Range { lo, hi } => {
                let (lo_i, hi_i) = (
                    int_of(self.heap.store, self.consts[lo.index()]),
                    int_of(self.heap.store, self.consts[hi.index()]),
                );
                let count = i128::from(hi_i) - i128::from(lo_i) + 1;
                if count > MAX_ELEMENTS as i128 {
                    return Err(self.error(format!(
                        "the set {lo_i}..={hi_i} has more elements than spock builds"
                    )));
                }
                Ok(count.max(0) as u64)
            }
            Type::Def(id) => match &p.def(*id).kind {
                TypeDefKind::Atoms(atoms) => Ok(atoms.len() as u64),
                TypeDefKind::Abstract => Err(Error::new(format!(
                    "abstract type {} can't be enumerated",
                    p.def(*id).name
                ))
                .at(self.span)),
                TypeDefKind::Variant(ctors) => {
                    let mut total = 0u64;
                    for ctor in ctors {
                        if ctor.fields.is_empty() {
                            total = total.saturating_add(1);
                            continue;
                        }
                        let mut prod = 1.0f64;
                        for f in &ctor.fields {
                            prod *= self.type_cardinality(f.ty)? as f64;
                        }
                        if prod > MAX_ELEMENTS as f64 {
                            return Err(self.error(format!(
                                "{} has more values than spock enumerates",
                                p.show(ty)
                            )));
                        }
                        total = total.saturating_add(prod as u64);
                    }
                    Ok(total)
                }
                TypeDefKind::Struct(fields) => {
                    let mut prod = 1.0f64;
                    for f in fields {
                        prod *= self.type_cardinality(f.ty)? as f64;
                    }
                    if prod > MAX_ELEMENTS as f64 {
                        return Err(self.error(format!(
                            "{} has more values than spock enumerates",
                            p.show(ty)
                        )));
                    }
                    Ok(prod as u64)
                }
            },
            Type::Tuple(tys) => {
                let mut prod = 1.0f64;
                for t in tys {
                    prod *= self.type_cardinality(*t)? as f64;
                }
                if prod > MAX_ELEMENTS as f64 {
                    return Err(
                        self.error(format!("{} has more values than spock enumerates", p.show(ty)))
                    );
                }
                Ok(prod as u64)
            }
            Type::Set(t) => {
                let n = self.type_cardinality(*t)?;
                if n > MAX_SET_ELEMENTS as u64 {
                    return Err(self.error(format!(
                        "{} has 2^{} values, more than spock enumerates",
                        p.show(ty),
                        n
                    )));
                }
                Ok(1u64 << n)
            }
            Type::Map(k, v) => {
                let (kn, vn) = (self.type_cardinality(*k)?, self.type_cardinality(*v)?);
                let count = ((vn as f64) + 1.0).powi(kn as i32);
                if count > MAX_ELEMENTS as f64 {
                    return Err(
                        self.error(format!("{} has more values than spock enumerates", p.show(ty)))
                    );
                }
                Ok(count as u64)
            }
        }
    }

    /// Whether `ty` is a non-empty `Tuple` or `Struct` whose canonical product should be
    /// streamed via nested loops rather than materialized eagerly in `type_values`.
    fn streamable_product_fields(&self, ty: Ty) -> R<Option<Vec<Ty>>> {
        let fields: Vec<Ty> = match self.p.ty(ty) {
            Type::Tuple(tys) if !tys.is_empty() => tys.clone(),
            Type::Def(id) => match &self.p.def(*id).kind {
                TypeDefKind::Struct(fs) if !fs.is_empty() => fs.iter().map(|f| f.ty).collect(),
                _ => return Ok(None),
            },
            _ => return Ok(None),
        };
        let contains_streamable = fields.iter().any(|&t| self.type_contains_streamable(t));
        if !contains_streamable {
            return Ok(None);
        }
        let total = self.type_cardinality(ty)?;
        if total == 0 {
            return Ok(Some(Vec::new()));
        }
        // Small products stay pre-interned in `type_values` so hot loops avoid per-iteration
        // tuple interning; large products (or ones containing `Set<T>` / large ranges) stream.
        if total <= 64 {
            return Ok(None);
        }
        Ok(Some(fields))
    }

    fn type_contains_streamable(&self, ty: Ty) -> bool {
        match self.p.ty(ty) {
            Type::Range { .. } | Type::Set(_) => true,
            Type::Tuple(tys) => tys.iter().any(|&t| self.type_contains_streamable(t)),
            Type::Def(id) => match &self.p.def(*id).kind {
                TypeDefKind::Struct(fs) => fs.iter().any(|f| self.type_contains_streamable(f.ty)),
                _ => false,
            },
            _ => false,
        }
    }

    /// Streams a `Tuple` or `Struct` `Domain::Type` in canonical lexicographic field order
    /// (field 0 outermost, last field innermost), preserving `Split`/`Unsplit` balance.
    fn each_product_type(
        &mut self,
        field_tys: &[Ty],
        scope: &mut Scope,
        split: Option<bool>,
        body: impl FnOnce(&mut Self, &mut Scope, Bind, u32, Label) -> R<()>,
    ) -> R<()> {
        let mut body = Some(body);
        let mut acc = Vec::with_capacity(field_tys.len());
        self.each_product_fields(
            field_tys,
            0,
            None,
            &mut acc,
            scope,
            split,
            &mut |c, scope, bind, outer_it, outer_done| {
                if let Some(f) = body.take() {
                    f(c, scope, bind, outer_it, outer_done)
                } else {
                    Ok(())
                }
            },
        )
    }

    #[allow(clippy::too_many_arguments, clippy::type_complexity)]
    fn each_product_fields(
        &mut self,
        field_tys: &[Ty],
        idx: usize,
        outer: Option<(u32, Label)>,
        acc: &mut Vec<Reg>,
        scope: &mut Scope,
        split_nested: Option<bool>,
        body: &mut dyn FnMut(&mut Self, &mut Scope, Bind, u32, Label) -> R<()>,
    ) -> R<()> {
        if idx == field_tys.len() {
            let Some((outer_it, outer_done)) = outer else {
                unreachable!("each_product_type requires at least one field");
            };
            let b = self.builder();
            self.emit(Inst::BuildStart { b });
            for &r in acc.iter() {
                self.emit(Inst::BuildPush { b, src: r });
            }
            let dst = self.reg();
            self.emit(Inst::BuildFinish { b, dst, kind: Build::Tuple });
            return body(self, scope, Bind::Reg(dst), outer_it, outer_done);
        }
        let is_last = idx + 1 == field_tys.len();
        let step_split = split_nested.map(|outer_nested| if is_last { outer_nested } else { true });
        let dom = Domain::Type(field_tys[idx]);
        self.each_bind(&dom, scope, step_split, false, |c, scope, bind, it, done| {
            let Bind::Reg(r) = bind else {
                unreachable!("product type field binds a register");
            };
            acc.push(r);
            let res = c.each_product_fields(
                field_tys,
                idx + 1,
                Some(outer.unwrap_or((it, done))),
                acc,
                scope,
                split_nested,
                body,
            );
            acc.pop();
            res
        })
    }

    /// The set of every value of a finite type, built once.
    fn type_values(&mut self, ty: Ty) -> R<Word> {
        if let Some(w) = self.type_values.get(&ty) {
            return Ok(*w);
        }
        let mut values = self.values_of(ty)?;
        let w = self.heap.set(&mut values);
        self.type_values.insert(ty, w);
        Ok(w)
    }

    /// Every value of a finite type, sorted.
    fn values_of(&mut self, ty: Ty) -> R<Vec<Word>> {
        let p = self.p;
        let mut values = match p.ty(ty) {
            Type::Bool => vec![Word::FALSE, Word::TRUE],
            Type::BitVec(_) | Type::Float(_) | Type::Rational | Type::Char | Type::String => {
                return Err(
                    self.error(format!("{} can't be enumerated; use an explicit set", p.show(ty)))
                );
            }
            Type::Int | Type::Nat | Type::Seq(_) => {
                return Err(self.error(format!(
                    "{} has infinitely many values, so it can't be enumerated",
                    p.show(ty)
                )));
            }
            Type::Range { lo, hi } => {
                let (lo, hi) = (self.consts[lo.index()], self.consts[hi.index()]);
                let set = self.heap.range(lo, hi).map_err(|e| e.at(self.span))?;
                let mut buf = [Word::FALSE; 56];
                crate::rt::set_words(self.heap.store, set, &mut buf).to_vec()
            }
            Type::Def(id) => match &p.def(*id).kind {
                TypeDefKind::Atoms(atoms) => {
                    (0..atoms.len()).map(|i| Word::atom(id.0, i as u32)).collect()
                }
                TypeDefKind::Abstract => {
                    return Err(Error::new(format!(
                        "abstract type {} can't be enumerated",
                        p.def(*id).name
                    ))
                    .at(self.span));
                }
                TypeDefKind::Variant(ctors) => {
                    let mut out = Vec::new();
                    for (i, ctor) in ctors.iter().enumerate() {
                        let c = Word::ctor(id.0, i as u32);
                        if ctor.fields.is_empty() {
                            out.push(c);
                            continue;
                        }
                        let lists: Vec<Vec<Word>> =
                            ctor.fields.iter().map(|f| self.values_of(f.ty)).collect::<R<_>>()?;
                        for combination in self.product(&lists, ty)? {
                            out.push(self.heap.data(c, &combination));
                        }
                    }
                    out
                }
                TypeDefKind::Struct(fields) => {
                    let lists: Vec<Vec<Word>> =
                        fields.iter().map(|f| self.values_of(f.ty)).collect::<R<_>>()?;
                    let combinations = self.product(&lists, ty)?;
                    combinations.iter().map(|c| self.heap.tuple(c)).collect()
                }
            },
            Type::Tuple(tys) => {
                let lists: Vec<Vec<Word>> =
                    tys.iter().map(|t| self.values_of(*t)).collect::<R<_>>()?;
                let combinations = self.product(&lists, ty)?;
                combinations.iter().map(|c| self.heap.tuple(c)).collect()
            }
            Type::Set(t) => {
                let elements = self.values_of(*t)?;
                if elements.len() > MAX_SET_ELEMENTS {
                    return Err(self.error(format!(
                        "{} has 2^{} values, more than spock enumerates",
                        p.show(ty),
                        elements.len()
                    )));
                }
                let set = self.heap.set_sorted(&elements);
                let subsets = self.heap.subsets(set).map_err(|e| e.at(self.span))?;
                let mut buf = [Word::FALSE; 56];
                crate::rt::set_words(self.heap.store, subsets, &mut buf).to_vec()
            }
            Type::Map(k, v) => {
                let (keys, values) = (self.values_of(*k)?, self.values_of(*v)?);
                let count = ((values.len() + 1) as f64).powi(keys.len() as i32);
                if count > MAX_ELEMENTS as f64 {
                    return Err(
                        self.error(format!("{} has more values than spock enumerates", p.show(ty)))
                    );
                }
                // Each key is absent, or mapped to one of the values.
                let choices: Vec<Vec<Option<Word>>> = keys
                    .iter()
                    .map(|_| {
                        std::iter::once(None).chain(values.iter().copied().map(Some)).collect()
                    })
                    .collect();
                let mut out = Vec::new();
                let mut digits = vec![0usize; keys.len()];
                let mut words = Vec::new();
                loop {
                    words.clear();
                    for ((key, choice), d) in keys.iter().zip(&choices).zip(&digits) {
                        if let Some(v) = choice[*d] {
                            words.extend([*key, v]);
                        }
                    }
                    out.push(self.heap.map_sorted(&words));
                    let mut i = keys.len();
                    loop {
                        if i == 0 {
                            break;
                        }
                        i -= 1;
                        digits[i] += 1;
                        if digits[i] < choices[i].len() {
                            break;
                        }
                        digits[i] = 0;
                    }
                    if digits.iter().all(|d| *d == 0) {
                        break;
                    }
                }
                out
            }
        };
        let heap = &*self.heap;
        values.sort_unstable_by(|a, b| heap.cmp(*a, *b));
        Ok(values)
    }

    /// Every combination of one element from each list, in lexicographic order.
    fn product(&self, lists: &[Vec<Word>], ty: Ty) -> R<Vec<Vec<Word>>> {
        let count = lists.iter().map(|l| l.len() as f64).product::<f64>();
        if count > MAX_ELEMENTS as f64 {
            return Err(
                self.error(format!("{} has more values than spock enumerates", self.p.show(ty)))
            );
        }
        let mut out = vec![Vec::new()];
        for list in lists {
            out = out
                .into_iter()
                .flat_map(|prefix| {
                    list.iter().map(move |w| {
                        let mut c = prefix.clone();
                        c.push(*w);
                        c
                    })
                })
                .collect();
        }
        Ok(out)
    }
}

fn maps_domain_args(domain: &Domain) -> Option<(&Expr, &Expr, Span)> {
    let Domain::Set(set) = domain else { return None };
    let ExprKind::Builtin(Builtin::Maps, args) = &set.kind else { return None };
    (args.len() == 2).then(|| (&args[0], &args[1], set.span))
}

/// Replaces every `f_local[k_local]` in `e` with `Local(f_local)`. Returns `None` if `f_local`
/// appears in any other position or is shadowed; otherwise returns `(rewritten, mentions_k)`.
fn subst_map_lookup(e: &Expr, f_local: LocalId, k_local: LocalId) -> Option<(Expr, bool)> {
    let mut mentions_k = false;
    fn go(e: &Expr, f_local: LocalId, k_local: LocalId, mentions_k: &mut bool) -> Option<Expr> {
        let mk = |kind: ExprKind| Expr { kind, ty: e.ty, span: e.span };
        match &e.kind {
            ExprKind::Index(base, key)
                if matches!(base.kind, ExprKind::Local(fl) if fl == f_local)
                    && matches!(key.kind, ExprKind::Local(kl) if kl == k_local) =>
            {
                Some(mk(ExprKind::Local(f_local)))
            }
            ExprKind::Local(l) => {
                if *l == f_local {
                    return None;
                }
                if *l == k_local {
                    *mentions_k = true;
                }
                Some(e.clone())
            }
            ExprKind::Bool(_)
            | ExprKind::Int(_)
            | ExprKind::BitVec(_)
            | ExprKind::Float(_)
            | ExprKind::Rational(_)
            | ExprKind::Char(_)
            | ExprKind::Str(_)
            | ExprKind::Atom(..)
            | ExprKind::Const(_) => Some(e.clone()),
            ExprKind::Field(a, i) => {
                Some(mk(ExprKind::Field(Box::new(go(a, f_local, k_local, mentions_k)?), *i)))
            }
            ExprKind::Component(a, i) => {
                Some(mk(ExprKind::Component(Box::new(go(a, f_local, k_local, mentions_k)?), *i)))
            }
            ExprKind::Unary(op, a) => {
                Some(mk(ExprKind::Unary(*op, Box::new(go(a, f_local, k_local, mentions_k)?))))
            }
            ExprKind::Binary(op, a, b) => Some(mk(ExprKind::Binary(
                *op,
                Box::new(go(a, f_local, k_local, mentions_k)?),
                Box::new(go(b, f_local, k_local, mentions_k)?),
            ))),
            ExprKind::Index(a, b) => Some(mk(ExprKind::Index(
                Box::new(go(a, f_local, k_local, mentions_k)?),
                Box::new(go(b, f_local, k_local, mentions_k)?),
            ))),
            ExprKind::Builtin(b, args) => {
                let mut out = Vec::with_capacity(args.len());
                for a in args {
                    out.push(go(a, f_local, k_local, mentions_k)?);
                }
                Some(mk(ExprKind::Builtin(*b, out)))
            }
            ExprKind::Call(f, args) => {
                let mut out = Vec::with_capacity(args.len());
                for a in args {
                    out.push(go(a, f_local, k_local, mentions_k)?);
                }
                Some(mk(ExprKind::Call(*f, out)))
            }
            ExprKind::If { cond, then, otherwise } => Some(mk(ExprKind::If {
                cond: Box::new(go(cond, f_local, k_local, mentions_k)?),
                then: Box::new(go(then, f_local, k_local, mentions_k)?),
                otherwise: Box::new(go(otherwise, f_local, k_local, mentions_k)?),
            })),
            ExprKind::Struct(id, items) => {
                let mut out = Vec::with_capacity(items.len());
                for a in items {
                    out.push(go(a, f_local, k_local, mentions_k)?);
                }
                Some(mk(ExprKind::Struct(*id, out)))
            }
            ExprKind::Tuple(items) => {
                let mut out = Vec::with_capacity(items.len());
                for a in items {
                    out.push(go(a, f_local, k_local, mentions_k)?);
                }
                Some(mk(ExprKind::Tuple(out)))
            }
            ExprKind::Ctor(id, i, items) => {
                let mut out = Vec::with_capacity(items.len());
                for a in items {
                    out.push(go(a, f_local, k_local, mentions_k)?);
                }
                Some(mk(ExprKind::Ctor(*id, *i, out)))
            }
            ExprKind::Set(items) => {
                let mut out = Vec::with_capacity(items.len());
                for a in items {
                    out.push(go(a, f_local, k_local, mentions_k)?);
                }
                Some(mk(ExprKind::Set(out)))
            }
            ExprKind::Seq(items) => {
                let mut out = Vec::with_capacity(items.len());
                for a in items {
                    out.push(go(a, f_local, k_local, mentions_k)?);
                }
                Some(mk(ExprKind::Seq(out)))
            }
            _ => None,
        }
    }
    let rw = go(e, f_local, k_local, &mut mentions_k)?;
    Some((rw, mentions_k))
}

/// Rewrites a post-guard expression on `s_local` by replacing `s_local.field_i` with
/// `fields[i]` (which must be a simple `Local`) and shifting every binder local inside the
/// guard by `offset` so it cannot collide with callee locals.
fn remap_post_guard(
    e: &Expr,
    s_local: LocalId,
    fields: &[Expr],
    offset: u32,
    bound: &mut std::collections::HashSet<LocalId>,
    max_id: &mut u32,
) -> Option<Expr> {
    let mk = |kind: ExprKind| Expr { kind, ty: e.ty, span: e.span };
    let map_dom = |d: &Domain,
                   bound: &mut std::collections::HashSet<LocalId>,
                   max_id: &mut u32|
     -> Option<Domain> {
        match d {
            Domain::Type(ty) => Some(Domain::Type(*ty)),
            Domain::Set(s) => {
                Some(Domain::Set(remap_post_guard(s, s_local, fields, offset, bound, max_id)?))
            }
        }
    };
    match &e.kind {
        ExprKind::Field(base, i) if matches!(base.kind, ExprKind::Local(l) if l == s_local && !bound.contains(&l)) =>
        {
            let target = fields.get(*i as usize)?;
            if matches!(target.kind, ExprKind::Local(_)) { Some(target.clone()) } else { None }
        }
        ExprKind::Local(l) => {
            if bound.contains(l) {
                let shifted = l.0.checked_add(offset)?;
                *max_id = (*max_id).max(shifted);
                Some(mk(ExprKind::Local(LocalId(shifted))))
            } else {
                None
            }
        }
        ExprKind::Bool(_)
        | ExprKind::Int(_)
        | ExprKind::BitVec(_)
        | ExprKind::Float(_)
        | ExprKind::Rational(_)
        | ExprKind::Char(_)
        | ExprKind::Str(_)
        | ExprKind::Atom(..)
        | ExprKind::Const(_) => Some(e.clone()),
        ExprKind::Field(a, i) => Some(mk(ExprKind::Field(
            Box::new(remap_post_guard(a, s_local, fields, offset, bound, max_id)?),
            *i,
        ))),
        ExprKind::Component(a, i) => Some(mk(ExprKind::Component(
            Box::new(remap_post_guard(a, s_local, fields, offset, bound, max_id)?),
            *i,
        ))),
        ExprKind::Unary(op, a) => Some(mk(ExprKind::Unary(
            *op,
            Box::new(remap_post_guard(a, s_local, fields, offset, bound, max_id)?),
        ))),
        ExprKind::Binary(op, a, b) => Some(mk(ExprKind::Binary(
            *op,
            Box::new(remap_post_guard(a, s_local, fields, offset, bound, max_id)?),
            Box::new(remap_post_guard(b, s_local, fields, offset, bound, max_id)?),
        ))),
        ExprKind::Index(a, b) => Some(mk(ExprKind::Index(
            Box::new(remap_post_guard(a, s_local, fields, offset, bound, max_id)?),
            Box::new(remap_post_guard(b, s_local, fields, offset, bound, max_id)?),
        ))),
        ExprKind::Builtin(b, args) => {
            let mut out = Vec::with_capacity(args.len());
            for a in args {
                out.push(remap_post_guard(a, s_local, fields, offset, bound, max_id)?);
            }
            Some(mk(ExprKind::Builtin(*b, out)))
        }
        ExprKind::Call(f, args) => {
            let mut out = Vec::with_capacity(args.len());
            for a in args {
                out.push(remap_post_guard(a, s_local, fields, offset, bound, max_id)?);
            }
            Some(mk(ExprKind::Call(*f, out)))
        }
        ExprKind::If { cond, then, otherwise } => Some(mk(ExprKind::If {
            cond: Box::new(remap_post_guard(cond, s_local, fields, offset, bound, max_id)?),
            then: Box::new(remap_post_guard(then, s_local, fields, offset, bound, max_id)?),
            otherwise: Box::new(remap_post_guard(
                otherwise, s_local, fields, offset, bound, max_id,
            )?),
        })),
        ExprKind::Struct(id, items) => {
            let mut out = Vec::with_capacity(items.len());
            for a in items {
                out.push(remap_post_guard(a, s_local, fields, offset, bound, max_id)?);
            }
            Some(mk(ExprKind::Struct(*id, out)))
        }
        ExprKind::Tuple(items) => {
            let mut out = Vec::with_capacity(items.len());
            for a in items {
                out.push(remap_post_guard(a, s_local, fields, offset, bound, max_id)?);
            }
            Some(mk(ExprKind::Tuple(out)))
        }
        ExprKind::Ctor(id, i, items) => {
            let mut out = Vec::with_capacity(items.len());
            for a in items {
                out.push(remap_post_guard(a, s_local, fields, offset, bound, max_id)?);
            }
            Some(mk(ExprKind::Ctor(*id, *i, out)))
        }
        ExprKind::Set(items) => {
            let mut out = Vec::with_capacity(items.len());
            for a in items {
                out.push(remap_post_guard(a, s_local, fields, offset, bound, max_id)?);
            }
            Some(mk(ExprKind::Set(out)))
        }
        ExprKind::Seq(items) => {
            let mut out = Vec::with_capacity(items.len());
            for a in items {
                out.push(remap_post_guard(a, s_local, fields, offset, bound, max_id)?);
            }
            Some(mk(ExprKind::Seq(out)))
        }
        ExprKind::Quant { exists, binders, body } => {
            let mut new_binders = Vec::with_capacity(binders.len());
            let mut added = Vec::new();
            for (l, dom) in binders {
                let nd = map_dom(dom, bound, max_id)?;
                let shifted = l.0.checked_add(offset)?;
                *max_id = (*max_id).max(shifted);
                if bound.insert(*l) {
                    added.push(*l);
                }
                new_binders.push((LocalId(shifted), nd));
            }
            let nb = remap_post_guard(body, s_local, fields, offset, bound, max_id);
            for l in added {
                bound.remove(&l);
            }
            Some(mk(ExprKind::Quant { exists: *exists, binders: new_binders, body: Box::new(nb?) }))
        }
        _ => None,
    }
}

fn expr_mentions_next_field(
    e: &Expr,
    scope: &Scope,
    field: u32,
    shadowed: Option<LocalId>,
) -> bool {
    let mut found = false;
    e.visit(&mut |sub| {
        if let ExprKind::Local(l) = sub.kind
            && shadowed != Some(l)
            && matches!(
                scope.locals.get(l.index()).copied().flatten(),
                Some(Bind::StateField(Src::Next, f)) if f == field
            )
        {
            found = true;
        }
    });
    found
}

fn path_mentions_next_field(path: &[PathStep], scope: &Scope, field: u32) -> bool {
    path.iter().any(|step| match step {
        PathStep::Index(k) => expr_mentions_next_field(k, scope, field, None),
        PathStep::Field(_) | PathStep::Component(_) => false,
    })
}

fn clear_next_field_aliases(scope: &mut Scope, field: u32) {
    for slot in &mut scope.locals {
        if matches!(*slot, Some(Bind::StateField(Src::Next, f)) if f == field) {
            *slot = None;
        }
    }
}

fn expr_mentions(e: &Expr, local: LocalId) -> bool {
    let mut found = false;
    e.visit(&mut |sub| {
        if matches!(sub.kind, ExprKind::Local(l) if l == local) {
            found = true;
        }
    });
    found
}

fn domain_mentions(d: &Domain, local: LocalId) -> bool {
    match d {
        Domain::Set(e) => expr_mentions(e, local),
        Domain::Type(_) => false,
    }
}

fn pattern_binds(p: &Pattern, local: LocalId) -> bool {
    match p {
        Pattern::Bind(l) => *l == local,
        Pattern::Struct(_, ps) | Pattern::Tuple(ps) | Pattern::Ctor(_, _, ps) | Pattern::Or(ps) => {
            ps.iter().any(|p| pattern_binds(p, local))
        }
        Pattern::Wild
        | Pattern::Bool(_)
        | Pattern::Int(_)
        | Pattern::BitVec(_)
        | Pattern::Float(_)
        | Pattern::Rational(_)
        | Pattern::Char(_)
        | Pattern::Str(_)
        | Pattern::Atom(..) => false,
    }
}

/// Whether every reference to `local` in `step` writes it directly into a slotted map field of
/// a yielded state, so `local` never needs to be interned into `Store` as a `Kind::Map`.
/// Iterative so deep `let`/`if` chains stay in a small stack (RFD0011).
fn only_stored_in_slotted_fields(step: &Step, local: LocalId, layout: &Layout) -> bool {
    let mut todo = vec![step];
    while let Some(step) = todo.pop() {
        match step {
            Step::Stop => {}
            Step::Yield(e) => match &e.kind {
                ExprKind::Struct(_, fields) => {
                    for (i, f) in fields.iter().enumerate() {
                        if matches!(f.kind, ExprKind::Local(l) if l == local) {
                            if layout.fields[i].keys.is_none() {
                                return false;
                            }
                        } else if expr_mentions(f, local) {
                            return false;
                        }
                    }
                }
                ExprKind::Update { base, updates } => {
                    if expr_mentions(base, local) {
                        return false;
                    }
                    for (path, value) in updates {
                        for p in path {
                            if let PathStep::Index(k) = p
                                && expr_mentions(k, local)
                            {
                                return false;
                            }
                        }
                        if matches!(value.kind, ExprKind::Local(l) if l == local) {
                            if !matches!(
                                path.as_slice(),
                                [PathStep::Field(i)] if layout.fields[*i as usize].keys.is_some()
                            ) {
                                return false;
                            }
                        } else if expr_mentions(value, local) {
                            return false;
                        }
                    }
                }
                _ => {
                    if expr_mentions(e, local) {
                        return false;
                    }
                }
            },
            Step::Let { local: l, value, then } => {
                if expr_mentions(value, local) {
                    return false;
                }
                if *l != local {
                    todo.push(then);
                }
            }
            Step::OneOf { local: l, domain, then } => {
                if domain_mentions(domain, local) {
                    return false;
                }
                if *l != local {
                    todo.push(then);
                }
            }
            Step::Random { domain, outcome, .. } => {
                if domain_mentions(domain, local) || expr_mentions(outcome, local) {
                    return false;
                }
            }
            Step::Any(bs) => todo.extend(bs),
            Step::If { cond, then, otherwise } => {
                if expr_mentions(cond, local) {
                    return false;
                }
                todo.extend([&**then, &**otherwise]);
            }
            Step::Match { scrutinee, arms } => {
                if expr_mentions(scrutinee, local) {
                    return false;
                }
                for (p, arm) in arms {
                    if !pattern_binds(p, local) {
                        todo.push(arm);
                    }
                }
            }
            Step::Bind { local: l, args, then, .. } => {
                if args.iter().any(|a| expr_mentions(a, local)) {
                    return false;
                }
                if *l != local {
                    todo.push(then);
                }
            }
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::store::Store;

    /// Whether the code for a step setting `s` to `value` builds a value while checking.
    fn builds(value: &str) -> bool {
        let source = format!(
            "type Color = | Red | Green | Blue
            const N: Int;
            struct State {{ z: Int, s: Set<Int>, t: (Int, Seq<Int>), b: Bool }}
            impl State {{
                action init() -> State {{ State {{ z: 0, s: {{}}, t: (0, []), b: false }} }}
                action next(self) -> State {{ Self {{ ..self, {value} }} }}
            }}
            model m {{ const N = 3; init = State::init; next = State::next; }}"
        );
        let program = spock_types::load("test.spock", &source, Some("m")).expect("the spec loads");
        let store = Store::new(12, 1);
        let mut heap = Heap::new(store.writer(0));
        let compiled =
            compile(&program, &[], &[], &mut heap, Backend::default()).expect("the spec compiles");
        compiled.code.insts.iter().any(|inst| {
            matches!(
                inst,
                Inst::BuildFinish { .. } | Inst::Op2 { op: Op2::Range | Op2::RangeExcl, .. }
            )
        })
    }

    #[test]
    fn comparing_state_parameters_does_not_intern_tuples() {
        let source = r#"
            struct State { first: Int, last: Int }
            impl State {
                action init() -> State { Self { first: 0, last: 0 } }
                action next(self) -> State { Self { ..self, last: 1 - self.last } }
                fn differs(self, next: State) -> Bool { self != next }
                fn equal(self, next: State) -> Bool { next == self }
            }
            model m {
                init = State::init;
                next = State::next;
                step_properties = [State::differs, State::equal];
            }
        "#;
        let program = spock_types::load("compare.spock", source, None).unwrap();
        let store = Store::new(12, 1);
        let mut heap = Heap::new(store.writer(0));
        let compiled = compile(&program, &[], &[], &mut heap, Backend::Vm).unwrap();
        assert!(
            !compiled
                .code
                .insts
                .iter()
                .any(|inst| { matches!(inst, Inst::BuildFinish { kind: Build::Tuple, .. }) })
        );
        for backend in [Backend::Vm, Backend::MachineCode] {
            let options = crate::Options { workers: 1, ..crate::Options::exact() };
            let report = crate::check_on(&program, &options, backend);
            assert!(
                matches!(report.outcome, crate::Outcome::PropertyViolated { name, .. } if name.ends_with("equal"))
            );
        }
    }

    #[test]
    fn a_bound_state_update_keeps_prior_writes_and_evaluates_overwritten_values() {
        for (changes, expected) in [
            ("b: self.a, a: self.b", Some("s.a == 1 && s.b == 0 && s.table[1] == 7")),
            (
                "table: self.table.update(2, 3).update(1, self.table[2]).update(2, 9),
                 xs: self.xs.update(0, 4).update(1, self.xs[0])",
                Some("s.table[1] == 6 && s.table[2] == 9 && s.xs[0] == 4 && s.xs[1] == 5"),
            ),
            ("b: 1 / self.a, a: self.table[self.a]", None),
            ("table: self.table.update(2, 1 / self.a).update(2, 9), a: self.table[self.a]", None),
        ] {
            let predicate = expected.unwrap_or("s.a == 0");
            let source = format!(
                r#"
                struct State {{ a: Int, b: Int, table: Map<Int, Int>, xs: Seq<Int> }}
                impl State {{
                    action init() -> State {{
                        State {{ a: 0, b: 1, table: {{1 -> 7, 2 -> 6}}, xs: [5, 8] }}
                    }}
                    action next(self) -> State {{ self }}
                    fn ok(self) -> Bool {{
                        let s = Self {{ ..self, {changes} }};
                        {predicate}
                    }}
                }}
                model m {{ init = State::init; next = State::next; invariants = [State::ok]; }}
                "#
            );
            let program = spock_types::load("bound.spock", &source, None).unwrap();
            let store = Store::new(12, 1);
            let mut heap = Heap::new(store.writer(0));
            let compiled = compile(&program, &[], &[], &mut heap, Backend::Vm).unwrap();
            assert!(!compiled.code.insts.iter().any(|i| matches!(i, Inst::SetField { .. })));
            for backend in [Backend::Vm, Backend::MachineCode] {
                let options = crate::Options { workers: 1, ..crate::Options::exact() };
                let report = crate::check_on(&program, &options, backend);
                if expected.is_some() {
                    assert_eq!(report.outcome, crate::Outcome::Ok);
                } else {
                    assert!(
                        matches!(&report.outcome, crate::Outcome::Error { message, .. } if message.contains("division by zero"))
                    );
                }
            }
        }
    }

    #[test]
    fn a_tail_loop_on_the_current_state_needs_no_initial_call_frame() {
        let source = r#"
            struct State { steps: Int, target: Int }
            impl State {
                action init() -> State { State { steps: 3, target: 1 } }
                action next(self) -> State { self }
                fn follow(self, p: Int, n: Int) -> Int {
                    if n == 0 { p } else { self.follow(self.target - p, n - 1) }
                }
                fn ok(self) -> Bool {
                    all p in 0..=1 { self.follow(p, self.steps) == self.target - p }
                }
            }
            model m { init = State::init; next = State::next; invariants = [State::ok]; }
        "#;
        let program = spock_types::load("loop.spock", source, None).unwrap();
        let store = Store::new(12, 1);
        let mut heap = Heap::new(store.writer(0));
        let compiled = compile(&program, &[], &[], &mut heap, Backend::Vm).unwrap();
        assert!(!compiled.code.insts.iter().any(|i| matches!(i, Inst::CallFn { .. })));
        for backend in [Backend::Vm, Backend::MachineCode] {
            let options = crate::Options { workers: 1, ..crate::Options::exact() };
            let report = crate::check_on(&program, &options, backend);
            assert_eq!(report.outcome, crate::Outcome::Ok);
        }
    }

    #[test]
    fn action_guards_share_a_successful_read_per_iteration() {
        let source = r#"
            struct Row { phase: Int }
            struct State { rows: Map<Int, Row>, seen: Int }
            impl State {
                action init() -> State {
                    State { rows: { 1 -> Row { phase: 0 }, 2 -> Row { phase: 1 } }, seen: 0 }
                }
                action left(self, p: Int) -> State {
                    require self.rows[p].phase == 0;
                    Self { ..self, seen: p }
                }
                action right(self, p: Int) -> State {
                    require self.rows[p].phase == 1;
                    Self { ..self, seen: p + 2 }
                }
                action next(self) -> State {
                    any p in 1..=2 { any { self.left(p), self.right(p) } }
                }
                fn ok(self) -> Bool { self.seen in {0, 1, 4} }
            }
            model m { init = State::init; next = State::next; invariants = [State::ok]; }
        "#;
        let program = spock_types::load("guards.spock", source, None).unwrap();
        let store = Store::new(12, 1);
        let mut heap = Heap::new(store.writer(0));
        let compiled = compile(&program, &[], &[], &mut heap, Backend::Vm).unwrap();
        let gets =
            compiled.code.insts.iter().filter(|i| matches!(i, Inst::Op2 { op: Op2::Get, .. }));
        assert_eq!(gets.count(), 1);
        for backend in [Backend::Vm, Backend::MachineCode] {
            let options = crate::Options { workers: 1, ..crate::Options::exact() };
            let report = crate::check_on(&program, &options, backend);
            assert_eq!(report.outcome, crate::Outcome::Ok);
            assert_eq!((report.distinct, report.generated), (3, 7));
        }
    }

    #[test]
    fn action_guards_cannot_reuse_a_conditional_or_nested_read() {
        let source = r#"
            struct State { rows: Map<Int, Int>, ready: Bool }
            impl State {
                action init() -> State { State { rows: { 1 -> 0 }, ready: false } }
                action first(self, p: Int) -> State {
                    require self.ready;
                    any { self.read(p), self.read(p) }
                }
                action read(self, p: Int) -> State { require self.rows[p] == 0; self }
                action next(self) -> State {
                    any p in 1..=2 { any { self.first(p), self.read(p) } }
                }
            }
            model m { init = State::init; next = State::next; }
        "#;
        let program = spock_types::load("guards.spock", source, None).unwrap();
        for backend in [Backend::Vm, Backend::MachineCode] {
            let options = crate::Options { workers: 1, ..crate::Options::exact() };
            let report = crate::check_on(&program, &options, backend);
            let crate::Outcome::Error { message, .. } = report.outcome else {
                panic!("{:?}", report.outcome);
            };
            assert!(message.contains("key isn't in the map"), "{message}");
        }
    }

    #[test]
    fn eager_init_needs_large_unconditional_constant_choices() {
        fn eager(init: &str) -> bool {
            let source = format!(
                r#"
                type A = 0..=15;
                type B = A;
                fn options() -> Set<Int> {{ {{0, 1, 2, 3, 4, 5, 6, 7}} }}
                struct State {{ x: Int }}
                impl State {{
                    action init() -> State {{ {init} }}
                    action next(self) -> State {{ self }}
                }}
                model m {{ init = State::init; next = State::next; }}
            "#
            );
            let p = spock_types::load("startup.spock", &source, None)
                .unwrap_or_else(|e| panic!("{}", e.render("startup.spock", &source)));
            let store = Store::new(12, 1);
            let mut heap = Heap::new(store.writer(0));
            compile(&p, &[], &[], &mut heap, Backend::Vm).unwrap().code.init_heavy
        }

        assert!(eager("any a: A, b: B, c: A, d: B { State { x: a + b + c + d } }"));
        assert!(eager("any a in 0..8192 { let b = one_of(options()); State { x: a + b } }"));
        assert!(!eager("any a in 0..8191 { let b = one_of(options()); State { x: a + b } }"));
        assert!(!eager("any a: A, b: B { State { x: a + b } }"));
        assert!(!eager("any a in 0..1024 { require a == 3; any b in 0..1024 { State { x: b } } }"));
        assert!(!eager("any a in 0..1024 { any b in 0..a { State { x: b } } }"));
        assert!(!eager("any a in 5..1 { any b in 0..100000 { State { x: b } } }"));
    }

    #[test]
    fn literal_values_are_built_when_compiling() {
        assert!(!builds("z: 1"));
        assert!(!builds("s: {3, 1, N}"));
        assert!(!builds("s: 1..=N"));
        assert!(!builds("s: (0..N) - {1}"));
        assert!(!builds("t: (N, [2, 1])"));
        assert!(!builds("b: Blue in {Red, Blue}"));
        assert!(!builds("z: (0..=4095).len()"));
    }

    #[test]
    fn a_range_is_counted_without_being_built() {
        // Its bounds say how many elements it has, whenever they are known.
        assert!(!builds("z: (self.z..=self.z + 5).len()"));
        assert!(!builds("z: (self.z..self.z + 5).len()"));
        assert!(!builds("z: (0..=99999999).len()"));
        // As a value, or as an operand, it is a set.
        assert!(builds("s: self.z..=self.z + 5"));
        assert!(builds("z: ((self.z..=self.z + 5) | {0}).len()"));
    }

    #[test]
    fn long_chains_compile_in_a_small_stack() {
        // `a || b || ..` and `a + b + ..` nest down their left side as deep as they are long.
        // In wasm the compiler runs on the JavaScript engine's stack, which in Safari's Workers
        // ran out in chains of 230 terms (RFD0011). They compile in a loop, so a stack the
        // recursion would need many times over holds chains of 3,000 terms.
        let chain = |term: &str, op: &str| vec![term; 3000].join(op);
        let source = format!(
            "struct State {{ x: 0..=1 }}
            impl State {{
                action init() -> State {{ State {{ x: 0 }} }}
                action next(self) -> State {{ Self {{ x: 1 - self.x }} }}
                fn one_holds(self) -> Bool {{ {} }}
                fn all_hold(self) -> Bool {{ {} }}
                fn sum_fits(self) -> Bool {{ {} >= 0 }}
            }}
            model m {{
                init = State::init;
                next = State::next;
                invariants = [State::one_holds, State::all_hold, State::sum_fits];
            }}",
            chain("self.x == 0", " || "),
            chain("self.x <= 1", " && "),
            chain("self.x", " + "),
        );
        let program = spock_types::load("test.spock", &source, Some("m")).expect("the spec loads");
        let compiles = || {
            let store = Store::new(12, 1);
            let mut heap = Heap::new(store.writer(0));
            compile(&program, &[], &[], &mut heap, Backend::default()).is_ok()
        };
        let small = std::thread::Builder::new().stack_size(256 * 1024);
        let compiled = std::thread::scope(|s| small.spawn_scoped(s, compiles).map(|t| t.join()));
        assert!(matches!(compiled, Ok(Ok(true))), "the spec compiles");
    }

    #[test]
    fn long_lets_and_else_ifs_compile_in_a_small_stack() {
        // A block's lets nest each in the last, as an `if`'s `else if`s and an action's
        // `require`s do, as deep as a spec writes them. The compiler goes down them in a loop,
        // as do its copies of the actions' bodies, hoisted and dropped, and the naming of a
        // trace's steps, so a stack the recursion would need many times over holds chains of
        // 3,000 (RFD0011).
        let n = 3000;
        let lets: String = (1..n).map(|i| format!("let v{i} = v{} + 1; ", i - 1)).collect();
        let else_ifs: String =
            (0..n).map(|i| format!("if self.x == {i} {{ {i} }} else ")).collect();
        let statements = |v: &str| -> String {
            (1..n).map(|i| format!("let {v}{i} = {v}{}; require {v}{i} <= 1; ", i - 1)).collect()
        };
        let else_steps: String = (0..n)
            .map(|i| format!("if self.x == {i} {{ Self {{ x: {} }} }} else ", (i + 1) % 2))
            .collect();
        let source = format!(
            "struct State {{ x: 0..=1 }}
            impl State {{
                action init() -> State {{ let i0 = one_of(0..=1); {init}State {{ x: i{last} }} }}
                action flip(self) -> State {{ let s0 = self.x; {flip}Self {{ x: 1 - s{last} }} }}
                action pick(self) -> State {{ let k = one_of(0..=1); {pick}{{ Self {{ x: k }} }} }}
                action next(self) -> State {{ any {{ self.flip(), self.pick() }} }}
                fn lets(self) -> Int {{ let v0 = self.x; {lets}v{last} - {last} }}
                fn else_ifs(self) -> Int {{ {else_ifs}{{ 7 }} }}
                fn fits(self) -> Bool {{ self.lets() == self.x && self.else_ifs() <= 1 }}
            }}
            model m {{ init = State::init; next = State::next; invariants = [State::fits]; }}",
            init = statements("i"),
            flip = statements("s"),
            pick = else_steps,
            last = n - 1,
        );
        let program = spock_types::load("test.spock", &source, Some("m")).expect("the spec loads");
        let compiles = || {
            let store = Store::new(12, 1);
            let mut heap = Heap::new(store.writer(0));
            // The VM's loop, as in wasm: machine code would take seconds in cranelift.
            let compiled = compile(&program, &[], &[], &mut heap, Backend::Vm).is_ok();
            compiled && crate::trace::step_actions(&program) == ["State::flip", "State::pick"]
        };
        let small = std::thread::Builder::new().stack_size(256 * 1024);
        let compiled = std::thread::scope(|s| small.spawn_scoped(s, compiles).map(|t| t.join()));
        assert!(matches!(compiled, Ok(Ok(true))), "the spec compiles");
    }

    #[test]
    fn values_that_read_the_state_are_built_when_checking() {
        assert!(builds("s: {3, self.z}"));
        assert!(builds("s: 1..=self.z"));
        assert!(builds("t: (N, [2, self.z])"));
        assert!(builds("b: Blue in {Red, if self.b { Blue } else { Green }}"));
        // Longer ranges, which may never be evaluated, aren't built when compiling.
        assert!(builds("s: 0..=4096"));
        assert!(builds("z: ((0..=4096) - {1}).len()"));
    }

    #[test]
    fn r5_r9_r12_bytecode_caches_subsets_and_skips_enabled_tuple_builds() {
        // R12: `self.s.subsets()` inside a loop must be cached via `Inst::Cached`.
        let r12 = r#"
            struct State { n: Int, s: Set<Int> }
            impl State {
                action init() -> State { State { n: 0, s: 0..4 } }
                action next(self) -> State {
                    let a = one_of(0..10);
                    let ss = self.s.subsets();
                    require ss.len() < a;
                    Self { ..self, n: self.n }
                }
            }
            model m { init = State::init; next = State::next; }
        "#;
        let program = spock_types::load("r12.spock", r12, Some("m")).expect("r12 loads");
        let store = Store::new(12, 1);
        let mut heap = Heap::new(store.writer(0));
        let compiled = compile(&program, &[], &[], &mut heap, Backend::Vm).expect("r12 compiles");
        assert!(
            compiled.code.insts.iter().any(|i| matches!(i, Inst::Cached { .. })),
            "expected Inst::Cached for loop-invariant self.s.subsets()"
        );

        // R5: costly pure `let` inside a potentially empty loop stays in place with `Inst::Cached`.
        let r5 = r#"
            struct State { n: Int, s: Set<Int>, e: Set<Int> }
            impl State {
                action init() -> State { State { n: 0, s: 0..5, e: {} } }
                action next(self) -> State {
                    let m = one_of(self.e);
                    require m > 0;
                    let c = { x for x in self.s if all y in self.s { x <= y || y <= x } };
                    require c.len() >= 0;
                    Self { ..self, n: self.n }
                }
            }
            model m { init = State::init; next = State::next; }
        "#;
        let program = spock_types::load("r5.spock", r5, Some("m")).expect("r5 loads");
        let store = Store::new(12, 1);
        let mut heap = Heap::new(store.writer(0));
        let compiled = compile(&program, &[], &[], &mut heap, Backend::Vm).expect("r5 compiles");
        assert!(
            compiled.code.insts.iter().any(|i| matches!(i, Inst::Cached { .. })),
            "expected costly let to stay inside loop with Inst::Cached"
        );

        // R9: `enabled(self.act())` over a slotted-map state with an infallible update
        // must neither build a state tuple nor materialize slotted maps (`LoadField`).
        let r9 = r#"
            type K = 0..=7;
            struct State { n: Int, a: Map<K, Int>, e: Int }
            impl State {
                action init() -> State { State { n: 0, a: { k -> 0 for k: K }, e: 0 } }
                action act(self) -> State { require self.n >= 0; Self { ..self, e: self.e } }
                action next(self) -> State { self }
                fn can(self) -> Bool { enabled(self.act()) }
            }
            model m { init = State::init; next = State::next; invariants = [State::can]; }
        "#;
        let program = spock_types::load("r9.spock", r9, Some("m")).expect("r9 loads");
        let store = Store::new(12, 1);
        let mut heap = Heap::new(store.writer(0));
        let compiled = compile(&program, &[], &[], &mut heap, Backend::Vm).expect("r9 compiles");
        assert!(
            !compiled
                .code
                .insts
                .iter()
                .any(|i| matches!(i, Inst::BuildFinish { kind: Build::Tuple, .. })),
            "enabled() with infallible update must not construct a state tuple"
        );
        assert!(
            !compiled.code.insts.iter().any(|i| matches!(i, Inst::LoadField { .. })),
            "enabled() with infallible update must not materialize slotted maps"
        );
    }

    /// Compiles a model with a single invariant body `inv` and returns the invariant's bytecode.
    fn invariant_insts(inv: &str) -> Vec<Inst> {
        let source = format!(
            "type Color = | Red | Green | Blue
            type AtomT;
            struct Pair {{ a: Int, b: Int }}
            type Tagged = | Empty | Wrap(Int)
            struct State {{
                n: Int,
                s: Set<Int>,
                t: Set<Int>,
                ps: Set<Pair>,
                pt: Set<Pair>,
                cs: Set<Color>,
                ct: Set<Color>,
                qs: Seq<Int>,
                ss: Set<Set<Int>>,
                m: Map<Int, Int>,
                ts: Set<Tagged>,
            }}
            impl State {{
                action init() -> State {{
                    State {{
                        n: 5,
                        s: {{1, 2, 3}},
                        t: {{2, 4}},
                        ps: {{Pair {{ a: 1, b: 2 }}}},
                        pt: {{Pair {{ a: 2, b: 3 }}}},
                        cs: {{Red, Green}},
                        ct: {{Green, Blue}},
                        qs: [1, 2, 1],
                        ss: {{{{1, 2}}, {{3}}}},
                        m: {{1 -> 10, 2 -> 20}},
                        ts: {{Wrap(1)}},
                    }}
                }}
                action next(self) -> State {{ self }}
                fn check_inv(self) -> Bool {{ {inv} }}
            }}
            model m {{ type AtomT = {{a1, a2, a3}}; init = State::init; next = State::next; invariants = [State::check_inv]; }}"
        );
        let program = spock_types::load("lazy.spock", &source, Some("m")).expect("spec loads");
        let store = Store::new(12, 1);
        let mut heap = Heap::new(store.writer(0));
        let compiled = compile(&program, &[], &[], &mut heap, Backend::Vm).expect("spec compiles");
        let start = compiled.code.pos(compiled.invariants[0].entry.at);
        compiled.code.insts[start..].to_vec()
    }

    #[test]
    fn lazy_set_lowerings_avoid_intermediate_set_allocations() {
        let has_set_build = |insts: &[Inst]| {
            insts.iter().any(|i| {
                matches!(
                    i,
                    Inst::BuildFinish { kind: Build::Set, .. }
                        | Inst::Op2 {
                            op: Op2::Range
                                | Op2::RangeExcl
                                | Op2::Maps
                                | Op2::Union
                                | Op2::Intersect
                                | Op2::Diff,
                            ..
                        }
                        | Inst::Op1 {
                            op: Op1::Elements | Op1::UnionAll | Op1::Keys | Op1::Subsets,
                            ..
                        }
                )
            })
        };
        for expr in [
            // Lazy min / max
            "{ k for k in self.s if k > self.n }.min() >= 0",
            "{ k for k in self.s if k < self.n }.max() <= 10",
            "{ p.a for p in self.ps }.min() >= 0",
            "(1..=self.n).min() == 1 && (1..self.n).max() == self.n - 1",
            "{ self.n, self.n + 1, self.n + 2 }.min() == self.n",
            "self.qs.elements().max() >= 0",
            "self.ss.flatten().min() >= 0",
            // Unified emptiness / disjointness
            "(self.ps & self.pt).is_empty() && !(self.ps - self.pt).is_empty()",
            "{ k for k in self.s if k > self.n }.is_empty()",
            "self.ss.flatten().is_empty() && self.qs.elements().is_empty()",
            "self.m.keys().is_empty() && (1..=self.n) != {}",
            "maps(self.s, self.t) != {} && self.s.subsets() != {}",
            // Identity filtered SetOf.len() / count()
            "{ k for k in self.s if k > self.n }.len() >= 0",
            "self.s.count(fn(k) { k > self.n }) >= 0",
            // Membership streaming
            "self.n in self.qs.elements() && self.n in self.ss.flatten()",
            "self.n in self.m.keys()",
            "self.n in { k for k in self.s if k > 0 }",
            "Pair { a: self.n, b: 1 } in { Pair { a, b } for a in self.s, b in self.t }",
            "Wrap(self.n) in { Wrap(k) for k in self.s if k > 0 }",
            "Pair { a: 1, b: 2 } in (self.ps | self.pt)",
            "Pair { a: 1, b: 2 } in (self.ps & self.pt)",
            "Pair { a: 1, b: 2 } in (self.ps - self.pt)",
            // Unordered consumers & lazy subset
            "all x in self.qs.elements() { x > 0 }",
            "all x in self.ss.flatten() { x > 0 }",
            "all x in { k for k in self.s if k > 0 }, y in self.t { x + y > 0 }",
            "self.qs.elements() <= self.s && self.ss.flatten() <= self.s",
            "{ k for k in self.s if k > 0 } <= self.t",
            "self.s <= (0..=self.n) && self.s <= self.m.keys()",
            // Order-preserving each_bind (choose observes canonical order)
            "(choose x in { k for k in self.s if k > 0 } { x > 0 }) > 0",
            "(choose x in (1..=self.n) - self.s - {self.n} { x > 0 }) > 0",
            "(choose x in self.ps & self.pt { x.a > 0 }).a > 0",
        ] {
            let insts = invariant_insts(expr);
            assert!(
                !has_set_build(&insts),
                "unexpected set materialization in `{expr}`: {insts:?}"
            );
        }
    }

    #[test]
    fn plain_always_bitset_ops_stay_branchless_without_loops() {
        // `(cs & ct).is_empty()` on `AlwaysCtor` must use `Op2::Intersect`, not `IterStart`.
        let inter_empty = invariant_insts("(self.cs & self.ct).is_empty()");
        assert!(inter_empty.iter().any(|i| matches!(i, Inst::Op2 { op: Op2::Intersect, .. })));
        assert!(!inter_empty.iter().any(|i| matches!(i, Inst::IterStart { .. })));

        // `{Red, Blue} <= self.cs` (`is_literal` on `AlwaysCtor`) must emit `Op2::Subset`,
        // not unrolled `Op2::In` checks.
        let lit_sub = invariant_insts("{Red, Blue} <= self.cs");
        assert!(lit_sub.iter().any(|i| matches!(i, Inst::Op2 { op: Op2::Subset, .. })));
        assert!(!lit_sub.iter().any(|i| matches!(i, Inst::Op2 { op: Op2::In, .. })));

        // `Red in (self.cs | self.ct)` on `AlwaysCtor` keeps `Op2::Union` + `Op2::In`.
        let union_in = invariant_insts("Red in (self.cs | self.ct)");
        assert!(union_in.iter().any(|i| matches!(i, Inst::Op2 { op: Op2::Union, .. })));

        // `choose c in self.cs - self.ct { true }` on `AlwaysCtor` uses `Op2::Diff` + `IterStart`,
        // not a skip-loop calling `Op2::In`.
        let diff_iter = invariant_insts("(choose c in self.cs - self.ct { true }) == Red");
        assert!(diff_iter.iter().any(|i| matches!(i, Inst::Op2 { op: Op2::Diff, .. })));
        assert!(!diff_iter.iter().any(|i| matches!(i, Inst::Op2 { op: Op2::In, .. })));
    }

    #[test]
    fn disjointness_of_built_sets_is_one_op_without_a_probe_loop() {
        // #122: `(A & B).is_empty()` on two built sets is one `Op2::Disjoint`: not a bytecode
        // loop calling `Op2::In` for each element of the smaller set (0.57-0.80x of building
        // `A & B` on two 40-element `Set<Row>`s), nor `Op2::Intersect` building `A & B`.
        let ops = |insts: &[Inst], op: Op2| {
            insts.iter().filter(|i| matches!(i, Inst::Op2 { op: o, .. } if *o == op)).count()
        };
        for expr in [
            "(self.ps & self.pt).is_empty()",
            "!(self.ps & self.pt).is_empty()",
            "(self.ps & self.pt) == {}",
            "(self.s & self.t).is_empty()",
            "(self.ts & self.ts).is_empty()",
            "(self.ps & { Pair { a: 1, b: 2 } }).is_empty()",
        ] {
            let insts = invariant_insts(expr);
            assert_eq!(ops(&insts, Op2::Disjoint), 1, "`{expr}`: {insts:?}");
            assert_eq!(ops(&insts, Op2::In) + ops(&insts, Op2::Intersect), 0, "`{expr}`");
            assert!(!insts.iter().any(|i| matches!(i, Inst::IterStart { .. })), "`{expr}`");
        }
        // Each inner set of `union_all()` is tested against the other set by one op as well.
        let flat = invariant_insts("(self.ss.flatten() & self.s).is_empty()");
        assert_eq!(ops(&flat, Op2::Disjoint), 1, "{flat:?}");
        assert_eq!(ops(&flat, Op2::In) + ops(&flat, Op2::Intersect), 0, "{flat:?}");
    }

    #[test]
    fn pascal_rank_interval_exact_and_overflow_safe() {
        assert_eq!(pascal_rank_interval(0, 0, 0), Some((0, 1)));
        assert_eq!(pascal_rank_interval(0, 1, 0), Some((0, 0)));
        assert_eq!(pascal_rank_interval(10, 8, 8), Some((968, 1013)));
        assert_eq!(pascal_rank_interval(20, 2, 2), Some((21, 211)));
        assert_eq!(pascal_rank_interval(5, 3, 2), Some((0, 0)));
        assert_eq!(pascal_rank_interval(5, 6, 10), Some((0, 0)));
        assert_eq!(pascal_rank_interval(5, 0, 100), Some((0, 32)));
        assert_eq!(pascal_rank_interval(5, 1, 100), Some((1, 32)));
        assert_eq!(pascal_rank_interval(54, 0, 54), Some((0, 1u64 << 54)));
        assert_eq!(pascal_rank_interval(55, 0, 55), None);
    }

    #[test]
    fn lazy_domains_emit_expected_zero_opcode_bytecode() {
        // 1. Domain::Type(Range) -> IterRange, Domain::Type(Set<0..18>) -> IterSubsets.
        let src_types = r#"
            type BigR = 0..=10000;
            type Elem = 0..18;
            struct State { x: BigR, s: Set<Elem> }
            impl State {
                action init() -> State { State { x: 0, s: {} } }
                action next(self) -> State {
                    any x: BigR {
                        require x == 0;
                        any s: Set<Elem> {
                            require s.len() == 2;
                            Self { x, s }
                        }
                    }
                }
            }
            model m { init = State::init; next = State::next; }
        "#;
        let prog = spock_types::load("lazy.spock", src_types, Some("m")).expect("spec loads");
        let store = Store::new(12, 1);
        let mut heap = Heap::new(store.writer(0));
        let compiled = compile(&prog, &[], &[], &mut heap, Backend::Vm).expect("spec compiles");
        let iter_ranges =
            compiled.code.insts.iter().filter(|i| matches!(i, Inst::IterRange { .. })).count();
        assert!(iter_ranges >= 2, "expected IterRange for both BigR and Pascal Set<Elem>");
        assert!(
            !compiled.code.insts.iter().any(|i| matches!(i, Inst::IterSubsets { .. })),
            "constant Pascal Set<Elem> with s.len() == 2 should slice via IterRange"
        );

        // 2. Deep 12-level EXCEPT chain stays slotted (CopyField + PutSlot, zero Op3::Put).
        let src_except = r#"
            type K = 0..12;
            struct State { m: Map<K, Int> }
            impl State {
                action init() -> State { State { m: { k -> 0 for k: K } } }
                action next(self) -> State {
                    Self {
                        ..self,
                        m: self.m
                            .update(0, 1).update(1, 2).update(2, 3).update(3, 4)
                            .update(4, 5).update(5, 6).update(6, 7).update(7, 8)
                            .update(8, 9).update(9, 10).update(10, 11).update(11, 12),
                    }
                }
            }
            model m { init = State::init; next = State::next; }
        "#;
        let prog_e = spock_types::load("except12.spock", src_except, Some("m")).expect("loads");
        let store_e = Store::new(12, 1);
        let mut heap_e = Heap::new(store_e.writer(0));
        let comp_e = compile(&prog_e, &[], &[], &mut heap_e, Backend::Vm).expect("compiles");
        assert!(comp_e.code.insts.iter().any(|i| matches!(i, Inst::CopyField { .. })));
        let puts = comp_e.code.insts.iter().filter(|i| matches!(i, Inst::PutSlot { .. })).count();
        assert_eq!(puts, 12);
        assert!(
            !comp_e.code.insts.iter().any(|i| matches!(i, Inst::Op3 { op: Op3::Put, .. })),
            "12-level EXCEPT chain should stay slotted without heap Op3::Put"
        );
    }
}
