//! Moves the statements of an action's loops that the loop's iterations don't change out of
//! the loop, where nobody can tell: the successors, their order and the errors stay as they
//! were. A statement is a `let`, or a `require`: a [`Step::If`] that stops otherwise.
//!
//! `any b in B, f in F { require f < b; .. }` tests `f < b` once for each `b` and `f`, and
//! then loops over the rest; the loop skeleton of the combinations it rules out never runs.
//!
//! A statement leaves the loop if
//!
//! 1. it reads neither the loop's local nor a local of a statement that stays, and
//! 2. it can't fail, and
//! 3. if it is a `require`, every statement that stays before it can't fail, and neither
//!    can the loop's domain, which it now comes before.
//!
//! A `let` that can't fail has no effect but its value, so it moves past anything. A
//! `require` that can't fail only rules out branches, and moves past what can't fail either:
//! otherwise it could hide an error. Successors come out in the same order, since a `require`
//! outside a loop rules out exactly the iterations it ruled out inside.

use std::collections::{HashMap, HashSet};

use spock_ir::{
    ActionId, BinOp, Builtin, ConstId, Domain, Expr, ExprKind, FnId, LocalId, PathStep, Program,
    Step, Ty, Type, TypeDefKind, TypeId, UnOp,
};

use crate::rt::{MAX_ELEMENTS, MAX_SUBSETS_OF};

pub(crate) struct Hoist<'p> {
    program: &'p Program,
    /// Whether each function's body can fail, as worked out so far.
    fails: HashMap<FnId, bool>,
    /// Whether each action's body can fail, as worked out so far.
    action_fails: HashMap<ActionId, bool>,
    /// The value of each constant that is a small integer.
    pub ints: Vec<Option<i64>>,
    /// The cardinality of each constant that is a set.
    pub set_lens: Vec<Option<usize>>,
}

/// A statement at the head of a loop's body.
#[derive(Clone, Copy)]
enum Statement<'s> {
    Let(LocalId, &'s Expr),
    Require(&'s Expr),
}

impl<'p> Hoist<'p> {
    pub(crate) fn new(program: &'p Program) -> Hoist<'p> {
        Hoist {
            program,
            fails: HashMap::new(),
            action_fails: HashMap::new(),
            ints: Vec::new(),
            set_lens: Vec::new(),
        }
    }

    /// `step`, with what can leave each loop moved out of it, inner loops first so that a
    /// statement can leave several.
    ///
    /// A step's lets, `require`s and `else if`s nest each in the last, as deep as a spec
    /// writes them, deeper than wasm's stack holds in some engines (RFD0011), so down a chain
    /// of them in a loop, and the step is rebuilt from the chain's end. A `require` is an `if`
    /// whose `else` stops, and the chain goes on in its `then`; after an `else if`, in its
    /// `else`, once its `then` is done, as the recursion did.
    pub(crate) fn step(&mut self, step: &Step) -> Step {
        enum Link {
            Let(LocalId, Expr),
            Require(Expr),
            Else(Expr, Step),
        }
        let mut links = Vec::new();
        let mut rest = step;
        loop {
            match rest {
                Step::Let { local, value, then } => {
                    links.push(Link::Let(*local, value.clone()));
                    rest = then;
                }
                Step::If { cond, then, otherwise } if matches!(**otherwise, Step::Stop) => {
                    let mut conjuncts = Vec::new();
                    split_and(cond, &mut conjuncts);
                    for c in conjuncts {
                        links.push(Link::Require(c.clone()));
                    }
                    rest = then;
                }
                Step::If { cond, then, otherwise } => {
                    let then = self.step(then);
                    links.push(Link::Else(cond.clone(), then));
                    rest = otherwise;
                }
                _ => break,
            }
        }
        let mut out = self.step_one(rest);
        // Drain any leading `let`/`require` hoisted out of `rest` (e.g. a `OneOf`) so pure
        // outer `let`s can also sink past newly hoisted guards.
        out = loop {
            match out {
                Step::Let { local, value, then } => {
                    links.push(Link::Let(local, value));
                    out = *then;
                }
                Step::If { cond, then, otherwise } if matches!(*otherwise, Step::Stop) => {
                    links.push(Link::Require(cond));
                    out = *then;
                }
                other => break other,
            }
        };
        // Sink strictly infallible `Step::Let` bindings past independent `Require` guards and
        // `Let` bindings within each straight-line segment (between `Else` nodes).
        let mut sunk = Vec::with_capacity(links.len());
        let mut seg: Vec<Link> = Vec::new();
        let flush_segment = |hoist: &mut Self, seg: &mut Vec<Link>, dst: &mut Vec<Link>| {
            let m = seg.len();
            if m <= 1 {
                dst.append(seg);
                return;
            }
            let has_let = seg.iter().any(|l| matches!(l, Link::Let(..)));
            let has_req = seg.iter().any(|l| matches!(l, Link::Require(..)));
            if !has_let || !has_req {
                dst.append(seg);
                return;
            }
            let mut before: Vec<Vec<usize>> = vec![Vec::new(); m + 1];
            let mut anchored = vec![false; m];
            let mut earliest_use: HashMap<LocalId, usize> = HashMap::new();
            for i in (0..m).rev() {
                match &seg[i] {
                    Link::Require(cond) => {
                        anchored[i] = true;
                        record_earliest_reads(cond, i, &mut earliest_use);
                    }
                    Link::Let(local, value) => {
                        if hoist.can_fail(value) {
                            anchored[i] = true;
                            record_earliest_reads(value, i, &mut earliest_use);
                        } else {
                            let target = earliest_use.get(local).copied().unwrap_or(m);
                            before[target].push(i);
                            record_earliest_reads(value, target, &mut earliest_use);
                        }
                    }
                    Link::Else(..) => unreachable!("segments exclude Else"),
                }
            }
            let mut slots: Vec<Option<Link>> = seg.drain(..).map(Some).collect();
            for slot in 0..m {
                for &idx in before[slot].iter().rev() {
                    if let Some(link) = slots[idx].take() {
                        dst.push(link);
                    }
                }
                if anchored[slot]
                    && let Some(link) = slots[slot].take()
                {
                    dst.push(link);
                }
            }
            for &idx in before[m].iter().rev() {
                if let Some(link) = slots[idx].take() {
                    dst.push(link);
                }
            }
        };
        for link in links {
            if matches!(link, Link::Else(..)) {
                flush_segment(self, &mut seg, &mut sunk);
                sunk.push(link);
            } else {
                seg.push(link);
            }
        }
        flush_segment(self, &mut seg, &mut sunk);
        for link in sunk.into_iter().rev() {
            out = match link {
                Link::Let(local, value) => Step::Let { local, value, then: Box::new(out) },
                Link::Require(cond) => {
                    Step::If { cond, then: Box::new(out), otherwise: Box::new(Step::Stop) }
                }
                Link::Else(cond, then) => {
                    Step::If { cond, then: Box::new(then), otherwise: Box::new(out) }
                }
            };
        }
        out
    }

    /// `step`, but for a `let` or an `if`, which [`Hoist::step`] takes.
    fn step_one(&mut self, step: &Step) -> Step {
        match step {
            Step::Let { .. } | Step::If { .. } => unreachable!("`step` takes lets and ifs"),
            Step::Yield(e) => Step::Yield(e.clone()),
            Step::Stop => Step::Stop,
            // Preserve one terminal yield site per random arm.
            Step::Random { .. } => step.clone(),
            Step::OneOf { local, domain, then } => {
                let body = self.step(then);
                self.out_of(*local, domain, body)
            }
            Step::Any(branches) => Step::Any(branches.iter().map(|b| self.step(b)).collect()),
            Step::Match { scrutinee, arms } => Step::Match {
                scrutinee: scrutinee.clone(),
                arms: arms.iter().map(|(p, arm)| (p.clone(), self.step(arm))).collect(),
            },
            Step::Bind { local, action, args, then } => Step::Bind {
                local: *local,
                action: *action,
                args: args.clone(),
                then: Box::new(self.step(then)),
            },
        }
    }

    /// The loop over `domain` binding `local` with body `body`, with the statements that can
    /// leave it in front of it.
    fn out_of(&mut self, local: LocalId, domain: &Domain, body: Step) -> Step {
        let domain_fails = match domain {
            Domain::Set(set) => self.can_fail(set),
            Domain::Type(_) => false,
        };
        let domain_nonempty = self.domain_known_nonempty(domain);
        let mut stmts = Vec::new();
        let mut rest = &body;
        while let Some((stmt, then)) = statement(rest) {
            stmts.push(stmt);
            rest = then;
        }
        if stmts.is_empty() {
            return Step::OneOf { local, domain: domain.clone(), then: Box::new(body) };
        }
        // Pass 1 (forward): classify which statements are eligible to leave the loop.
        // Costly `let`s stay in place so `compile.rs` computes them lazily via `Inst::Cached`
        // only if an iteration actually reaches them. Cheap infallible `let`s are candidates
        // to leave only if a leaving `require` transitively reads them (Pass 2).
        let mut inner = HashSet::from([local]);
        let mut staying_fails = false;
        let mut staying_require = false;
        // 0 = stays, 1 = candidate cheap `let`, 2 = leaving `require` (or needed `let`)
        let mut kind = vec![0u8; stmts.len()];
        for (i, stmt) in stmts.iter().enumerate() {
            match *stmt {
                Statement::Let(l, e) => {
                    let fails = self.can_fail(e);
                    if !reads(e, &inner) && !fails && !is_costly(e) {
                        kind[i] = 1;
                    } else {
                        inner.insert(l);
                        staying_fails |= fails;
                    }
                }
                Statement::Require(cond) => {
                    let fails = self.can_fail(cond);
                    let costly_speculative =
                        is_costly(cond) && (staying_require || !domain_nonempty);
                    if !reads(cond, &inner)
                        && !fails
                        && !staying_fails
                        && !domain_fails
                        && !costly_speculative
                    {
                        kind[i] = 2;
                    } else {
                        staying_fails |= fails;
                        staying_require = true;
                    }
                }
            }
        }
        // Pass 2 (backward): hoist a candidate `let` only when a leaving `require` (or a
        // previously marked leaving `let`) reads its local.
        let mut needed = HashSet::new();
        for (i, stmt) in stmts.iter().enumerate().rev() {
            match (*stmt, kind[i]) {
                (Statement::Require(cond), 2) => collect_reads(cond, &mut needed),
                (Statement::Let(l, e), 1) => {
                    if needed.contains(&l) {
                        kind[i] = 2;
                        collect_reads(e, &mut needed);
                    } else {
                        kind[i] = 0;
                    }
                }
                _ => {}
            }
        }
        let (mut out, mut stay) = (Vec::new(), Vec::new());
        for (stmt, k) in stmts.into_iter().zip(kind) {
            if k == 2 {
                out.push(stmt);
            } else {
                stay.push(stmt);
            }
        }
        if out.is_empty() {
            return Step::OneOf { local, domain: domain.clone(), then: Box::new(body) };
        }
        let body = wrap(stay, rest.clone());
        wrap(out, Step::OneOf { local, domain: domain.clone(), then: Box::new(body) })
    }

    /// Whether `domain` is guaranteed to yield at least one element (when it does not fail).
    fn domain_known_nonempty(&self, domain: &Domain) -> bool {
        match domain {
            Domain::Type(_) => self.program.domain_always_nonempty(domain),
            Domain::Set(e) => self.expr_known_nonempty(e),
        }
    }

    fn expr_known_nonempty(&self, e: &Expr) -> bool {
        match &e.kind {
            ExprKind::Set(xs) => !xs.is_empty(),
            ExprKind::Const(id) => {
                self.set_lens.get(id.index()).copied().flatten().is_some_and(|n| n > 0)
            }
            ExprKind::Builtin(Builtin::Subsets, _) => true,
            ExprKind::Builtin(Builtin::RangeSet, args) => matches!(
                (self.known_int(&args[0]), self.known_int(&args[1])),
                (Some(lo), Some(hi)) if lo <= hi
            ),
            ExprKind::Builtin(Builtin::RangeSetExcl, args) => matches!(
                (self.known_int(&args[0]), self.known_int(&args[1])),
                (Some(lo), Some(hi)) if lo < hi
            ),
            ExprKind::Builtin(Builtin::Maps, args) => self.expr_known_nonempty(&args[1]),
            _ => false,
        }
    }

    /// Whether evaluating `step` (and any action it binds) can raise a runtime evaluation error.
    /// Conservative: returns `false` only when every expression and domain in `step` is pure.
    pub(crate) fn step_can_fail(&mut self, step: &Step) -> bool {
        let mut todo = vec![step];
        while let Some(s) = todo.pop() {
            match s {
                Step::Yield(e) => {
                    if self.can_fail(e) {
                        return true;
                    }
                }
                Step::Stop => {}
                Step::Let { value, then, .. } => {
                    if self.can_fail(value) {
                        return true;
                    }
                    todo.push(then);
                }
                Step::OneOf { domain, then, .. } => {
                    if let Domain::Set(e) = domain
                        && self.can_fail(e)
                    {
                        return true;
                    }
                    todo.push(then);
                }
                Step::Random { domain, outcome, .. } => {
                    if let Domain::Set(e) = domain
                        && self.can_fail(e)
                    {
                        return true;
                    }
                    if self.can_fail(outcome) {
                        return true;
                    }
                }
                Step::Any(bs) => todo.extend(bs.iter()),
                Step::If { cond, then, otherwise } => {
                    if self.can_fail(cond) {
                        return true;
                    }
                    todo.push(then);
                    todo.push(otherwise);
                }
                Step::Match { scrutinee, arms } => {
                    if arms.is_empty() || self.can_fail(scrutinee) {
                        return true;
                    }
                    for (_, arm) in arms {
                        todo.push(arm);
                    }
                }
                Step::Bind { action, args, then, .. } => {
                    if args.iter().any(|a| self.can_fail(a)) || self.action_fails(*action) {
                        return true;
                    }
                    todo.push(then);
                }
            }
        }
        false
    }

    /// Whether evaluating `e` can be an error. False only when no operation in it can fail,
    /// whatever the values.
    pub(crate) fn can_fail(&mut self, e: &Expr) -> bool {
        let mut fails = false;
        let mut calls = Vec::new();
        let mut enabled_actions = Vec::new();
        e.visit(&mut |e| {
            fails |= match &e.kind {
                ExprKind::Bool(_)
                | ExprKind::Int(_)
                | ExprKind::BitVec(_)
                | ExprKind::Float(_)
                | ExprKind::Rational(_)
                | ExprKind::Char(_)
                | ExprKind::Str(_)
                | ExprKind::Atom(..)
                | ExprKind::Const(_)
                | ExprKind::Local(_)
                | ExprKind::Field(..)
                | ExprKind::Component(..)
                | ExprKind::If { .. }
                | ExprKind::Let { .. }
                | ExprKind::Struct(..)
                | ExprKind::Tuple(_)
                | ExprKind::Ctor(..)
                | ExprKind::Set(_)
                | ExprKind::Seq(_)
                | ExprKind::Quant { .. } => false,
                // Match exhaustiveness is checked by `spock_ir::Program::validate` (and
                // `spock_types` lowering); an empty match still fails on its own.
                ExprKind::Match { arms, .. } => arms.is_empty(),
                // Map literals fail only on duplicate keys (impossible for <= 1 pair or distinct constants).
                ExprKind::Map(pairs) => pairs.len() > 1 && !self.distinct_const_keys(pairs),
                // `MapOf` keys come sorted and distinct from its domain; any streamed-domain build
                // limit error is caught when `e.visit` checks the domain's expression.
                ExprKind::MapOf { .. } => false,
                // Field/component updates and final-step map updates (`Put`/`PutSlot`) cannot fail;
                // nested index reads and sequence index updates can.
                ExprKind::Update { base, updates } => self.update_can_fail(base.ty, updates),
                // A set of more elements than the runtime builds is an error, where no
                // collection bounds the comprehension's loops (`compile::unbounded`): over
                // several binders here, and over a range where its bounds don't rule it out,
                // below.
                ExprKind::SetOf { binders, .. } => binders.len() > 1,
                ExprKind::Unary(op, _) => match op {
                    UnOp::Not => false,
                    UnOp::Neg => self.known_int(e).is_none(),
                },
                ExprKind::Binary(op, _, b) => match op {
                    BinOp::And
                    | BinOp::Or
                    | BinOp::Implies
                    | BinOp::Eq
                    | BinOp::Ne
                    | BinOp::Lt
                    | BinOp::Le
                    | BinOp::Gt
                    | BinOp::Ge
                    | BinOp::Union
                    | BinOp::Intersect
                    | BinOp::Diff
                    | BinOp::In
                    | BinOp::Subset
                    | BinOp::Concat => false,
                    BinOp::Add | BinOp::Sub | BinOp::Mul => self.known_int(e).is_none(),
                    // Only a known-safe const expression or a divisor that is never 0 or -1.
                    BinOp::Div | BinOp::Rem => {
                        self.known_int(e).is_none()
                            && !matches!(self.known_int(b), Some(n) if n != 0 && n != -1)
                    }
                },
                ExprKind::Builtin(b, args) => match b {
                    Builtin::Len
                    | Builtin::Keys
                    | Builtin::HasKey
                    | Builtin::Remove
                    | Builtin::UnionAll
                    | Builtin::Push
                    | Builtin::Elements => false,
                    // Too many elements is an error, which bounds known now rule out.
                    Builtin::RangeSet => match (self.known_int(&args[0]), self.known_int(&args[1]))
                    {
                        (Some(lo), Some(hi)) => {
                            hi >= lo && (hi as i128 - lo as i128) >= MAX_ELEMENTS as i128
                        }
                        _ => true,
                    },
                    Builtin::RangeSetExcl => {
                        match (self.known_int(&args[0]), self.known_int(&args[1])) {
                            (Some(lo), Some(hi)) => {
                                hi > lo && hi.abs_diff(lo) > MAX_ELEMENTS as u64
                            }
                            _ => true,
                        }
                    }
                    // Built powersets fail above `MAX_SUBSETS_OF` (20 <= 54 streamed limit).
                    Builtin::Subsets => {
                        !matches!(self.set_len_upper_bound(&args[0]), Some(n) if n <= MAX_SUBSETS_OF)
                    }
                    // Built `maps(K, V)` fails above `MAX_ELEMENTS` (2^24 <= 2^55-1 streamed limit).
                    Builtin::Maps => match (
                        self.set_len_upper_bound(&args[0]),
                        self.set_len_upper_bound(&args[1]),
                    ) {
                        (Some(k), Some(v)) => {
                            if k == 0 || v <= 1 {
                                false
                            } else {
                                u32::try_from(k)
                                    .ok()
                                    .and_then(|exp| (v as u128).checked_pow(exp))
                                    .is_none_or(|count| count > MAX_ELEMENTS as u128)
                            }
                        }
                        _ => true,
                    },
                    Builtin::ToNat => !matches!(self.known_int(&args[0]), Some(n) if n >= 0),
                    Builtin::Contract { .. }
                    | Builtin::Head
                    | Builtin::Tail
                    | Builtin::Slice
                    | Builtin::Min
                    | Builtin::Max
                    | Builtin::BitVec(_)
                    | Builtin::Float(_)
                    | Builtin::Rational(_)
                    | Builtin::Text(_) => true,
                },
                ExprKind::Call(f, _) => {
                    calls.push(*f);
                    false
                }
                ExprKind::Enabled(a, _) => {
                    enabled_actions.push(*a);
                    false
                }
                ExprKind::Index(..) | ExprKind::Choose { .. } => true,
            };
        });
        fails
            || calls.into_iter().any(|f| self.function_fails(f))
            || enabled_actions.into_iter().any(|a| self.action_fails(a))
    }

    /// Whether an `ExprKind::Update` path itself can fail (nested index lookup or seq update).
    fn update_can_fail(&self, base_ty: Ty, updates: &[(Vec<PathStep>, Expr)]) -> bool {
        for (path, _) in updates {
            if path.is_empty() {
                return true;
            }
            let mut cur_ty = base_ty;
            for (idx, step) in path.iter().enumerate() {
                let is_last = idx + 1 == path.len();
                match step {
                    PathStep::Field(i) => match self.program.ty(cur_ty) {
                        Type::Def(id) => match &self.program.def(*id).kind {
                            TypeDefKind::Struct(fields) => {
                                let Some(f) = fields.get(*i as usize) else {
                                    return true;
                                };
                                cur_ty = f.ty;
                            }
                            _ => return true,
                        },
                        _ => return true,
                    },
                    PathStep::Component(i) => match self.program.ty(cur_ty) {
                        Type::Tuple(tys) => {
                            let Some(&t) = tys.get(*i as usize) else {
                                return true;
                            };
                            cur_ty = t;
                        }
                        _ => return true,
                    },
                    PathStep::Index(_) => match self.program.ty(cur_ty) {
                        Type::Map(_, _) if is_last => {}
                        _ => return true,
                    },
                }
            }
        }
        false
    }

    /// Whether every key in a map literal is a compile-time constant distinct from the others.
    fn distinct_const_keys(&self, pairs: &[(Expr, Expr)]) -> bool {
        #[derive(PartialEq, Eq, Hash)]
        enum ConstKey<'a> {
            Bool(bool),
            Int(i64),
            Atom(TypeId, u32),
            Ctor(TypeId, u32),
            Char(char),
            Str(&'a str),
        }
        let mut seen = HashSet::with_capacity(pairs.len());
        for (k, _) in pairs {
            let ck = if let Some(n) = self.known_int(k) {
                ConstKey::Int(n)
            } else {
                match &k.kind {
                    ExprKind::Bool(b) => ConstKey::Bool(*b),
                    ExprKind::Atom(ty, i) => ConstKey::Atom(*ty, *i),
                    ExprKind::Ctor(ty, i, fs) if fs.is_empty() => ConstKey::Ctor(*ty, *i),
                    ExprKind::Char(c) => ConstKey::Char(*c),
                    ExprKind::Str(s) => ConstKey::Str(s),
                    _ => return false,
                }
            };
            if !seen.insert(ck) {
                return false;
            }
        }
        true
    }

    /// The integer `e` evaluates to, if it is a literal, a known small-int constant, or
    /// checked arithmetic on them that cannot overflow or divide by zero.
    fn known_int(&self, e: &Expr) -> Option<i64> {
        known_int_with(e, &|id| self.ints.get(id.index()).copied().flatten())
    }

    /// Conservative compile-time upper bound on the cardinality of set expression `e`.
    fn set_len_upper_bound(&self, e: &Expr) -> Option<usize> {
        match &e.kind {
            ExprKind::Const(id) => self.set_lens.get(id.index()).copied().flatten(),
            ExprKind::Set(items) => Some(items.len()),
            ExprKind::Builtin(Builtin::RangeSet, args) => {
                let (lo, hi) = (self.known_int(&args[0])?, self.known_int(&args[1])?);
                let n = i128::from(hi) - i128::from(lo) + 1;
                if n <= 0 {
                    Some(0)
                } else if n <= MAX_ELEMENTS as i128 {
                    Some(n as usize)
                } else {
                    None
                }
            }
            ExprKind::Builtin(Builtin::RangeSetExcl, args) => {
                let (lo, hi) = (self.known_int(&args[0])?, self.known_int(&args[1])?);
                let n = i128::from(hi) - i128::from(lo);
                if n <= 0 {
                    Some(0)
                } else if n <= MAX_ELEMENTS as i128 {
                    Some(n as usize)
                } else {
                    None
                }
            }
            ExprKind::Binary(BinOp::Diff, a, _) => self.set_len_upper_bound(a),
            ExprKind::Binary(BinOp::Intersect, a, b) => {
                match (self.set_len_upper_bound(a), self.set_len_upper_bound(b)) {
                    (Some(x), Some(y)) => Some(x.min(y)),
                    (Some(x), None) | (None, Some(x)) => Some(x),
                    (None, None) => None,
                }
            }
            ExprKind::Binary(BinOp::Union, a, b) => {
                self.set_len_upper_bound(a)?.checked_add(self.set_len_upper_bound(b)?)
            }
            _ => None,
        }
    }

    /// Whether a call of `f` can be an error: a recursive function can run out of depth.
    pub(crate) fn function_fails(&mut self, f: FnId) -> bool {
        if let Some(fails) = self.fails.get(&f) {
            return *fails;
        }
        let func = &self.program.fns[f.index()];
        // Recursion stops at a limit, an error; and this keeps the analysis finite.
        self.fails.insert(f, true);
        let fails = func.recursive || self.can_fail(&func.body);
        self.fails.insert(f, fails);
        fails
    }

    /// Whether running action `a` can be an error.
    pub(crate) fn action_fails(&mut self, a: ActionId) -> bool {
        if let Some(&fails) = self.action_fails.get(&a) {
            return fails;
        }
        self.action_fails.insert(a, true);
        let fails = self.step_can_fail(&self.program.actions[a.index()].body);
        self.action_fails.insert(a, fails);
        fails
    }
}

/// The statement at the head of `step`, and what follows it.
fn statement(step: &Step) -> Option<(Statement<'_>, &Step)> {
    match step {
        Step::Let { local, value, then } => Some((Statement::Let(*local, value), then)),
        Step::If { cond, then, otherwise } if matches!(**otherwise, Step::Stop) => {
            Some((Statement::Require(cond), then))
        }
        _ => None,
    }
}

/// `rest` behind `statements`, in order.
fn wrap(statements: Vec<Statement<'_>>, rest: Step) -> Step {
    statements.into_iter().rev().fold(rest, |rest, statement| match statement {
        Statement::Let(local, value) => {
            Step::Let { local, value: value.clone(), then: Box::new(rest) }
        }
        Statement::Require(cond) => {
            Step::If { cond: cond.clone(), then: Box::new(rest), otherwise: Box::new(Step::Stop) }
        }
    })
}

/// Whether `e` reads any of `locals`.
fn reads(e: &Expr, locals: &HashSet<LocalId>) -> bool {
    let mut reads = false;
    e.visit(&mut |e| reads |= matches!(e.kind, ExprKind::Local(l) if locals.contains(&l)));
    reads
}

/// Inserts every local read by `e` into `out`.
fn collect_reads(e: &Expr, out: &mut HashSet<LocalId>) {
    e.visit(&mut |e| {
        if let ExprKind::Local(l) = e.kind {
            out.insert(l);
        }
    });
}

/// Records `at` as a use position for every local read by `e`, keeping the minimum position.
fn record_earliest_reads(e: &Expr, at: usize, earliest: &mut HashMap<LocalId, usize>) {
    e.visit(&mut |e| {
        if let ExprKind::Local(l) = e.kind {
            earliest.entry(l).and_modify(|p| *p = (*p).min(at)).or_insert(at);
        }
    });
}

/// Flattens top-level `&&` conjunctions left-to-right without recursing on deep chains.
fn split_and<'e>(cond: &'e Expr, out: &mut Vec<&'e Expr>) {
    let mut stack = vec![cond];
    while let Some(e) = stack.pop() {
        if let ExprKind::Binary(BinOp::And, a, b) = &e.kind {
            stack.push(b);
            stack.push(a);
        } else {
            out.push(e);
        }
    }
}

/// Whether `e` performs looping, calls, allocations, or non-trivial collection construction
/// worth memoizing in place (`Inst::Cached` / `cur_memo`) rather than recomputing per iteration.
/// Skips O(1) fused consumers (`x in range/subsets/maps`, `len(range/subsets/maps)`).
pub(crate) fn is_costly(e: &Expr) -> bool {
    let mut todo = vec![e];
    while let Some(cur) = todo.pop() {
        match &cur.kind {
            ExprKind::Quant { .. }
            | ExprKind::SetOf { .. }
            | ExprKind::MapOf { .. }
            | ExprKind::Choose { .. }
            | ExprKind::Call(..)
            | ExprKind::Enabled(..) => return true,
            ExprKind::Builtin(b, args) => match b {
                Builtin::Subsets
                | Builtin::Maps
                | Builtin::UnionAll
                | Builtin::RangeSet
                | Builtin::RangeSetExcl
                | Builtin::Keys
                | Builtin::Elements
                | Builtin::Slice => return true,
                Builtin::Len => {
                    if let [arg] = args.as_slice()
                        && let ExprKind::Builtin(
                            Builtin::RangeSet
                            | Builtin::RangeSetExcl
                            | Builtin::Maps
                            | Builtin::Subsets,
                            inner_args,
                        ) = &arg.kind
                    {
                        todo.extend(inner_args.iter());
                        continue;
                    }
                    todo.extend(args.iter());
                }
                _ => todo.extend(args.iter()),
            },
            ExprKind::Binary(BinOp::In, a, b) => {
                todo.push(a);
                if let ExprKind::Builtin(
                    Builtin::RangeSet | Builtin::RangeSetExcl | Builtin::Maps | Builtin::Subsets,
                    inner_args,
                ) = &b.kind
                {
                    todo.extend(inner_args.iter());
                } else {
                    todo.push(b);
                }
            }
            ExprKind::Binary(BinOp::Union | BinOp::Intersect | BinOp::Diff, a, b) => {
                let a_single = matches!(&a.kind, ExprKind::Set(xs) if xs.len() == 1);
                let b_single = matches!(&b.kind, ExprKind::Set(xs) if xs.len() == 1);
                if !a_single && !b_single {
                    return true;
                }
                todo.push(a);
                todo.push(b);
            }
            ExprKind::Binary(BinOp::Concat, _, _) => return true,
            ExprKind::Binary(_, a, b) | ExprKind::Index(a, b) => {
                todo.push(a);
                todo.push(b);
            }
            ExprKind::Field(a, _) | ExprKind::Component(a, _) | ExprKind::Unary(_, a) => {
                todo.push(a);
            }
            ExprKind::If { cond, then, otherwise } => {
                todo.push(cond);
                todo.push(then);
                todo.push(otherwise);
            }
            ExprKind::Let { value, body, .. } => {
                todo.push(value);
                todo.push(body);
            }
            ExprKind::Match { scrutinee, arms } => {
                todo.push(scrutinee);
                for (_, arm) in arms {
                    todo.push(arm);
                }
            }
            ExprKind::Struct(_, xs)
            | ExprKind::Tuple(xs)
            | ExprKind::Ctor(_, _, xs)
            | ExprKind::Set(xs)
            | ExprKind::Seq(xs) => todo.extend(xs.iter()),
            ExprKind::Map(pairs) => {
                for (k, v) in pairs {
                    todo.push(k);
                    todo.push(v);
                }
            }
            ExprKind::Update { base, updates } => {
                todo.push(base);
                for (path, val) in updates {
                    for step in path {
                        if let PathStep::Index(k) = step {
                            todo.push(k);
                        }
                    }
                    todo.push(val);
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
            | ExprKind::Const(_)
            | ExprKind::Local(_) => {}
        }
    }
    false
}

/// The integer `e` evaluates to, if it is a literal, a constant resolved by `lookup_const`,
/// or checked arithmetic on them that cannot overflow or divide by zero.
pub(crate) fn known_int_with<F: Fn(ConstId) -> Option<i64>>(
    e: &Expr,
    lookup_const: &F,
) -> Option<i64> {
    // `a + b + c` nests down its left side as deep as it is long, so down that side in a
    // loop (RFD0011). Each right operand on the way, so that a chain of unknowns, as
    // `self.x + self.y + ..`, gives up at its top.
    let mut rights = Vec::new();
    let mut left = e;
    while let ExprKind::Binary(op, a, b) = &left.kind {
        if !matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem) {
            return None;
        }
        rights.push((*op, known_int_with(b, lookup_const)?));
        left = a;
    }
    let mut x = match &left.kind {
        ExprKind::Int(n) => *n,
        ExprKind::Const(id) => lookup_const(*id)?,
        ExprKind::Unary(UnOp::Neg, a) => known_int_with(a, lookup_const)?.checked_neg()?,
        _ => return None,
    };
    for (op, y) in rights.into_iter().rev() {
        x = match op {
            BinOp::Add => x.checked_add(y),
            BinOp::Sub => x.checked_sub(y),
            BinOp::Mul => x.checked_mul(y),
            BinOp::Div => x.checked_div(y),
            BinOp::Rem => x.checked_rem(y),
            _ => unreachable!("arithmetic"),
        }?;
    }
    Some(x)
}
