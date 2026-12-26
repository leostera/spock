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

use spock_ir::{BinOp, Builtin, Domain, Expr, ExprKind, FnId, LocalId, Program, Step, UnOp};

use crate::rt::MAX_ELEMENTS;

pub(crate) struct Hoist<'p> {
    program: &'p Program,
    /// Whether each function's body can fail, as worked out so far.
    fails: HashMap<FnId, bool>,
    /// The value of each constant that is a small integer.
    pub ints: Vec<Option<i64>>,
}

/// A statement at the head of a loop's body.
enum Statement<'s> {
    Let(LocalId, &'s Expr),
    Require(&'s Expr),
}

impl<'p> Hoist<'p> {
    pub(crate) fn new(program: &'p Program) -> Hoist<'p> {
        Hoist { program, fails: HashMap::new(), ints: Vec::new() }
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
        enum Link<'s> {
            Let(LocalId, &'s Expr),
            Require(&'s Expr),
            Else(&'s Expr, Step),
        }
        let mut links = Vec::new();
        let mut rest = step;
        loop {
            match rest {
                Step::Let { local, value, then } => {
                    links.push(Link::Let(*local, value));
                    rest = then;
                }
                Step::If { cond, then, otherwise } if matches!(**otherwise, Step::Stop) => {
                    links.push(Link::Require(cond));
                    rest = then;
                }
                Step::If { cond, then, otherwise } => {
                    let then = self.step(then);
                    links.push(Link::Else(cond, then));
                    rest = otherwise;
                }
                _ => break,
            }
        }
        let mut out = self.step_one(rest);
        for link in links.into_iter().rev() {
            out = match link {
                Link::Let(local, value) => {
                    Step::Let { local, value: value.clone(), then: Box::new(out) }
                }
                Link::Require(cond) => Step::If {
                    cond: cond.clone(),
                    then: Box::new(out),
                    otherwise: Box::new(Step::Stop),
                },
                Link::Else(cond, then) => {
                    Step::If { cond: cond.clone(), then: Box::new(then), otherwise: Box::new(out) }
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
        let mut inner = HashSet::from([local]);
        let mut staying_fails = false;
        let (mut out, mut stay) = (Vec::new(), Vec::new());
        let mut rest = &body;
        while let Some((statement, then)) = statement(rest) {
            let e = match statement {
                Statement::Let(_, e) | Statement::Require(e) => e,
            };
            let fails = self.can_fail(e);
            let leaves = !reads(e, &inner)
                && !fails
                && match statement {
                    Statement::Let(..) => true,
                    Statement::Require(_) => !staying_fails && !domain_fails,
                };
            if leaves {
                out.push(statement);
            } else {
                if let Statement::Let(l, _) = statement {
                    inner.insert(l);
                }
                staying_fails |= fails;
                stay.push(statement);
            }
            rest = then;
        }
        if out.is_empty() {
            return Step::OneOf { local, domain: domain.clone(), then: Box::new(body) };
        }
        let body = wrap(stay, rest.clone());
        wrap(out, Step::OneOf { local, domain: domain.clone(), then: Box::new(body) })
    }

    /// Whether evaluating `step` (and any action it binds) can raise a runtime evaluation error.
    /// Conservative: returns `false` only when every expression and domain in `step` is pure.
    pub(crate) fn step_can_fail(&mut self, step: &Step) -> bool {
        let mut todo = vec![step];
        let mut seen_actions = HashSet::new();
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
                    if self.can_fail(scrutinee) {
                        return true;
                    }
                    for (_, arm) in arms {
                        todo.push(arm);
                    }
                }
                Step::Bind { action, args, then, .. } => {
                    if args.iter().any(|a| self.can_fail(a)) {
                        return true;
                    }
                    if seen_actions.insert(*action) {
                        todo.push(&self.program.actions[action.index()].body);
                    }
                    todo.push(then);
                }
            }
        }
        false
    }

    /// Whether evaluating `e` can be an error. False only when no operation in it can fail,
    /// whatever the values.
    fn can_fail(&mut self, e: &Expr) -> bool {
        let mut fails = false;
        let mut calls = Vec::new();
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
                // A set of more elements than the runtime builds is an error, where no
                // collection bounds the comprehension's loops (`compile::unbounded`): over
                // several binders here, and over a range where its bounds don't rule it out,
                // below.
                ExprKind::SetOf { binders, .. } => binders.len() > 1,
                ExprKind::Unary(op, _) => match op {
                    UnOp::Not => false,
                    UnOp::Neg => true,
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
                    BinOp::Add | BinOp::Sub | BinOp::Mul => true,
                    // Only a divisor that is never 0 or -1: no division by zero, no overflow.
                    BinOp::Div | BinOp::Rem => {
                        !matches!(b.kind, ExprKind::Int(n) if n != 0 && n != -1)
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
                    Builtin::RangeSet => match (self.int(&args[0]), self.int(&args[1])) {
                        (Some(lo), Some(hi)) => {
                            hi >= lo && (hi as i128 - lo as i128) >= MAX_ELEMENTS as i128
                        }
                        _ => true,
                    },
                    Builtin::RangeSetExcl => match (self.int(&args[0]), self.int(&args[1])) {
                        (Some(lo), Some(hi)) => hi > lo && hi.abs_diff(lo) > MAX_ELEMENTS as u64,
                        _ => true,
                    },
                    Builtin::Subsets
                    | Builtin::Maps
                    | Builtin::Head
                    | Builtin::Tail
                    | Builtin::Slice
                    | Builtin::Min
                    | Builtin::Max
                    | Builtin::ToNat
                    | Builtin::BitVec(_)
                    | Builtin::Float(_)
                    | Builtin::Rational(_)
                    | Builtin::Text(_) => true,
                },
                ExprKind::Call(f, _) => {
                    calls.push(*f);
                    false
                }
                ExprKind::Index(..)
                | ExprKind::Match { .. }
                | ExprKind::Map(_)
                | ExprKind::MapOf { .. }
                | ExprKind::Update { .. }
                | ExprKind::Choose { .. }
                | ExprKind::Enabled(..) => true,
            };
        });
        fails || calls.into_iter().any(|f| self.function_fails(f))
    }

    /// The value of `e`, if it is an integer known before any state.
    fn int(&self, e: &Expr) -> Option<i64> {
        match e.kind {
            ExprKind::Int(n) => Some(n),
            ExprKind::Const(id) => self.ints.get(id.index()).copied().flatten(),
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
