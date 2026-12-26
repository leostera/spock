//! The safety parts of temporal properties, which the search checks as TLC does (RFD0004,
//! Temporal properties).
//!
//! A property is split into parts at `&&` and at `all`, whose domains are constant, as TLC's
//! `SpecProcessor.processConfigProps` splits a `PROPERTY`. Then:
//! - a part about the first state alone, with no `always`, `eventually` or `leads_to` and no
//!   step, is checked on every initial state after the invariants: TLC's implied inits;
//! - `always(p)` of a state formula `p` is an invariant;
//! - `always(p)` of a step formula `p` is a step property, checked on every step that changes
//!   the state: TLA+'s `[][p]_state`;
//! - any other part is liveness, checked after the search under the model's fairness
//!   (RFD0006). Its maximal parts without temporal operators become predicates that take the
//!   property's binders as arguments, and each binder's domain a function of the binders
//!   before it.
//!
//! Each safety part becomes a function of the program, `fn(self: State) -> Bool` or
//! `fn(self: State, next: State) -> Bool`, named after its property, so the compiler and the
//! search treat it as they treat the model's own predicates.
//!
//! Each fairness becomes two predicates, of a generated action that binds the fair action and
//! requires a step that changes the state, or its `changes` view: whether it is enabled, and
//! whether a step is one of its steps, as RFD0005 builds a refinement's steps.

use std::borrow::Cow;

use spock_ir::{
    Action, ActionId, BinOp, Domain, Expr, ExprKind, Fairness, FnId, Function, Local, LocalId,
    PathStep, Pattern, Program, Property, Span, Step, Temporal, Ty, Type, UnOp,
};

use crate::{branch, past, rt::Error, temporal_ext};

/// A program whose model checks the safety parts of its properties.
pub(crate) struct Lowered<'p> {
    /// The program, its model's invariants and step properties extended with the parts.
    pub program: Cow<'p, Program>,
    /// The parts about the first state, checked on every initial state.
    pub initial: Vec<FnId>,
    /// The properties that require a complete reachable graph.
    pub unchecked: Vec<String>,
    pub live: Live,
    pub branch: branch::Properties<'p>,
    pub past: past::Properties,
    pub temporal_ext: temporal_ext::Properties,
    pub probability: Vec<(&'p str, spock_ir::ProbabilityOp, FnId)>,
}

/// What the liveness check runs (RFD0006).
#[derive(Default)]
pub(crate) struct Live {
    pub properties: Vec<Liveness>,
    pub fairness: Vec<Fair>,
    /// The functions it runs with arguments: each with how many states it takes, and how many
    /// arguments after them.
    pub fns: Vec<(FnId, usize, usize)>,
}

/// The liveness parts of a property.
#[derive(Debug)]
pub(crate) struct Liveness {
    pub name: String,
    /// How many arguments its predicates and domains take after their states: its binders.
    pub locals: usize,
    /// Its parts, each a formula that must hold.
    pub parts: Vec<Formula>,
}

/// A liveness formula over predicates that take the property's binders as arguments.
#[derive(Debug)]
pub(crate) enum Formula {
    /// `fn(self[, next], binders..) -> Bool`: of a step if `step`.
    Atom {
        f: FnId,
        step: bool,
    },
    Not(Box<Formula>),
    And(Vec<Formula>),
    Or(Vec<Formula>),
    Implies(Box<Formula>, Box<Formula>),
    Always(Box<Formula>),
    Eventually(Box<Formula>),
    LeadsTo(Box<Formula>, Box<Formula>),
    /// For every element of the set `domain` gives, `fn(binders..) -> Set<T>`, with `local`
    /// bound to it; `exists` for some element.
    Quant {
        exists: bool,
        local: LocalId,
        domain: FnId,
        body: Box<Formula>,
    },
}

/// A `weakly_fair` or `strongly_fair`, for every combination of its binders.
#[derive(Debug)]
pub(crate) struct Fair {
    pub strong: bool,
    /// How many arguments its predicates and domains take after their states.
    pub locals: usize,
    /// Each binder and its domain, `fn(binders..) -> Set<T>`.
    pub binders: Vec<(LocalId, FnId)>,
    /// `fn(self, binders..) -> Bool`: whether the action has a step that changes the state.
    pub enabled: FnId,
    /// `fn(self, next, binders..) -> Bool`: whether the step to `next` is such a step.
    pub taken: FnId,
}

/// Where a part of a property is checked.
enum Part<'t> {
    /// On every initial state.
    Initial(&'t Temporal),
    /// On every state.
    Invariant(&'t Temporal),
    /// On every step that changes the state.
    Step(&'t Temporal),
    Liveness,
}

/// What a formula reads, the most of its parts.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Level {
    State,
    Step,
    Temporal,
}

pub(crate) fn lower(program: &Program) -> Result<Lowered<'_>, Error> {
    let properties = &program.model.properties;
    if properties.is_empty() {
        let program = Cow::Borrowed(program);
        return Ok(Lowered {
            program,
            initial: Vec::new(),
            unchecked: vec![],
            live: Live::default(),
            branch: branch::Properties::default(),
            past: past::Properties::default(),
            temporal_ext: temporal_ext::Properties::default(),
            probability: Vec::new(),
        });
    }
    let past = past::Properties::lower(program)?;
    let mut branch = branch::Properties::default();
    for property in properties {
        branch.add(program, property)?;
    }
    let mut lowered = program.clone();
    let mut initial = Vec::new();
    let mut unchecked = Vec::new();
    let mut live = Live::default();
    let mut temporal_ext = temporal_ext::Properties::default();
    let mut probability = Vec::new();
    for property in properties {
        if let Temporal::Probability(op, f) = property.formula {
            probability.push((property.name.as_str(), op, f));
            unchecked.push(property.name.clone());
            continue;
        }
        if matches!(property.formula, Temporal::Branch(_))
            || property.formula.past_safety().is_some()
        {
            unchecked.push(property.name.clone());
            continue;
        }
        let mut parts = Vec::new();
        conjuncts(&property.formula, &mut Vec::new(), &mut parts);
        let mut liveness = Vec::new();
        let mut has_ext = false;
        for (binders, formula) in parts {
            if formula.contains_temporal_ext() {
                temporal_ext.add_part(&mut lowered, property, &binders, formula)?;
                has_ext = true;
                continue;
            }
            match part(formula) {
                Part::Initial(p) => initial.push(function(&mut lowered, property, &binders, p, 1)),
                Part::Invariant(p) => {
                    let f = function(&mut lowered, property, &binders, p, 1);
                    lowered.model.invariants.push(f);
                }
                Part::Step(p) => {
                    let f = function(&mut lowered, property, &binders, p, 2);
                    lowered.model.step_properties.push(f);
                }
                Part::Liveness => {
                    let mut t = Template {
                        program: &mut lowered,
                        property,
                        fns: &mut live.fns,
                        atoms: Vec::new(),
                    };
                    let mut formula = t.formula(formula);
                    for (local, domain) in binders.iter().rev() {
                        let domain = t.domain(domain);
                        let body = Box::new(formula);
                        formula = Formula::Quant { exists: false, local: *local, domain, body };
                    }
                    liveness.push(formula);
                }
            }
        }
        if !liveness.is_empty() || has_ext {
            unchecked.push(property.name.clone());
        }
        if !liveness.is_empty() {
            let (name, locals) = (property.name.clone(), property.locals.len());
            live.properties.push(Liveness { name, locals, parts: liveness });
        }
    }
    if !live.properties.is_empty() || branch.uses_fair_paths() || !temporal_ext.is_empty() {
        for fairness in &program.model.fairness {
            let fair = fair(&mut lowered, fairness, &mut live.fns);
            live.fairness.push(fair);
        }
    }
    Ok(Lowered {
        program: Cow::Owned(lowered),
        initial,
        unchecked,
        live,
        branch,
        past,
        temporal_ext,
        probability,
    })
}

/// Builds a liveness part's formula, adding its predicates and domains to the program.
struct Template<'a> {
    program: &'a mut Program,
    property: &'a Property,
    fns: &'a mut Vec<(FnId, usize, usize)>,
    /// The predicates made so far, each of the part it was made of: the same part twice is
    /// the same atom, which the liveness check evaluates once and sees as one.
    atoms: Vec<(&'a Temporal, FnId)>,
}

impl<'a> Template<'a> {
    fn formula(&mut self, formula: &'a Temporal) -> Formula {
        let level = level(formula);
        if level != Level::Temporal {
            let step = level == Level::Step;
            if let Some((_, f)) = self.atoms.iter().find(|(made, _)| *made == formula) {
                return Formula::Atom { f: *f, step };
            }
            let states = if step { 2 } else { 1 };
            let f = function(self.program, self.property, &[], formula, states);
            self.program.fns[f.index()].params += self.property.locals.len() as u32;
            self.fns.push((f, states as usize, self.property.locals.len()));
            self.atoms.push((formula, f));
            return Formula::Atom { f, step };
        }
        let mut boxed = |formula: &'a Temporal| Box::new(self.formula(formula));
        match formula {
            Temporal::Not(p) => Formula::Not(boxed(p)),
            Temporal::Implies(p, q) => Formula::Implies(boxed(p), boxed(q)),
            Temporal::Always(p) => Formula::Always(boxed(p)),
            Temporal::Eventually(p) => Formula::Eventually(boxed(p)),
            Temporal::LeadsTo(p, q) => Formula::LeadsTo(boxed(p), boxed(q)),
            Temporal::And(ps) => Formula::And(ps.iter().map(|p| self.formula(p)).collect()),
            Temporal::Or(ps) => Formula::Or(ps.iter().map(|p| self.formula(p)).collect()),
            Temporal::All(local, domain, body) | Temporal::Any(local, domain, body) => {
                let exists = matches!(formula, Temporal::Any(..));
                let domain = self.domain(domain);
                let body = Box::new(self.formula(body));
                Formula::Quant { exists, local: *local, domain, body }
            }
            Temporal::State(..) | Temporal::Step(..) => unreachable!("a predicate has no level"),
            Temporal::Branch(_)
            | Temporal::Past(_)
            | Temporal::Probability(..)
            | Temporal::Guarantees(..)
            | Temporal::ExistsVar { .. }
            | Temporal::ForallVar { .. } => {
                unreachable!("graph and extended temporal properties are checked separately")
            }
        }
    }

    fn domain(&mut self, domain: &Domain) -> FnId {
        let name = format!("{} (a domain)", self.property.name);
        let f =
            domain_function(self.program, name, &self.property.locals, domain, self.property.span);
        self.fns.push((f, 0, self.property.locals.len()));
        f
    }
}

/// Adds `fn(locals..) -> Set<T>`, the set `domain` ranges over, and returns it.
pub(crate) fn domain_function(
    program: &mut Program,
    name: String,
    locals: &[Local],
    domain: &Domain,
    span: Span,
) -> FnId {
    let mut locals = locals.to_vec();
    let params = locals.len() as u32;
    let body = match domain {
        Domain::Set(set) => set.clone(),
        Domain::Type(ty) => {
            let x = LocalId(locals.len() as u32);
            locals.push(Local { name: "x".to_owned(), ty: *ty, span });
            let value = Box::new(Expr { kind: ExprKind::Local(x), ty: *ty, span });
            let binders = vec![(x, Domain::Type(*ty))];
            let ty = program.intern(Type::Set(*ty));
            Expr { kind: ExprKind::SetOf { binders, filter: None, value }, ty, span }
        }
    };
    let ret = body.ty;
    program.fns.push(Function { name, params, locals, ret, body, recursive: false, span });
    FnId(u32::try_from(program.fns.len() - 1).expect("fewer than 2^32 functions"))
}

/// Adds the predicates and domains of `fairness`.
fn fair(program: &mut Program, fairness: &Fairness, fns: &mut Vec<(FnId, usize, usize)>) -> Fair {
    let span = fairness.span;
    let state = program.intern(Type::Def(program.state));
    let bool = program.intern(Type::Bool);
    let m = fairness.locals.len();
    let local = |i: usize, ty: Ty| Expr { kind: ExprKind::Local(LocalId(i as u32)), ty, span };
    let name = program.actions[fairness.action.index()].name.clone();
    let binders: Vec<(LocalId, FnId)> = fairness
        .binders
        .iter()
        .map(|(x, domain)| {
            let name = format!("{name} (a fair domain)");
            let f = domain_function(program, name, &fairness.locals, domain, span);
            fns.push((f, 0, m));
            (*x, f)
        })
        .collect();
    // An action of the fair action's steps that change the state, or the view: from `self`,
    // or from `self` to `next`, with the binders after the states, and its successor last.
    let action = |program: &mut Program, states: usize, what: &str| -> ActionId {
        let t = states + m;
        let mut locals: Vec<Local> = ["self", "next"][..states]
            .iter()
            .map(|name| Local { name: (*name).to_owned(), ty: state, span })
            .collect();
        locals.extend(fairness.locals.iter().cloned());
        locals.push(Local { name: "step".to_owned(), ty: state, span });
        let view = |program: &Program, i: usize| match fairness.changes {
            Some(v) => Expr {
                kind: ExprKind::Call(v, vec![local(i, state)]),
                ty: program.fns[v.index()].ret,
                span,
            },
            None => local(i, state),
        };
        let binary = |op, a, b| Expr {
            kind: ExprKind::Binary(op, Box::new(a), Box::new(b)),
            ty: bool,
            span,
        };
        let mut cond = binary(BinOp::Ne, view(program, t), view(program, 0));
        if states == 2 {
            cond = binary(BinOp::And, binary(BinOp::Eq, local(t, state), local(1, state)), cond);
        }
        let mut args = vec![local(0, state)];
        args.extend(fairness.args.iter().map(|arg| {
            let mut arg = arg.clone();
            shift(&mut arg, states as u32);
            arg
        }));
        let then = Box::new(Step::If {
            cond,
            then: Box::new(Step::Yield(local(t, state))),
            otherwise: Box::new(Step::Stop),
        });
        let body = Step::Bind { local: LocalId(t as u32), action: fairness.action, args, then };
        let params = (states + m) as u32;
        let name = format!("{name} ({what})");
        program.actions.push(Action { name, params, locals, body, span });
        ActionId(u32::try_from(program.actions.len() - 1).expect("fewer than 2^32 actions"))
    };
    let changing = action(program, 1, "a fair step");
    // `enabled` of each, as a predicate with the binders after the states.
    let mut predicate = |program: &mut Program, states: usize, action: ActionId| -> FnId {
        let mut locals: Vec<Local> = ["self", "next"][..states]
            .iter()
            .map(|name| Local { name: (*name).to_owned(), ty: state, span })
            .collect();
        locals.extend(fairness.locals.iter().cloned());
        let args = (0..states + m).map(|i| local(i, locals[i].ty)).collect();
        let body = Expr { kind: ExprKind::Enabled(action, args), ty: bool, span };
        let params = (states + m) as u32;
        let name = format!("{name} (fair)");
        program.fns.push(Function {
            name,
            params,
            locals,
            ret: bool,
            body,
            recursive: false,
            span,
        });
        let f = FnId(u32::try_from(program.fns.len() - 1).expect("fewer than 2^32 functions"));
        fns.push((f, states, m));
        f
    };
    let enabled = predicate(program, 1, changing);
    // Soundness: every non-stuttering graph edge `(self, next)` was produced by
    // `program.model.next(self)`, and on any stuttering pair `(self, self)` both
    // `exists step in next(self): step == next && view(step) != view(self)` and
    // `view(next) != view(self)` are identically `false`. Thus when the fair action IS
    // `program.model.next` with no extra arguments, `taken(self, next)` reduces exactly to
    // `view(next) != view(self)` — avoiding O(|next|) re-execution of the entire transition
    // relation on every single graph edge in both the CPU and Metal GPU liveness engines.
    let taken = if fairness.action == program.model.next
        && fairness.binders.is_empty()
        && fairness.args.is_empty()
    {
        let locals = vec![
            Local { name: "self".to_owned(), ty: state, span },
            Local { name: "next".to_owned(), ty: state, span },
        ];
        let view = |program: &Program, i: usize| match fairness.changes {
            Some(v) => Expr {
                kind: ExprKind::Call(v, vec![local(i, state)]),
                ty: program.fns[v.index()].ret,
                span,
            },
            None => local(i, state),
        };
        let body = Expr {
            kind: ExprKind::Binary(
                BinOp::Ne,
                Box::new(view(program, 1)),
                Box::new(view(program, 0)),
            ),
            ty: bool,
            span,
        };
        program.fns.push(Function {
            name: format!("{name} (fair)"),
            params: 2,
            locals,
            ret: bool,
            body,
            recursive: false,
            span,
        });
        let f = FnId(u32::try_from(program.fns.len() - 1).expect("fewer than 2^32 functions"));
        fns.push((f, 2, 0));
        f
    } else {
        let taking = action(program, 2, "a fair step to next");
        predicate(program, 2, taking)
    };
    Fair { strong: fairness.strong, locals: m, binders, enabled, taken }
}

/// The parts of `formula` that must all hold, each under the `all` binders around it.
fn conjuncts<'t>(
    formula: &'t Temporal,
    binders: &mut Vec<(LocalId, &'t Domain)>,
    parts: &mut Vec<(Vec<(LocalId, &'t Domain)>, &'t Temporal)>,
) {
    match formula {
        Temporal::And(formulas) => {
            formulas.iter().for_each(|formula| conjuncts(formula, binders, parts));
        }
        Temporal::All(local, domain, body) => {
            binders.push((*local, domain));
            conjuncts(body, binders, parts);
            binders.pop();
        }
        _ => parts.push((binders.clone(), formula)),
    }
}

fn part(formula: &Temporal) -> Part<'_> {
    match formula {
        Temporal::Always(p) if level(p) == Level::State => Part::Invariant(p),
        Temporal::Always(p) if level(p) == Level::Step => Part::Step(p),
        p if level(p) == Level::State => Part::Initial(p),
        _ => Part::Liveness,
    }
}

pub(crate) fn level_opt(formula: &Temporal) -> Option<Level> {
    match formula {
        Temporal::State(..) => Some(Level::State),
        Temporal::Step(..) => Some(Level::Step),
        Temporal::Branch(_)
        | Temporal::Past(_)
        | Temporal::Probability(..)
        | Temporal::Guarantees(..)
        | Temporal::ExistsVar { .. }
        | Temporal::ForallVar { .. } => None,
        Temporal::Always(_) | Temporal::Eventually(_) | Temporal::LeadsTo(..) => {
            Some(Level::Temporal)
        }
        Temporal::Not(p) | Temporal::All(_, _, p) | Temporal::Any(_, _, p) => level_opt(p),
        Temporal::Implies(p, q) => Some(level_opt(p)?.max(level_opt(q)?)),
        Temporal::And(ps) | Temporal::Or(ps) => {
            let mut max = Level::State;
            for p in ps {
                max = max.max(level_opt(p)?);
            }
            Some(max)
        }
    }
}

pub(crate) fn level(formula: &Temporal) -> Level {
    level_opt(formula).expect("graph and extended temporal properties are checked separately")
}

/// Adds the predicate `fn(self: State[, next: State]) -> Bool` that `formula` is under
/// `binders`, and returns it. Its first `params` locals are the states, and the property's
/// locals follow.
pub(crate) fn function(
    program: &mut Program,
    property: &Property,
    binders: &[(LocalId, &Domain)],
    formula: &Temporal,
    params: u32,
) -> FnId {
    let span = property.span;
    let state = program.intern(Type::Def(program.state));
    let b = Build { by: params, bool: program.intern(Type::Bool), state, span };
    let names = ["self", "next"].into_iter().take(params as usize);
    let mut locals: Vec<Local> =
        names.map(|name| Local { name: name.to_owned(), ty: state, span }).collect();
    locals.extend(property.locals.iter().cloned());
    let mut body = b.formula(formula);
    if !binders.is_empty() {
        let binders = binders.iter().map(|(local, domain)| (b.local(*local), b.domain(domain)));
        let binders = binders.collect();
        body = b.bool(ExprKind::Quant { exists: false, binders, body: Box::new(body) });
    }
    let name = property.name.clone();
    let ret = b.bool;
    program.fns.push(Function { name, params, locals, ret, body, recursive: false, span });
    FnId(u32::try_from(program.fns.len() - 1).expect("fewer than 2^32 functions"))
}

/// Builds a predicate's body from a formula without temporal operators.
struct Build {
    /// How far the property's locals move: past the states.
    by: u32,
    bool: Ty,
    state: Ty,
    span: Span,
}

impl Build {
    fn bool(&self, kind: ExprKind) -> Expr {
        Expr { kind, ty: self.bool, span: self.span }
    }

    fn formula(&self, formula: &Temporal) -> Expr {
        let call = |f: FnId, states: u32, args: &[Expr]| {
            let states = (0..states).map(|i| Expr {
                kind: ExprKind::Local(LocalId(i)),
                ty: self.state,
                span: self.span,
            });
            let args = states.chain(args.iter().map(|arg| self.expr(arg))).collect();
            self.bool(ExprKind::Call(f, args))
        };
        let quant = |exists: bool, local: LocalId, domain: &Domain, body: &Temporal| {
            let binders = vec![(self.local(local), self.domain(domain))];
            self.bool(ExprKind::Quant { exists, binders, body: Box::new(self.formula(body)) })
        };
        let binary = |op, p, q| self.bool(ExprKind::Binary(op, Box::new(p), Box::new(q)));
        let fold = |op, formulas: &[Temporal], empty| {
            let mut parts = formulas.iter().map(|formula| self.formula(formula));
            let first = parts.next().unwrap_or_else(|| self.bool(ExprKind::Bool(empty)));
            parts.fold(first, |p, q| binary(op, p, q))
        };
        match formula {
            Temporal::State(f, args) => call(*f, 1, args),
            Temporal::Step(f, args) => call(*f, 2, args),
            Temporal::Not(p) => self.bool(ExprKind::Unary(UnOp::Not, Box::new(self.formula(p)))),
            Temporal::And(ps) => fold(BinOp::And, ps, true),
            Temporal::Or(ps) => fold(BinOp::Or, ps, false),
            Temporal::Implies(p, q) => binary(BinOp::Implies, self.formula(p), self.formula(q)),
            Temporal::All(local, domain, body) => quant(false, *local, domain, body),
            Temporal::Any(local, domain, body) => quant(true, *local, domain, body),
            Temporal::Always(_)
            | Temporal::Eventually(_)
            | Temporal::LeadsTo(..)
            | Temporal::Guarantees(..)
            | Temporal::ExistsVar { .. }
            | Temporal::ForallVar { .. }
            | Temporal::Branch(_)
            | Temporal::Past(_)
            | Temporal::Probability(..) => {
                unreachable!("a part checked as safety has no temporal operator inside")
            }
        }
    }

    fn local(&self, local: LocalId) -> LocalId {
        LocalId(local.0 + self.by)
    }

    fn expr(&self, expr: &Expr) -> Expr {
        let mut expr = expr.clone();
        shift(&mut expr, self.by);
        expr
    }

    fn domain(&self, domain: &Domain) -> Domain {
        let mut domain = domain.clone();
        shift_domain(&mut domain, self.by);
        domain
    }
}

/// Moves every local `expr` names, bound or used, `by` places.
fn shift(expr: &mut Expr, by: u32) {
    let local = |local: &mut LocalId| local.0 += by;
    let binders = |binders: &mut Vec<(LocalId, Domain)>| {
        for (l, domain) in binders {
            local(l);
            shift_domain(domain, by);
        }
    };
    match &mut expr.kind {
        ExprKind::Bool(_)
        | ExprKind::Int(_)
        | ExprKind::BitVec(_)
        | ExprKind::Float(_)
        | ExprKind::Rational(_)
        | ExprKind::Char(_)
        | ExprKind::Str(_)
        | ExprKind::Atom(..)
        | ExprKind::Const(_) => {}
        ExprKind::Local(l) => local(l),
        ExprKind::Field(a, _) | ExprKind::Component(a, _) | ExprKind::Unary(_, a) => shift(a, by),
        ExprKind::Index(a, b) | ExprKind::Binary(_, a, b) => {
            shift(a, by);
            shift(b, by);
        }
        ExprKind::Builtin(_, args)
        | ExprKind::Call(_, args)
        | ExprKind::Struct(_, args)
        | ExprKind::Ctor(_, _, args)
        | ExprKind::Tuple(args)
        | ExprKind::Set(args)
        | ExprKind::Seq(args)
        | ExprKind::Enabled(_, args) => args.iter_mut().for_each(|arg| shift(arg, by)),
        ExprKind::If { cond, then, otherwise } => {
            shift(cond, by);
            shift(then, by);
            shift(otherwise, by);
        }
        ExprKind::Match { scrutinee, arms } => {
            shift(scrutinee, by);
            for (pattern, arm) in arms {
                shift_pattern(pattern, by);
                shift(arm, by);
            }
        }
        ExprKind::Let { local: l, value, body } => {
            local(l);
            shift(value, by);
            shift(body, by);
        }
        ExprKind::Map(pairs) => pairs.iter_mut().for_each(|(key, value)| {
            shift(key, by);
            shift(value, by);
        }),
        ExprKind::Update { base, updates } => {
            shift(base, by);
            for (path, value) in updates {
                for step in path {
                    if let PathStep::Index(key) = step {
                        shift(key, by);
                    }
                }
                shift(value, by);
            }
        }
        ExprKind::Quant { binders: bs, body, .. } => {
            binders(bs);
            shift(body, by);
        }
        ExprKind::SetOf { binders: bs, filter, value } => {
            binders(bs);
            if let Some(filter) = filter {
                shift(filter, by);
            }
            shift(value, by);
        }
        ExprKind::Choose { local: l, domain, body } => {
            local(l);
            shift_domain(domain, by);
            shift(body, by);
        }
        ExprKind::MapOf { local: l, domain, value } => {
            local(l);
            shift_domain(domain, by);
            shift(value, by);
        }
    }
}

fn shift_domain(domain: &mut Domain, by: u32) {
    match domain {
        Domain::Set(set) => shift(set, by),
        Domain::Type(_) => {}
    }
}

fn shift_pattern(pattern: &mut Pattern, by: u32) {
    match pattern {
        Pattern::Bind(local) => local.0 += by,
        Pattern::Ctor(_, _, patterns)
        | Pattern::Struct(_, patterns)
        | Pattern::Tuple(patterns)
        | Pattern::Or(patterns) => {
            patterns.iter_mut().for_each(|pattern| shift_pattern(pattern, by));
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
