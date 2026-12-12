//! Coverage of what an action writes (RFD0016): for each plausible wrong version of what a
//! step of an action computes, a shortest behavior to a reachable state and arguments where
//! the action is enabled and the wrong version yields a different successor. That is weak
//! mutation of the model, restricted to what actions write: a test that replays the behavior
//! and the input puts the implementation where a bug of that shape would write a different
//! value, and `spock trace` judges the state it does write.
//!
//! Guard coverage never asks for such a state. A new
//! leader that re-proposes the lowest-ballot vote instead of the highest passes every guard
//! goal, because no guard goal needs two votes in different ballots with different values.
//!
//! The wrong versions come from a small set of operators ([`Op`]) applied to every expression
//! a step computes: the values of its `let`s and the state it yields, and the bodies of the
//! functions they call, each call site apart. A mutation inside a function is a copy of the
//! function with that change, called in place of the original at that one site.
//!
//! Like guard coverage, it is a transform of the program, searched by
//! [`crate::cover_actions`]. For an action `a` and its `k`th mutant, the goal action `a!k` takes `a`'s
//! parameters and runs `a`'s body, with the mutated `let` (or yield) computed beside the
//! original under a second name, and each later `let` that reads it computed again from the
//! second name. Where `a` yields a state `s`, `a!k` yields `self`, a stutter, if the mutant's
//! state differs from `s`, and nothing otherwise. Guards read the original values, so the
//! goal is a state where `a` takes the input and the mutant would write something else. The
//! model's states and answers don't change; only the input is pinned, never the state.
//!
//! A goal no reachable state has is a mutant the model can't tell from the original at these
//! bounds: widening them (more ballots, more replicas) may separate them. A mutant whose
//! evaluation is undefined (a `choose` with no element once a conjunct is dropped) is left
//! out, and reported as such.

use std::collections::{HashMap, HashSet};

use spock_ir::{
    Action, ActionId, BinOp, Builtin, Domain, Expr, ExprKind, FnId, Function, Local, LocalId,
    PathStep, Program, Span, Step,
};

use crate::report::{Coverage, Options, Outcome, Report, State};
use crate::requires::{binds, each_child};

/// A kind of wrong version of an expression.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Op {
    /// `<` for `<=` and back, `>` for `>=` and back: an off-by-one boundary.
    Boundary,
    /// `>=` for `<=`, `>` for `<` and back: the opposite extreme, as lowest for highest.
    Flip,
    /// `max` for `min` and back.
    Extremum,
    /// One side of `&&` or `||`: a condition left out.
    DropCondition,
    /// A comprehension's filter left out.
    DropFilter,
    /// An `if` that always takes one branch: a decision the code doesn't make.
    Branch,
    /// One path of an update left out: the old value kept.
    KeepOld,
    /// `a` for `a | b` or `a - b`: a message not sent, or an element not removed.
    DropSetOp,
    /// One path of an update left out once it holds something other than its initial value:
    /// the first write happens, a later one doesn't.
    KeepOldWhenSet,
    /// A read of the state replaced by the initial value of what it reads: the write
    /// doesn't depend on it.
    ReadInit,
}

impl Op {
    pub fn name(self) -> &'static str {
        match self {
            Op::Boundary => "boundary",
            Op::Flip => "flip",
            Op::Extremum => "extremum",
            Op::DropCondition => "drop-condition",
            Op::DropFilter => "drop-filter",
            Op::Branch => "branch",
            Op::KeepOld => "keep-old",
            Op::DropSetOp => "drop-set-op",
            Op::KeepOldWhenSet => "keep-old-when-set",
            Op::ReadInit => "read-init",
        }
    }
}

/// A wrong version of something an action of `next` writes, and the shortest behavior to a
/// state where it would write something else.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WriteGoal {
    pub action: ActionId,
    /// The mutant's place among the action's, from 1.
    pub index: u32,
    pub op: Op,
    /// What the mutant replaces: an expression of the action, or of a function it calls.
    pub span: Span,
    /// What it's replaced with, for a report: `<`, `min`, `false`, the side kept.
    pub with: String,
    /// The behavior to the state, and the action and arguments taken there.
    pub witness: Option<(Vec<State>, State)>,
    /// Whether the mutant's evaluation is undefined in some reachable state, so it was left
    /// out of the search.
    pub undefined: bool,
    pub complete: bool,
    /// Whether the model has state or step constraints: a goal they keep out of reach is
    /// unreachable within them, not unreachable.
    pub constrained: bool,
    pub depth: usize,
}

/// The most mutants of one action; the rest are dropped, in the order they're found.
pub const MAX_PER_ACTION: usize = 200;

/// Candidate enumeration reached its cap; these viable wrong writes were not searched.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Truncated {
    pub action: ActionId,
    pub omitted: usize,
}

pub(crate) struct WriteCoverage {
    pub goals: Vec<WriteGoal>,
    pub truncated: Vec<Truncated>,
}

/// The original model report, and distinguishing writes with explicit omissions.
pub(crate) fn cover_writes(
    program: &Program,
    options: &Options,
) -> (Report, Option<WriteCoverage>) {
    let (report, coverage) = crate::cover_actions(program, options);
    let Some(_) = coverage else { return (report, None) };
    let mut quiet = program.clone();
    let model = &mut quiet.model;
    model.invariants.clear();
    model.step_properties.clear();
    model.properties.clear();
    model.fairness.clear();

    let (augmented, goals, truncated) = augment(&quiet, quiet.actions.len());
    // A mutant can be undefined where the original isn't: leave out each goal whose step the
    // search reports an error in, and search again.
    let mut dropped: HashSet<ActionId> = HashSet::new();
    let mut coverage = loop {
        let mut program = augmented.clone();
        let keep: Vec<&Goal> = goals.iter().filter(|g| !dropped.contains(&g.goal)).collect();
        let mut body = program.actions[program.model.next.index()].body.clone();
        bind_goals(&mut body, &keep);
        program.actions[program.model.next.index()].body = body;
        let (searched, coverage) = crate::cover_actions(&program, options);
        match (&searched.outcome, coverage) {
            (_, Some(coverage)) => break coverage,
            (Outcome::Error { .. }, None) => match blame(&program, &searched, &keep) {
                Some(goal) => {
                    dropped.insert(goal);
                }
                None => return (searched, None),
            },
            (_, None) => return (searched, None),
        }
    };
    let mut reached: HashMap<ActionId, Vec<State>> =
        std::mem::take(&mut coverage.witnesses).into_iter().collect();
    let writes = finish(goals, &dropped, &mut reached, &coverage);
    (report, Some(WriteCoverage { goals: writes, truncated }))
}

/// The goals' witnesses, from those a search of the augmented program reached; `dropped`
/// are the goal actions left out as undefined.
pub(crate) fn finish(
    goals: Vec<Goal>,
    dropped: &HashSet<ActionId>,
    reached: &mut HashMap<ActionId, Vec<State>>,
    coverage: &Coverage,
) -> Vec<WriteGoal> {
    goals
        .into_iter()
        .map(|goal| {
            let witness = reached.remove(&goal.goal).map(|mut trace| {
                let last = trace.pop().expect("a witness has its step");
                let input =
                    State { action: Some(goal.action), args: last.args, fields: last.fields };
                (trace, input)
            });
            WriteGoal {
                action: goal.action,
                index: goal.index,
                op: goal.op,
                span: goal.span,
                with: goal.with,
                witness,
                undefined: dropped.contains(&goal.goal),
                complete: coverage.complete,
                constrained: coverage.constrained,
                depth: coverage.depth,
            }
        })
        .collect()
}

/// The goal whose step the error was in: the action named by the step the error's trace
/// ends in or was about to take. Without one, nothing is left out.
pub(crate) fn blame(program: &Program, report: &Report, goals: &[&Goal]) -> Option<ActionId> {
    let Outcome::Error { message, span, trace } = &report.outcome else { return None };
    if let Some(last) = trace.last().and_then(|s| s.action)
        && goals.iter().any(|g| g.goal == last)
    {
        return Some(last);
    }
    // The error is in evaluating a step from the trace's last state: name the goal by the
    // message, then by the mutated expression's span.
    if let Some(goal) = goals
        .iter()
        .filter(|g| message.contains(program.actions[g.goal.index()].name.as_str()))
        .max_by_key(|g| program.actions[g.goal.index()].name.len())
    {
        return Some(goal.goal);
    }
    let span = (*span)?;
    let mut inside: Vec<&&Goal> = goals
        .iter()
        .filter(|g| g.span.file == span.file && g.span.lo <= span.lo && span.hi <= g.span.hi)
        .collect();
    // The innermost mutated expression around the error; its first goal.
    inside.sort_by_key(|g| g.span.hi - g.span.lo);
    inside.first().map(|g| g.goal)
}

pub(crate) struct Goal {
    action: ActionId,
    index: u32,
    op: Op,
    span: Span,
    with: String,
    goal: ActionId,
    state_ty: spock_ir::Ty,
}

/// A wrong version of an expression.
struct Variant {
    expr: Expr,
    op: Op,
    span: Span,
    with: String,
}

/// What the operators that compare with the initial state need, at a site of an action.
#[derive(Clone)]
struct Ctx {
    /// The initial state's fields, with `init`'s locals moved past the action's.
    init: Vec<Expr>,
    state: spock_ir::TypeId,
    /// The locals bound so far on the way to the site to reads of the state.
    env: HashMap<LocalId, Expr>,
}

impl Ctx {
    /// `e`, a read of the state through fields, components and indexes, as the same read of
    /// the initial state.
    fn initial(&self, e: &Expr) -> Option<Expr> {
        let kind = match &e.kind {
            ExprKind::Field(x, i) => {
                if let ExprKind::Local(LocalId(0)) = x.kind {
                    return self.init.get(*i as usize).cloned();
                }
                ExprKind::Field(Box::new(self.initial(x)?), *i)
            }
            ExprKind::Component(x, i) => ExprKind::Component(Box::new(self.initial(x)?), *i),
            ExprKind::Index(x, k) => ExprKind::Index(Box::new(self.initial(x)?), k.clone()),
            ExprKind::Local(LocalId(0)) => ExprKind::Struct(self.state, self.init.clone()),
            ExprKind::Local(l) => return self.initial(self.env.get(l)?),
            _ => return None,
        };
        Some(Expr { kind, ty: e.ty, span: e.span })
    }
}

/// Follows `path` from `base`, as a read.
fn at_path(base: &Expr, path: &[PathStep], program: &Program, leaf: spock_ir::Ty) -> Option<Expr> {
    let mut out = base.clone();
    for (i, step) in path.iter().enumerate() {
        let ty = if i + 1 == path.len() {
            leaf
        } else {
            // The type of a part on the way: only known for the last; middle steps keep
            // their part's type from the base's type.
            part_ty(program, out.ty, step)?
        };
        let kind = match step {
            PathStep::Field(f) => ExprKind::Field(Box::new(out), *f),
            PathStep::Component(c) => ExprKind::Component(Box::new(out), *c),
            PathStep::Index(k) => ExprKind::Index(Box::new(out), Box::new(k.clone())),
        };
        out = Expr { kind, ty, span: base.span };
    }
    Some(out)
}

fn part_ty(program: &Program, ty: spock_ir::Ty, step: &PathStep) -> Option<spock_ir::Ty> {
    match (&program.tys[ty.index()], step) {
        (spock_ir::Type::Def(t), PathStep::Field(f)) => match &program.types[t.index()].kind {
            spock_ir::TypeDefKind::Struct(fields) => fields.get(*f as usize).map(|f| f.ty),
            _ => None,
        },
        (spock_ir::Type::Map(_, v), PathStep::Index(_)) => Some(*v),
        (spock_ir::Type::Seq(v), PathStep::Index(_)) => Some(*v),
        (spock_ir::Type::Tuple(ts), PathStep::Component(c)) => ts.get(*c as usize).copied(),
        _ => None,
    }
}

/// The initial state's fields, when `init` takes no arguments and yields one struct, through
/// `let`s, which are substituted; its other locals are renumbered from `offset`.
fn init_fields(program: &Program, offset: u32) -> Option<(Vec<Expr>, Vec<Local>)> {
    let init = &program.actions[program.model.init.index()];
    if init.params != 0 {
        return None;
    }
    let mut env: HashMap<LocalId, Expr> = HashMap::new();
    let mut step = &init.body;
    let fields = loop {
        match step {
            Step::Let { local, value, then } => {
                env.insert(*local, inline(value, &env));
                step = then;
            }
            Step::Yield(e) => match &e.kind {
                ExprKind::Struct(_, fields) => break fields.clone(),
                _ => return None,
            },
            _ => return None,
        }
    };
    let fields = fields
        .iter()
        .map(|f| {
            let mut f = inline(f, &env);
            renumber(&mut f, offset);
            f
        })
        .collect();
    Some((fields, init.locals.clone()))
}

fn inline(e: &Expr, env: &HashMap<LocalId, Expr>) -> Expr {
    if let ExprKind::Local(l) = &e.kind
        && let Some(v) = env.get(l)
    {
        return v.clone();
    }
    let mut e = e.clone();
    for c in children_mut(&mut e) {
        *c = inline(c, env);
    }
    e
}

/// `e` with every local, bound or read, moved up by `offset`.
fn renumber(e: &mut Expr, offset: u32) {
    let bump = |l: &mut LocalId| l.0 += offset;
    match &mut e.kind {
        ExprKind::Local(l) => bump(l),
        ExprKind::Let { local, .. }
        | ExprKind::Choose { local, .. }
        | ExprKind::MapOf { local, .. } => bump(local),
        ExprKind::Quant { binders, .. } | ExprKind::SetOf { binders, .. } => {
            binders.iter_mut().for_each(|(l, _)| bump(l))
        }
        ExprKind::Match { arms, .. } => {
            arms.iter_mut().for_each(|(p, _)| renumber_pattern(p, offset))
        }
        _ => {}
    }
    for c in children_mut(e) {
        renumber(c, offset);
    }
}

fn renumber_pattern(p: &mut spock_ir::Pattern, offset: u32) {
    use spock_ir::Pattern;
    match p {
        Pattern::Bind(l) => l.0 += offset,
        Pattern::Ctor(_, _, ps) | Pattern::Struct(_, ps) | Pattern::Tuple(ps) | Pattern::Or(ps) => {
            ps.iter_mut().for_each(|p| renumber_pattern(p, offset))
        }
        _ => {}
    }
}

/// The program with a goal action per mutant of each action `next` binds. `next` binds none
/// of them yet: [`bind_goals`] does, for the goals left in.
/// Also count viable, deduplicated candidates omitted by the per-action cap.
pub(crate) fn augment(program: &Program, base: usize) -> (Program, Vec<Goal>, Vec<Truncated>) {
    let mut out = program.clone();
    let next = program.model.next;
    let names = crate::trace::step_actions(program);
    let mut bound = Vec::new();
    binds(&program.actions[next.index()].body, &mut bound);
    bound.retain(|a| {
        *a != program.model.init
            && !program.model.hidden.contains(a)
            && a.index() < base
            && names.contains(&program.actions[a.index()].name)
            && program.actions[a.index()].params > 0
            && program.actions[a.index()].locals.first().is_some_and(|l| {
                l.name == "self" && *program.ty(l.ty) == spock_ir::Type::Def(program.state)
            })
    });
    bound.sort_by_key(|a| a.index());
    bound.dedup();

    let mut fns = FnMutants { memo: HashMap::new(), visiting: HashSet::new() };
    let mut defs = DefMemo::new();
    let mut goals = Vec::new();
    let mut truncated = Vec::new();
    for &action in &bound {
        let mut original = program.actions[action.index()].clone();
        let init = init_fields(program, original.locals.len() as u32);
        if let Some((_, init_locals)) = &init {
            original.locals.extend(init_locals.iter().cloned());
        }
        let mut sites = Vec::new();
        collect_sites(&original.body, &mut HashMap::new(), &mut sites);
        let mut index = 0u32;
        let mut omitted = 0;
        for (site, (expr, env)) in sites.iter().enumerate() {
            let mut seen: HashSet<String> = HashSet::new();
            let ctx = init.as_ref().map(|(fields, _)| Ctx {
                init: fields.clone(),
                state: program.state,
                env: env.clone(),
            });
            for variant in variants(expr, ctx.as_ref(), false, &mut out, &mut fns) {
                // The same wrong version reached two ways is one goal.
                if !seen.insert(format!("{:?}", variant.expr.kind)) {
                    continue;
                }
                let mut locals = original.locals.clone();
                let mut shadow = HashMap::new();
                let body = shadowed(
                    &original.body,
                    site,
                    &mut 0,
                    &variant.expr,
                    &mut shadow,
                    &mut locals,
                    &mut out,
                    &mut defs,
                );
                if !yields(&body) {
                    continue;
                }
                if index as usize >= MAX_PER_ACTION {
                    omitted += 1;
                    continue;
                }
                index += 1;
                let goal = ActionId(out.actions.len() as u32);
                out.actions.push(Action {
                    name: format!("{}!{}", original.name, index),
                    params: original.params,
                    locals,
                    body,
                    span: original.span,
                });
                goals.push(Goal {
                    action,
                    index,
                    op: variant.op,
                    span: variant.span,
                    with: variant.with,
                    goal,
                    state_ty: original.locals[0].ty,
                });
            }
        }
        if omitted > 0 {
            truncated.push(Truncated { action, omitted });
        }
    }
    (out, goals, truncated)
}

/// The expressions a step computes, in the order they're written: each `let`'s value, and
/// each state it yields.
fn collect_sites(
    step: &Step,
    env: &mut HashMap<LocalId, Expr>,
    out: &mut Vec<(Expr, HashMap<LocalId, Expr>)>,
) {
    match step {
        Step::Let { local, value, then } => {
            out.push((value.clone(), env.clone()));
            env.insert(*local, value.clone());
            collect_sites(then, env, out);
            env.remove(local);
        }
        Step::Yield(e) => out.push((e.clone(), env.clone())),
        _ => each_child(step, &mut |s| collect_sites(s, env, out)),
    }
}

/// Whether `step` yields anywhere.
fn yields(step: &Step) -> bool {
    if let Step::Yield(_) = step {
        return true;
    }
    let mut found = false;
    each_child(step, &mut |s| found = found || yields(s));
    found
}

/// The goal body for the mutant `variant` of site `site`: `step`, with the site's value
/// computed again as the mutant under a new local, every later `let` that reads a shadowed
/// local computed again from the shadows, and each yield replaced by "yield `self` if the
/// shadowed state differs".
#[allow(clippy::too_many_arguments)]
fn shadowed(
    step: &Step,
    site: usize,
    seen: &mut usize,
    variant: &Expr,
    shadow: &mut HashMap<LocalId, LocalId>,
    locals: &mut Vec<Local>,
    program: &mut Program,
    memo: &mut DefMemo,
) -> Step {
    match step {
        Step::Let { local, value, then } => {
            let here = *seen;
            *seen += 1;
            let other = if here == site {
                Some(variant.clone())
            } else if reads(value, shadow) {
                Some(substitute(value, shadow))
            } else {
                None
            };
            let saved = shadow.get(local).copied();
            let mut wrap: Option<(LocalId, Expr)> = None;
            if let Some(other) = other {
                let id = LocalId(locals.len() as u32);
                let mut l = locals[local.index()].clone();
                l.name = format!("{}'", l.name);
                locals.push(l);
                shadow.insert(*local, id);
                wrap = Some((id, other));
            } else {
                shadow.remove(local);
            }
            let inner = shadowed(then, site, seen, variant, shadow, locals, program, memo);
            match saved {
                Some(s) => {
                    shadow.insert(*local, s);
                }
                None => {
                    shadow.remove(local);
                }
            }
            let inner = match wrap {
                Some((id, other)) => {
                    let def = defined_in(program, memo, &other);
                    let inner = Step::Let { local: id, value: other, then: Box::new(inner) };
                    match def {
                        None => inner,
                        Some(cond) => Step::If {
                            cond,
                            then: Box::new(inner),
                            otherwise: Box::new(Step::Stop),
                        },
                    }
                }
                None => inner,
            };
            Step::Let { local: *local, value: value.clone(), then: Box::new(inner) }
        }
        Step::Yield(e) => {
            let here = *seen;
            *seen += 1;
            let other = if here == site { variant.clone() } else { substitute(e, shadow) };
            if other == *e {
                return Step::Stop;
            }
            let bool_ty = program.intern(spock_ir::Type::Bool);
            let span = e.span;
            let this = Expr { kind: ExprKind::Local(LocalId(0)), ty: e.ty, span };
            let def = defined_in(program, memo, &other);
            let differs = Step::If {
                cond: Expr {
                    kind: ExprKind::Binary(BinOp::Ne, Box::new(e.clone()), Box::new(other)),
                    ty: bool_ty,
                    span,
                },
                then: Box::new(Step::Yield(this)),
                otherwise: Box::new(Step::Stop),
            };
            match def {
                None => differs,
                Some(cond) => {
                    Step::If { cond, then: Box::new(differs), otherwise: Box::new(Step::Stop) }
                }
            }
        }
        Step::Stop | Step::Random { .. } => {
            // A random step's outcomes aren't a write this rule mutates; count its site so
            // the numbering matches `collect_sites`.
            Step::Stop
        }
        Step::OneOf { local, domain, then } => Step::OneOf {
            local: *local,
            domain: domain.clone(),
            then: Box::new(shadowed(then, site, seen, variant, shadow, locals, program, memo)),
        },
        Step::Bind { local, action, args, then } => Step::Bind {
            local: *local,
            action: *action,
            args: args.clone(),
            then: Box::new(shadowed(then, site, seen, variant, shadow, locals, program, memo)),
        },
        Step::Any(steps) => Step::Any(
            steps
                .iter()
                .map(|s| shadowed(s, site, seen, variant, shadow, locals, program, memo))
                .collect(),
        ),
        Step::If { cond, then, otherwise } => {
            let then = shadowed(then, site, seen, variant, shadow, locals, program, memo);
            let otherwise = shadowed(otherwise, site, seen, variant, shadow, locals, program, memo);
            Step::If { cond: cond.clone(), then: Box::new(then), otherwise: Box::new(otherwise) }
        }
        Step::Match { scrutinee, arms } => Step::Match {
            scrutinee: scrutinee.clone(),
            arms: arms
                .iter()
                .map(|(p, s)| {
                    (p.clone(), shadowed(s, site, seen, variant, shadow, locals, program, memo))
                })
                .collect(),
        },
    }
}

/// Whether `e` reads a local in `shadow`.
fn reads(e: &Expr, shadow: &HashMap<LocalId, LocalId>) -> bool {
    if shadow.is_empty() {
        return false;
    }
    if let ExprKind::Local(l) = &e.kind {
        return shadow.contains_key(l);
    }
    let mut e = e.clone();
    children_mut(&mut e).into_iter().any(|c| reads(c, shadow))
}

/// `e` reading each shadowed local's shadow.
fn substitute(e: &Expr, shadow: &HashMap<LocalId, LocalId>) -> Expr {
    let mut e = e.clone();
    substitute_mut(&mut e, shadow);
    e
}

fn substitute_mut(e: &mut Expr, shadow: &HashMap<LocalId, LocalId>) {
    if let ExprKind::Local(l) = &mut e.kind {
        if let Some(s) = shadow.get(l) {
            *l = *s;
        }
        return;
    }
    for c in children_mut(e) {
        substitute_mut(c, shadow);
    }
}

/// The mutants of each function's body, memoized: a mutant of `f` is a new function.
struct FnMutants {
    memo: HashMap<FnId, Vec<(FnId, Op, Span, String)>>,
    visiting: HashSet<FnId>,
}

fn fn_mutants(
    f: FnId,
    program: &mut Program,
    fns: &mut FnMutants,
) -> Vec<(FnId, Op, Span, String)> {
    if let Some(found) = fns.memo.get(&f) {
        return found.clone();
    }
    let original: Function = program.fns[f.index()].clone();
    // A recursive function's mutants would call themselves under the original name; leave
    // them, and any function already being mutated up the call chain, alone.
    if original.recursive || !fns.visiting.insert(f) {
        return vec![];
    }
    let mut found = Vec::new();
    let mut seen = HashSet::new();
    for v in variants(&original.body, None, false, program, fns) {
        if !seen.insert(format!("{:?}", v.expr.kind)) {
            continue;
        }
        let id = FnId(program.fns.len() as u32);
        program.fns.push(Function {
            name: format!("{}!{}", original.name, found.len() + 1),
            body: v.expr,
            ..original.clone()
        });
        found.push((id, v.op, v.span, v.with));
    }
    fns.visiting.remove(&f);
    fns.memo.insert(f, found.clone());
    found
}

/// The wrong versions of `e`: the operators applied at `e`, then at each part of it, then in
/// the functions it calls.
fn variants(
    e: &Expr,
    ctx: Option<&Ctx>,
    in_chain: bool,
    program: &mut Program,
    fns: &mut FnMutants,
) -> Vec<Variant> {
    let mut out = Vec::new();
    // A read of the state, as its initial value; only the whole read, not its base.
    let chain =
        matches!(e.kind, ExprKind::Field(..) | ExprKind::Index(..) | ExprKind::Component(..));
    if chain
        && !in_chain
        && let Some(ctx) = ctx
        && let Some(initial) = ctx.initial(e)
    {
        out.push(Variant {
            expr: initial,
            op: Op::ReadInit,
            span: e.span,
            with: "its initial value".into(),
        });
    }
    let at = |kind: ExprKind, op: Op, with: &str| Variant {
        expr: Expr { kind, ty: e.ty, span: e.span },
        op,
        span: e.span,
        with: with.to_string(),
    };
    match &e.kind {
        ExprKind::Binary(op, a, b) => {
            let swap = |o: BinOp| ExprKind::Binary(o, a.clone(), b.clone());
            let sym = |o: BinOp| match o {
                BinOp::Lt => "<",
                BinOp::Le => "<=",
                BinOp::Gt => ">",
                BinOp::Ge => ">=",
                _ => "?",
            };
            let boundary = match op {
                BinOp::Lt => Some(BinOp::Le),
                BinOp::Le => Some(BinOp::Lt),
                BinOp::Gt => Some(BinOp::Ge),
                BinOp::Ge => Some(BinOp::Gt),
                _ => None,
            };
            let flip = match op {
                BinOp::Lt => Some(BinOp::Gt),
                BinOp::Gt => Some(BinOp::Lt),
                BinOp::Le => Some(BinOp::Ge),
                BinOp::Ge => Some(BinOp::Le),
                _ => None,
            };
            if let Some(o) = boundary {
                out.push(at(swap(o), Op::Boundary, sym(o)));
            }
            if let Some(o) = flip {
                out.push(at(swap(o), Op::Flip, sym(o)));
            }
            match op {
                BinOp::And | BinOp::Or => {
                    out.push(Variant {
                        expr: (**a).clone(),
                        op: Op::DropCondition,
                        span: b.span,
                        with: "left out".into(),
                    });
                    out.push(Variant {
                        expr: (**b).clone(),
                        op: Op::DropCondition,
                        span: a.span,
                        with: "left out".into(),
                    });
                }
                BinOp::Union | BinOp::Diff => out.push(Variant {
                    expr: (**a).clone(),
                    op: Op::DropSetOp,
                    span: e.span,
                    with: "left side only".into(),
                }),
                _ => {}
            }
        }
        ExprKind::Builtin(Builtin::Max, args) => {
            out.push(at(ExprKind::Builtin(Builtin::Min, args.clone()), Op::Extremum, "min"))
        }
        ExprKind::Builtin(Builtin::Min, args) => {
            out.push(at(ExprKind::Builtin(Builtin::Max, args.clone()), Op::Extremum, "max"))
        }
        ExprKind::If { then, otherwise, .. } => {
            out.push(Variant {
                expr: (**then).clone(),
                op: Op::Branch,
                span: e.span,
                with: "always the first branch".into(),
            });
            out.push(Variant {
                expr: (**otherwise).clone(),
                op: Op::Branch,
                span: e.span,
                with: "always the else branch".into(),
            });
        }
        ExprKind::Update { base, updates } => {
            for i in 0..updates.len() {
                let mut rest = updates.clone();
                let (_, value) = rest.remove(i);
                let kind = if rest.is_empty() {
                    base.kind.clone()
                } else {
                    ExprKind::Update { base: base.clone(), updates: rest }
                };
                let kept = Expr { kind, ty: e.ty, span: e.span };
                out.push(Variant {
                    expr: kept.clone(),
                    op: Op::KeepOld,
                    span: value.span,
                    with: "old value kept".into(),
                });
                // Kept only once the path holds something other than its initial value.
                let (path, _) = &updates[i];
                if let Some(ctx) = ctx
                    && let Some(old) = at_path(base, path, program, value.ty)
                    && let Some(init_base) = ctx.initial(base)
                    && let Some(first) = at_path(&init_base, path, program, value.ty)
                {
                    let bool_ty = program.intern(spock_ir::Type::Bool);
                    let set = Expr {
                        kind: ExprKind::Binary(BinOp::Ne, Box::new(old), Box::new(first)),
                        ty: bool_ty,
                        span: value.span,
                    };
                    out.push(Variant {
                        expr: Expr {
                            kind: ExprKind::If {
                                cond: Box::new(set),
                                then: Box::new(kept),
                                otherwise: Box::new(e.clone()),
                            },
                            ty: e.ty,
                            span: e.span,
                        },
                        op: Op::KeepOldWhenSet,
                        span: value.span,
                        with: "old value kept once set".into(),
                    });
                }
            }
        }
        ExprKind::SetOf { binders, filter: Some(filter), value } => out.push(Variant {
            expr: Expr {
                kind: ExprKind::SetOf {
                    binders: binders.clone(),
                    filter: None,
                    value: value.clone(),
                },
                ty: e.ty,
                span: e.span,
            },
            op: Op::DropFilter,
            span: filter.span,
            with: "left out".into(),
        }),
        _ => {}
    }
    // Each part's wrong versions, in place.
    let mut probe = e.clone();
    let n = children_mut(&mut probe).len();
    for i in 0..n {
        let child = {
            let mut c = e.clone();
            children_mut(&mut c)[i].clone()
        };
        for v in variants(&child, ctx, chain, program, fns) {
            let mut whole = e.clone();
            *children_mut(&mut whole)[i] = v.expr;
            out.push(Variant { expr: whole, op: v.op, span: v.span, with: v.with });
        }
    }
    // A call's wrong versions: the function's, at this call.
    if let ExprKind::Call(f, args) = &e.kind {
        for (g, op, span, with) in fn_mutants(*f, program, fns) {
            out.push(Variant {
                expr: Expr { kind: ExprKind::Call(g, args.clone()), ty: e.ty, span: e.span },
                op,
                span,
                with,
            });
        }
    }
    out
}

/// The expressions directly in `e`, in order.
fn children_mut(e: &mut Expr) -> Vec<&mut Expr> {
    fn domain(d: &mut Domain) -> Option<&mut Expr> {
        match d {
            Domain::Set(e) => Some(e),
            Domain::Type(_) => None,
        }
    }
    match &mut e.kind {
        ExprKind::Bool(_)
        | ExprKind::Int(_)
        | ExprKind::Atom(..)
        | ExprKind::Const(_)
        | ExprKind::Local(_)
        | ExprKind::BitVec(_)
        | ExprKind::Float(_)
        | ExprKind::Rational(_)
        | ExprKind::Char(_)
        | ExprKind::Str(_) => vec![],
        ExprKind::Field(a, _) | ExprKind::Component(a, _) | ExprKind::Unary(_, a) => vec![a],
        ExprKind::Index(a, b) | ExprKind::Binary(_, a, b) => vec![a, b],
        ExprKind::Builtin(_, args)
        | ExprKind::Call(_, args)
        | ExprKind::Struct(_, args)
        | ExprKind::Ctor(_, _, args)
        | ExprKind::Tuple(args)
        | ExprKind::Set(args)
        | ExprKind::Seq(args)
        | ExprKind::Enabled(_, args) => args.iter_mut().collect(),
        ExprKind::If { cond, then, otherwise } => vec![cond, then, otherwise],
        ExprKind::Match { scrutinee, arms } => {
            let mut out: Vec<&mut Expr> = vec![scrutinee];
            out.extend(arms.iter_mut().map(|(_, e)| e));
            out
        }
        ExprKind::Let { value, body, .. } => vec![value, body],
        ExprKind::Map(pairs) => pairs.iter_mut().flat_map(|(k, v)| [k, v]).collect(),
        ExprKind::Update { base, updates } => {
            let mut out: Vec<&mut Expr> = vec![base];
            for (path, value) in updates.iter_mut() {
                for step in path.iter_mut() {
                    if let PathStep::Index(k) = step {
                        out.push(k);
                    }
                }
                out.push(value);
            }
            out
        }
        ExprKind::Quant { binders, body, .. } => {
            let mut out: Vec<&mut Expr> =
                binders.iter_mut().filter_map(|(_, d)| domain(d)).collect();
            out.push(body);
            out
        }
        ExprKind::Choose { domain: d, body, .. } => {
            let mut out: Vec<&mut Expr> = domain(d).into_iter().collect();
            out.push(body);
            out
        }
        ExprKind::SetOf { binders, filter, value } => {
            let mut out: Vec<&mut Expr> =
                binders.iter_mut().filter_map(|(_, d)| domain(d)).collect();
            if let Some(f) = filter {
                out.push(f);
            }
            out.push(value);
            out
        }
        ExprKind::MapOf { domain: d, value, .. } => {
            let mut out: Vec<&mut Expr> = domain(d).into_iter().collect();
            out.push(value);
            out
        }
    }
}

/// Wherever `step` binds an action with goals, it binds the goals too, with the same
/// arguments, each yielding the state as it was.
pub(crate) fn bind_goals(step: &mut Step, goals: &[&Goal]) {
    crate::requires::each_child_mut(step, &mut |s| bind_goals(s, goals));
    let original = step.clone();
    if let Step::Bind { local, action, args, .. } = &original {
        let mine: Vec<&&Goal> = goals.iter().filter(|g| g.action == *action).collect();
        if mine.is_empty() {
            return;
        }
        let mut branches = vec![original.clone()];
        for goal in mine {
            branches.push(Step::Bind {
                local: *local,
                action: goal.goal,
                args: args.clone(),
                then: Box::new(Step::Yield(Expr {
                    kind: ExprKind::Local(*local),
                    ty: goal.state_ty,
                    span: goal.span,
                })),
            });
        }
        *step = Step::Any(branches);
    }
}

/// Builds, for an expression, a Bool expression that holds where evaluating it is defined:
/// no `choose` without an element, `min`/`max`/`head`/`tail` of an empty collection, missing
/// map key, sequence index out of range or division by zero. A mutant is only compared where
/// it's defined; a wrong version that's undefined is a spec artifact, not a write.
type DefMemo = HashMap<FnId, Option<FnId>>;

/// Where `e` is defined, with the definedness functions made so far kept in `memo`.
fn defined_in(program: &mut Program, memo: &mut DefMemo, e: &Expr) -> Option<Expr> {
    let mut d = Definer { program, memo: std::mem::take(memo), visiting: HashSet::new() };
    let out = d.defined(e);
    *memo = d.memo;
    out
}

struct Definer<'p> {
    program: &'p mut Program,
    /// Each function's definedness function, `f?`, or `None` where it's always defined.
    memo: HashMap<FnId, Option<FnId>>,
    visiting: HashSet<FnId>,
}

impl Definer<'_> {
    fn bool_ty(&mut self) -> spock_ir::Ty {
        self.program.intern(spock_ir::Type::Bool)
    }

    fn int_ty(&mut self) -> spock_ir::Ty {
        self.program.intern(spock_ir::Type::Int)
    }

    fn mk(&mut self, kind: ExprKind, span: Span) -> Expr {
        let ty = self.bool_ty();
        Expr { kind, ty, span }
    }

    fn and(&mut self, a: Option<Expr>, b: Option<Expr>) -> Option<Expr> {
        match (a, b) {
            (None, b) => b,
            (a, None) => a,
            (Some(a), Some(b)) => {
                let span = a.span;
                Some(self.mk(ExprKind::Binary(BinOp::And, Box::new(a), Box::new(b)), span))
            }
        }
    }

    fn all(
        &mut self,
        binders: &[(LocalId, Domain)],
        body: Option<Expr>,
        span: Span,
    ) -> Option<Expr> {
        let body = body?;
        Some(self.mk(
            ExprKind::Quant { exists: false, binders: binders.to_vec(), body: Box::new(body) },
            span,
        ))
    }

    /// Where each binder's domain is defined. A later domain may use earlier binders, so each
    /// one is checked under `all` of the binders before it.
    fn domains(&mut self, binders: &[(LocalId, Domain)], span: Span) -> Option<Expr> {
        let mut out = None;
        for (k, (_, d)) in binders.iter().enumerate() {
            let dd = self.domain(d);
            let dd = if k == 0 { dd } else { self.all(&binders[..k], dd, span) };
            out = self.and(out, dd);
        }
        out
    }

    fn domain(&mut self, d: &Domain) -> Option<Expr> {
        match d {
            Domain::Set(e) => self.defined(e),
            Domain::Type(_) => None,
        }
    }

    fn nonempty(&mut self, e: &Expr) -> Expr {
        let int = self.int_ty();
        let span = e.span;
        let len = Expr { kind: ExprKind::Builtin(Builtin::Len, vec![e.clone()]), ty: int, span };
        let zero = Expr { kind: ExprKind::Int(0), ty: int, span };
        self.mk(ExprKind::Binary(BinOp::Gt, Box::new(len), Box::new(zero)), span)
    }

    /// Where `e` is defined, or `None` where it always is.
    fn defined(&mut self, e: &Expr) -> Option<Expr> {
        let span = e.span;
        match &e.kind {
            ExprKind::Choose { local, domain, body } => {
                let d = self.domain(domain);
                let binders = vec![(*local, (**domain).clone())];
                let inner = self.defined(body);
                let each = self.all(&binders, inner, span);
                let some =
                    self.mk(ExprKind::Quant { exists: true, binders, body: body.clone() }, span);
                let rest = self.and(each, Some(some));
                self.and(d, rest)
            }
            ExprKind::Builtin(
                b @ (Builtin::Min | Builtin::Max | Builtin::Head | Builtin::Tail),
                args,
            ) => {
                let mut out = None;
                for a in args {
                    let d = self.defined(a);
                    out = self.and(out, d);
                }
                let _ = b;
                let ne = self.nonempty(&args[0]);
                self.and(out, Some(ne))
            }
            ExprKind::Index(m, k) => {
                let dm = self.defined(m);
                let dk = self.defined(k);
                let out = self.and(dm, dk);
                let here = match self.program.tys[m.ty.index()].clone() {
                    spock_ir::Type::Map(..) => self.mk(
                        ExprKind::Builtin(Builtin::HasKey, vec![(**m).clone(), (**k).clone()]),
                        span,
                    ),
                    spock_ir::Type::Seq(_) => {
                        let int = self.int_ty();
                        let len = Expr {
                            kind: ExprKind::Builtin(Builtin::Len, vec![(**m).clone()]),
                            ty: int,
                            span,
                        };
                        let zero = Expr { kind: ExprKind::Int(0), ty: int, span };
                        let lo = self.mk(
                            ExprKind::Binary(BinOp::Ge, Box::new((**k).clone()), Box::new(zero)),
                            span,
                        );
                        let hi = self.mk(
                            ExprKind::Binary(BinOp::Lt, Box::new((**k).clone()), Box::new(len)),
                            span,
                        );
                        return {
                            let both = self.and(Some(lo), Some(hi));
                            self.and(out, both)
                        };
                    }
                    _ => return out,
                };
                self.and(out, Some(here))
            }
            ExprKind::Binary(op @ (BinOp::And | BinOp::Or | BinOp::Implies), a, b) => {
                let da = self.defined(a);
                let Some(db) = self.defined(b) else { return da };
                // `b` is evaluated only where `a` doesn't decide.
                let skip = match op {
                    BinOp::Or => (**a).clone(),
                    _ => {
                        self.mk(ExprKind::Unary(spock_ir::UnOp::Not, Box::new((**a).clone())), span)
                    }
                };
                let guarded =
                    self.mk(ExprKind::Binary(BinOp::Or, Box::new(skip), Box::new(db)), span);
                self.and(da, Some(guarded))
            }
            ExprKind::Binary(op @ (BinOp::Div | BinOp::Rem), a, b) => {
                let da = self.defined(a);
                let db = self.defined(b);
                let out = self.and(da, db);
                let _ = op;
                let zero = Expr { kind: ExprKind::Int(0), ty: b.ty, span };
                let nz = self
                    .mk(ExprKind::Binary(BinOp::Ne, Box::new((**b).clone()), Box::new(zero)), span);
                self.and(out, Some(nz))
            }
            ExprKind::If { cond, then, otherwise } => {
                let dc = self.defined(cond);
                let dt = self.defined(then);
                let de = self.defined(otherwise);
                if dt.is_none() && de.is_none() {
                    return dc;
                }
                let t = self.mk(ExprKind::Bool(true), span);
                let branch = self.mk(
                    ExprKind::If {
                        cond: cond.clone(),
                        then: Box::new(dt.unwrap_or_else(|| t.clone())),
                        otherwise: Box::new(de.unwrap_or(t)),
                    },
                    span,
                );
                self.and(dc, Some(branch))
            }
            ExprKind::Match { scrutinee, arms } => {
                let ds = self.defined(scrutinee);
                let defs: Vec<Option<Expr>> = arms.iter().map(|(_, a)| self.defined(a)).collect();
                if defs.iter().all(Option::is_none) {
                    return ds;
                }
                let t = self.mk(ExprKind::Bool(true), span);
                let arms = arms
                    .iter()
                    .zip(defs)
                    .map(|((p, _), d)| (p.clone(), d.unwrap_or_else(|| t.clone())))
                    .collect();
                let m = self.mk(ExprKind::Match { scrutinee: scrutinee.clone(), arms }, span);
                self.and(ds, Some(m))
            }
            ExprKind::Let { local, value, body } => {
                let dv = self.defined(value);
                let Some(db) = self.defined(body) else { return dv };
                let l = self.mk(
                    ExprKind::Let { local: *local, value: value.clone(), body: Box::new(db) },
                    span,
                );
                self.and(dv, Some(l))
            }
            ExprKind::Quant { binders, body, .. } => {
                let out = self.domains(binders, span);
                let db = self.defined(body);
                let each = self.all(binders, db, span);
                self.and(out, each)
            }
            ExprKind::SetOf { binders, filter, value } => {
                let out = self.domains(binders, span);
                let dv = self.defined(value);
                let inner = match filter {
                    None => dv,
                    Some(f) => {
                        let df = self.defined(f);
                        let dv = dv.map(|dv| {
                            let nf = self.mk(ExprKind::Unary(spock_ir::UnOp::Not, f.clone()), span);
                            self.mk(ExprKind::Binary(BinOp::Or, Box::new(nf), Box::new(dv)), span)
                        });
                        self.and(df, dv)
                    }
                };
                let each = self.all(binders, inner, span);
                self.and(out, each)
            }
            ExprKind::MapOf { local, domain, value } => {
                let dd = self.domain(domain);
                let dv = self.defined(value);
                let binders = vec![(*local, (**domain).clone())];
                let each = self.all(&binders, dv, span);
                self.and(dd, each)
            }
            ExprKind::Call(f, args) => {
                let mut out = None;
                for a in args {
                    let d = self.defined(a);
                    out = self.and(out, d);
                }
                match self.fn_defined(*f) {
                    None => out,
                    Some(g) => {
                        let call = self.mk(ExprKind::Call(g, args.clone()), span);
                        self.and(out, Some(call))
                    }
                }
            }
            _ => {
                let mut e = e.clone();
                let mut out = None;
                for c in children_mut(&mut e) {
                    let c = c.clone();
                    let d = self.defined(&c);
                    out = self.and(out, d);
                }
                out
            }
        }
    }

    fn fn_defined(&mut self, f: FnId) -> Option<FnId> {
        if let Some(found) = self.memo.get(&f) {
            return *found;
        }
        let original = self.program.fns[f.index()].clone();
        if original.recursive || !self.visiting.insert(f) {
            return None;
        }
        let body = self.defined(&original.body);
        self.visiting.remove(&f);
        let found = body.map(|body| {
            let id = FnId(self.program.fns.len() as u32);
            let ret = self.bool_ty();
            self.program.fns.push(Function {
                name: format!("{}?", original.name),
                ret,
                body,
                recursive: false,
                ..original
            });
            id
        });
        self.memo.insert(f, found);
        found
    }
}
